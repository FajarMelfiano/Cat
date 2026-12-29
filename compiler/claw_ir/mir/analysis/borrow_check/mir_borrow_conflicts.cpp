// Conflict scan over the forward provenance state (see
// mir_borrow_check_internal.h for the phase map).

#include "claw_ir/mir/analysis/borrow_check/mir_borrow_check.h"
#include "claw_ir/mir/analysis/borrow_check/mir_borrow_check_internal.h"

#include "claw_ir/mir/analysis/persistent_state_map.h"
#include "claw_ir/mir/analysis/rpo_worklist.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>

namespace claw::frontend::mir_analysis {

namespace borrow_check_detail {

void BorrowCheckState::report(const std::string& code, size_t blockIndex, const MirOperandEvent& event, const std::string& message) {
    const std::string dedup = code + "|" + event.key + "|" +
        std::to_string(event.span.line) + ":" +
        std::to_string(event.span.column) + "|" + message;
    if (!reported.insert(dedup).second) {
        return;
    }
    MirFinding finding;
    finding.severity = MirFindingSeverity::Definite;
    finding.code = code;
    finding.moduleName = moduleName;
    finding.functionName = fn.name;
    finding.blockLabel = fn.blocks[blockIndex].label;
    finding.span = event.span;
    finding.bindingKey = event.key;
    finding.message = message;
    result.findings.push_back(std::move(finding));
}

void BorrowCheckState::scanConflicts() {
    // --- Conflict scan ---------------------------------------------
    // Bindings moved into each owned aggregate destination
    // (unique construction temp or binding key): a maker
    // moving into the same aggregate as the derived
    // closure borrowing its environment transfers the
    // environment alongside the borrower instead of
    // destroying it under a live borrow.
    for (const auto& events : blockEvents) {
        for (const EventList& instEvents : events) {
            for (const MirOperandEvent& event : instEvents) {
                if (event.kind == MirEventKind::Move &&
                    !event.aggregateDest.empty() &&
                    !event.key.empty()) {
                    aggregateMembers[event.aggregateDest]
                        .insert(event.key);
                }
            }
        }
    }
    // One destroy conflict per borrower/root/span: replacing an
    // owner lowers to a drop plus a redefine at the same span,
    // which is one user error, not two.

    for (const size_t b : cfg.reversePostOrder) {
        // Live-after set per instruction, from the block live-out.
        std::vector<LiveSet> liveAfter(blockEvents[b].size());
        LiveSet live = liveOut[b];
        for (size_t ii = blockEvents[b].size(); ii-- > 0;) {
            liveAfter[ii] = live;
            applyBackward(live, blockEvents[b][ii]);
        }

        for (size_t ii = 0; ii < blockEvents[b].size(); ++ii) {
            const EventList& events = blockEvents[b][ii];
            const auto& liveBorrows = liveAfter[ii];
            // Provenance of the values held at this point: a
            // live carrier rebound to a payload-less value on
            // every path here holds the static root and does
            // not conflict, while a join/back edge that may
            // still hold `Some(view)` keeps the owner root.
            const ProvStateMap& provState = instProv[b][ii];

            // Intra-instruction conflicts (one call borrowing the
            // same owner twice, or borrowing and moving it).
            for (size_t i = 0; i < events.size(); ++i) {
                for (size_t j = i + 1; j < events.size(); ++j) {
                    const MirOperandEvent& a = events[i];
                    const MirOperandEvent& c = events[j];
                    if (a.provenanceOnly || c.provenanceOnly ||
                        a.key.empty() || c.key.empty()) {
                        continue;
                    }
                    const bool aMutBorrow =
                        a.kind == MirEventKind::BorrowMut;
                    const bool cMutBorrow =
                        c.kind == MirEventKind::BorrowMut;
                    const bool aBorrow = aMutBorrow ||
                        a.kind == MirEventKind::Borrow;
                    const bool cBorrow = cMutBorrow ||
                        c.kind == MirEventKind::Borrow;
                    const bool aDestroy = a.kind == MirEventKind::Move ||
                        a.kind == MirEventKind::Mutate ||
                        a.kind == MirEventKind::Drop;
                    const bool cDestroy = c.kind == MirEventKind::Move ||
                        c.kind == MirEventKind::Mutate ||
                        c.kind == MirEventKind::Drop;
                    // Exclusivity over a root belongs to the
                    // place itself: borrowing an owned
                    // container `ref mut` (`stash(ref text,
                    // ref mut box)` where `box` already holds
                    // a closure viewing `text`) is exclusive
                    // over `box` only, and the capture guard
                    // root `text` it carries is shared, so it
                    // does not conflict with the shared
                    // `ref text` beside it -- exactly the
                    // frontend candidate rule. A view place
                    // (`ref mut`/`ref`/carrier) is exclusive
                    // over the root it points into, and a
                    // destroy of the owner place itself
                    // conflicts with any guard root naming it.
                    const auto exclusiveRoot =
                        [](const MirOperandEvent& event,
                           const Root& root, bool mutBorrow,
                           bool destroy) {
                            if (!mutBorrow && !destroy) {
                                return false;
                            }
                            return event.placeKind !=
                                       MirPlaceKind::Owned ||
                                   root.key == event.key;
                        };
                    std::string overlapName;
                    for (const Root& aRoot : rootsOf(a, provState)) {
                        for (const Root& cRoot : rootsOf(c, provState)) {
                            if (aRoot.key == cRoot.key &&
                                aRoot.key != staticRootKey &&
                                pathsOverlap(aRoot.path, cRoot.path) &&
                                ((exclusiveRoot(a, aRoot, aMutBorrow,
                                                aDestroy) &&
                                  cBorrow) ||
                                 (exclusiveRoot(c, cRoot, cMutBorrow,
                                                cDestroy) &&
                                  aBorrow))) {
                                overlapName =
                                    isAnonRootKey(cRoot.key)
                                        ? std::string(
                                              "a temporary value")
                                        : display(cRoot.name);
                            }
                        }
                    }
                    if (!overlapName.empty()) {
                        // A reborrow of a borrow in the same call is
                        // still two live views of one owner.
                        report("conflicting-borrows", b, c,
                               overlapName +
                                   " is borrowed and changed or borrowed "
                                   "again in the same call; split the call "
                                   "so one borrow finishes first");
                    }
                }
            }

            // Borrow bindings created by this very instruction:
            // a borrowed-owner drop scheduled beside the
            // creation (scan header over a temporary view, a
            // binding adopting a temporary projection) is the
            // lowering contract that the owner lives for the
            // construct/statement, not a destroy of the new
            // borrow. A drop in any later instruction while
            // the borrow is still live is a real conflict.
            std::unordered_set<std::string> createdHere;
            for (const MirOperandEvent& event : events) {
                if (!event.createsKey.empty()) {
                    createdHere.insert(event.createsKey);
                }
            }
            for (const MirOperandEvent& event : events) {
                if (event.provenanceOnly) {
                    continue;
                }
                // Redefining the owner destroys it for live
                // borrows; redefining a borrow carrier itself is
                // a rebind (the Borrow event beside it carries
                // any conflict with other live borrows).
                // Dropping a borrow carrier does not destroy
                // the root storage it views.
                const bool destroys = event.kind == MirEventKind::Mutate ||
                    event.kind == MirEventKind::Move ||
                    (event.kind == MirEventKind::Drop &&
                     !borrowBindingKeys.count(event.key)) ||
                    (event.kind == MirEventKind::Define && event.redefine &&
                     !borrowBindingKeys.count(event.key));
                // Destroying a place that itself roots a live
                // view (a closure environment slot) conflicts
                // even when that place is a borrow carrier
                // whose ordinary drop destroys no root storage.
                const bool destroysPlace =
                    event.kind == MirEventKind::Mutate ||
                    event.kind == MirEventKind::Move ||
                    event.kind == MirEventKind::Drop ||
                    (event.kind == MirEventKind::Define &&
                     event.redefine);
                // A borrow landing in a temp slot (projection
                // step `ref mut local.db` on the way to
                // `local.db.port`) is not yet a borrow anyone
                // holds: the binding/call that adopts the temp
                // carries the conflict check at its full path.
                const bool createsBorrow =
                    (event.kind == MirEventKind::Borrow ||
                     event.kind == MirEventKind::BorrowMut) &&
                    !(event.createsKey.empty() &&
                      !event.createsName.empty());
                if (!destroys && !createsBorrow && !destroysPlace) {
                    continue;
                }
                // Keyless events only act on a root when they
                // name a temporary slot: creating a borrow of
                // the temporary, or dropping/moving/mutating
                // the slot while a borrow of it is live.
                if (event.key.empty() && !isTempSlot(event.name)) {
                    continue;
                }
                const std::vector<Root> eventRoots = rootsOf(event, provState);
                for (size_t borrowIdx = 0;
                     borrowIdx < borrowKeys.size(); ++borrowIdx) {
                    if (!liveTest(liveBorrows, borrowIdx)) {
                        continue;
                    }
                    const std::string& borrowKey =
                        borrowKeys[borrowIdx];
                    if (borrowKey == event.key ||
                        borrowKey == event.createsKey ||
                        (destroys && createdHere.count(borrowKey))) {
                        continue;
                    }
                    const Provenance& prov = provenance[borrowKey];
                    const auto flowIt = provAt(provState, borrowKey);
                    const bool hasFlow = flowIt && flowIt->present;
                    const std::vector<Root>& borrowRoots = hasFlow
                        ? flowIt->roots
                        : prov.roots;
                    // Maker/result aggregate transfer: the
                    // borrower itself (or the aggregate
                    // already holding it) is the destination
                    // this move lands in, so the environment
                    // travels with the borrower.
                    if (event.kind == MirEventKind::Move &&
                        !event.aggregateDest.empty() &&
                        (borrowKey == event.aggregateDest ||
                         aggregateMembers[event.aggregateDest]
                             .count(borrowKey))) {
                        continue;
                    }
                    // The bound-result store itself
                    // (`bags.replace(0, Bag { fs: vec[m] })`
                    // kept by a bind/assign/push argument,
                    // `table.insert(1, ...)`): this very
                    // instruction moves the guarded element
                    // into the receiver, and the frontend
                    // guard retargets to the receiver and
                    // the handed-back result, so the
                    // receiver mutation destroys nothing
                    // under the carrier. Without this, a
                    // loop body's merged provenance still
                    // roots the receiver at the previous
                    // iteration's element (same binding
                    // keys) and the store conflicts with
                    // its own carrier. A later store over
                    // the receiver carries a different
                    // value whose roots do not name the
                    // guarded element, so it keeps the
                    // conflict, as do pop/assign-over.
                    if ((event.kind == MirEventKind::Mutate ||
                         event.kind ==
                             MirEventKind::BorrowMut) &&
                        !event.key.empty()) {
                        bool boundStoreSelf = false;
                        for (const MirOperandEvent& other :
                             events) {
                            if (other.provenanceOnly ||
                                other.boundStoreDest !=
                                    event.key) {
                                continue;
                            }
                            // The stored value's roots: its
                            // own binding key (a direct
                            // element), its flow roots, and
                            // for an aggregate construction
                            // temp the temp slot's roots
                            // (`Bag { fs: vec[m] }` chains
                            // `m` into the temp state).
                            std::vector<Root> storedRoots =
                                rootsOf(other, provState);
                            if (!other.key.empty()) {
                                storedRoots.push_back(
                                    Root{other.key,
                                         other.name, {}});
                            }
                            if (other.key.empty() &&
                                isTempSlot(other.name)) {
                                const auto temp = provAt(
                                    provState,
                                    tempStateKey(other.name));
                                if (temp && temp->present) {
                                    storedRoots.insert(
                                        storedRoots.end(),
                                        temp->roots.begin(),
                                        temp->roots.end());
                                }
                            }
                            for (const Root& storedRoot :
                                 storedRoots) {
                                if (storedRoot.key ==
                                    staticRootKey) {
                                    continue;
                                }
                                for (const Root& root :
                                     borrowRoots) {
                                    boundStoreSelf =
                                        boundStoreSelf ||
                                        storedRoot.key ==
                                            root.key;
                                }
                            }
                        }
                        if (boundStoreSelf) {
                            continue;
                        }
                    }
                    // Growth of the adopter container
                    // (`makers.push(other)` after
                    // `makers.push(m)`): no element
                    // drops, so the stored maker's
                    // environment slot a sibling borrows
                    // survives; a Span/view root is not a
                    // placeRoot and still conflicts with
                    // the reallocation.
                    if ((event.kind == MirEventKind::Mutate ||
                         event.kind ==
                             MirEventKind::BorrowMut) &&
                        event.growthMutate) {
                        bool envSlotRoot = false;
                        for (const Root& root : borrowRoots) {
                            if (!root.placeRoot) {
                                continue;
                            }
                            envSlotRoot = envSlotRoot ||
                                root.key == event.key;
                            for (const Root& eventRoot :
                                 eventRoots) {
                                envSlotRoot = envSlotRoot ||
                                    eventRoot.key == root.key;
                            }
                        }
                        if (envSlotRoot) {
                            continue;
                        }
                    }
                    // Keeping extraction (`val gone =
                    // table.remove(ref key)`): the
                    // element moves into the keeping
                    // place intact, so the receiver
                    // mutation destroys no stored
                    // element's environment slot; a
                    // Span/view root is not a placeRoot
                    // and still conflicts.
                    if ((event.kind == MirEventKind::Mutate ||
                         event.kind ==
                             MirEventKind::BorrowMut) &&
                        event.keepingExtractionMutate) {
                        bool envSlotRoot = false;
                        for (const Root& root : borrowRoots) {
                            if (!root.placeRoot) {
                                continue;
                            }
                            envSlotRoot = envSlotRoot ||
                                root.key == event.key;
                            for (const Root& eventRoot :
                                 eventRoots) {
                                envSlotRoot = envSlotRoot ||
                                    eventRoot.key == root.key;
                            }
                        }
                        if (envSlotRoot) {
                            continue;
                        }
                    }
                    // Plain maker move (`val m2 = m`): the
                    // environment slot transfers to the new
                    // plain binding and the borrower's root
                    // retargets there in the flow state, so
                    // this move destroys nothing under the
                    // derived result. A move rooted at a
                    // storage owner (a Span over a Vec) has
                    // no placeRoot and still conflicts.
                    // Stored-element move: a heap-stable
                    // element moving into aggregate or
                    // container storage keeps its buffer
                    // address, so a sibling borrowing it
                    // is not separated from its
                    // environment; the frontend guard on
                    // the adopter decides drop/consume
                    // before the carrier's last use.
                    if (event.kind == MirEventKind::Move &&
                        event.storedElementMove &&
                        !event.aggregateDest.empty()) {
                        bool elementRoot = false;
                        for (const Root& root : borrowRoots) {
                            elementRoot = elementRoot ||
                                root.key == event.key;
                        }
                        if (elementRoot) {
                            continue;
                        }
                    }
                    if (event.kind == MirEventKind::Move &&
                        !event.plainDest.empty() &&
                        event.plainDestFnValue) {
                        bool envSlotMove = false;
                        for (const Root& root : borrowRoots) {
                            envSlotMove = envSlotMove ||
                                root.key == event.key;
                        }
                        if (envSlotMove) {
                            continue;
                        }
                    }
                    const bool borrowMut = hasFlow
                        ? flowIt->mut
                        : prov.mut;
                    const std::string borrowName =
                        hasFlow && !flowIt->name.empty()
                            ? flowIt->name
                            : prov.name;
                    // Mutation/borrow through a reborrow nested
                    // under the live borrow is exempt; the reverse
                    // (touching the parent while the child is live)
                    // is a conflict. The flow state's parent set
                    // is the snapshot at derivation time.
                    const auto eventFlow = provAt(provState, event.key);
                    bool nestedUnder = isAncestor(borrowIdx, event.key);
                    if (eventFlow && eventFlow->present) {
                        for (const std::string& parent :
                             eventFlow->parents) {
                            nestedUnder =
                                nestedUnder || parent == borrowKey;
                        }
                    }
                    if (nestedUnder) {
                        continue;
                    }
                    for (const Root& root : borrowRoots) {
                        if (root.key == staticRootKey) {
                            continue;
                        }
                        bool overlaps = false;
                        if (event.kind == MirEventKind::Move) {
                            // Moving a place transfers that
                            // place; it does not destroy the
                            // owners the place merely captures
                            // or borrows through (a closure
                            // capturing a Span, a container of
                            // closures, the Fn transfer target
                            // inheriting those roots). Only a
                            // live borrow rooted at the moved
                            // place itself (or its anonymous
                            // temporary slot) conflicts; a
                            // view rooted at the place's
                            // environment slot is the
                            // placeOverlaps case below.
                            const std::string movedKey =
                                event.key.empty()
                                    ? anonRootKey(event.name)
                                    : event.key;
                            overlaps = root.key == movedKey &&
                                pathsOverlap(root.path, event.path);
                        } else {
                            for (const Root& eventRoot : eventRoots) {
                                overlaps = overlaps ||
                                    (root.key == eventRoot.key &&
                                     pathsOverlap(root.path,
                                                  eventRoot.path));
                            }
                        }
                        const bool placeOverlaps = destroysPlace &&
                            root.placeRoot && root.key == event.key &&
                            pathsOverlap(root.path, event.path);
                        if (destroys ? !overlaps && !placeOverlaps
                                     : createsBorrow ? !overlaps
                                                     : !placeOverlaps) {
                            continue;
                        }
                        if (destroys || placeOverlaps) {
                            const std::string destroyKey =
                                borrowKey + "|" + root.key + "|" +
                                std::to_string(event.span.line) + ":" +
                                std::to_string(event.span.column);
                            if (!reportedDestroys.insert(destroyKey)
                                     .second) {
                                continue;
                            }
                            const char* verb =
                                event.kind == MirEventKind::Move ? "moved"
                                : event.kind == MirEventKind::Drop
                                    ? "dropped"
                                    : "changed";
                            const std::string code =
                                event.kind == MirEventKind::Move
                                    ? "move-while-borrowed"
                                : event.kind == MirEventKind::Drop
                                    ? "drop-while-borrowed"
                                    : "mutate-while-borrowed";
                            report(code, b, event,
                                   (isAnonRootKey(root.key)
                                        ? std::string(
                                              "a temporary value")
                                        : display(root.name)) +
                                       " is " + verb +
                                       " while " + display(borrowName) +
                                       " still borrows it; finish using " +
                                       display(borrowName) +
                                       " first, or copy the value it needs "
                                       "into its own variable");
                        } else if (event.kind ==
                                       MirEventKind::BorrowMut ||
                                   borrowMut) {
                            report("conflicting-borrows", b, event,
                                   (isAnonRootKey(root.key)
                                        ? std::string(
                                              "a temporary value")
                                        : display(root.name)) +
                                       " is borrowed again while " +
                                       display(borrowName) +
                                       " still borrows it; finish using " +
                                       display(borrowName) +
                                       " before borrowing " +
                                       (isAnonRootKey(root.key)
                                            ? std::string(
                                                  "a temporary value")
                                            : display(root.name)) +
                                       " again");
                        }
                    }
                }
            }
        }
    }
}

} // namespace borrow_check_detail

} // namespace claw::frontend::mir_analysis
