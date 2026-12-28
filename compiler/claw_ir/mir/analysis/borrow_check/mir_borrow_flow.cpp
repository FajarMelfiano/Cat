// Forward flow-sensitive provenance: snapshot resolution
// and per-instruction transfer (see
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

ProvState BorrowCheckState::resolveSource(const MirOperandEvent& event, const ProvStateMap& pre) {
    ProvState snap;
    snap.present = true;
    snap.name = event.createsName;
    snap.mut = event.kind == MirEventKind::BorrowMut;
    if (event.envOwned) {
        snap.envKind = EnvKind::EnvOwned;
        snap.roots.push_back(Root{anonRootKey(event.valueText),
                                  event.valueText, {}, true});
        return snap;
    }
    if (event.rootPlace) {
        // Closure-call receiver place root, suppressed for
        // a proven no-owned-environment receiver.
        const ProvState* receiver = nullptr;
        std::shared_ptr<const ProvState> found;
        if (!event.key.empty() && event.path.empty()) {
            found = provAt(pre, event.key);
        } else if (event.key.empty()) {
            found = provAt(pre, tempStateKey(event.valueText));
        }
        if (found && found->present) {
            receiver = found.get();
        }
        if (receiver &&
            receiver->envKind == EnvKind::ProvenNoEnv) {
            snap.envKind = EnvKind::ProvenNoEnv;
            snap.roots.push_back(
                Root{staticRootKey, "static text", {}});
            return snap;
        }
        snap.envKind = receiver ? receiver->envKind
                                : EnvKind::Unknown;
        if (!event.key.empty()) {
            snap.roots.push_back(
                Root{event.key, event.name, event.path, true});
        } else {
            snap.roots.push_back(
                Root{anonRootKey(event.valueText),
                     event.valueText, event.path, true});
        }
        return snap;
    }
    const auto temp = provAt(pre, tempStateKey(event.valueText));
    if ((event.key.empty() ||
         event.key.rfind("$name:", 0) == 0) &&
        temp && temp->present &&
        event.valueText != event.createsName) {
        snap = *temp;
        for (Root& root : snap.roots) {
            root.path = joinPath(root.path, event.path);
        }
        if (snap.roots.empty() && isTempSlot(event.valueText)) {
            // The temp slot holds a value whose underlying
            // owner this layer cannot name (an unknown
            // carrier result): root at the slot itself and
            // keep the unresolved flag, so applySnapshot
            // stays conservative on a rebind.
            snap.roots.push_back(Root{anonRootKey(event.valueText),
                                      event.valueText,
                                      event.path});
        }
        if (event.ownerPlace && isTempSlot(event.valueText)) {
            // A view derived from a temporary storage
            // owner (`make_vec().span()`) borrows that
            // temp slot beside any capture roots, the
            // same owner-place rule as a named owner.
            const std::string anon = anonRootKey(event.valueText);
            const bool represented = std::any_of(
                snap.roots.begin(), snap.roots.end(),
                [&](const Root& root) {
                    return root.key == anon &&
                        root.path == event.path;
                });
            if (!represented) {
                snap.roots.push_back(
                    Root{anon, event.valueText, event.path});
            }
        }
        snap.mut = snap.mut ||
            event.kind == MirEventKind::BorrowMut;
        if (event.provenNoEnv &&
            snap.envKind == EnvKind::Unknown) {
            snap.envKind = EnvKind::ProvenNoEnv;
        }
        if (event.fnCarrier && event.provenanceOnly &&
            !event.createsKey.empty()) {
            for (Root& root : snap.roots) {
                if (root.placeRoot && isAnonRootKey(root.key)) {
                    root.key = event.createsKey;
                    root.name = event.createsName.empty()
                        ? event.name
                        : event.createsName;
                    root.path = event.path;
                }
            }
        }
        if (!event.createsName.empty()) {
            snap.name = event.createsName;
        }
        return snap;
    }
    if (isStaticLiteral(event.valueText) ||
        event.key == staticRootKey) {
        snap.roots.push_back(
            Root{staticRootKey, "static text", {}});
        snap.mut = false;
        if (event.provenNoEnv) {
            snap.envKind = EnvKind::ProvenNoEnv;
        }
        return snap;
    }
    if (!event.key.empty()) {
        const auto source = provAt(pre, event.key);
        if (source && source->present) {
            snap.envKind = source->envKind;
            for (const Root& root : source->roots) {
                snap.roots.push_back(Root{
                    root.key, root.name,
                    joinPath(root.path, event.path),
                    root.placeRoot});
            }
            if (event.ownerPlace) {
                // A view derived from a storage-owner or
                // explicit ref place borrows that place
                // itself, beside any capture roots the
                // place's value carries: a non-capturing
                // `Vec[fn]` owner proved only the static/
                // empty capture set, so following its state
                // alone left a live `Span[fn]` guarding no
                // owner and push under it passed this gate.
                const bool represented = std::any_of(
                    snap.roots.begin(), snap.roots.end(),
                    [&](const Root& root) {
                        return root.key == event.key &&
                            root.path == event.path;
                    });
                if (!represented) {
                    snap.roots.push_back(Root{
                        event.key, event.name, event.path,
                        true});
                }
            }
            addParent(snap, event.key);
            for (const std::string& parent :
                 source->parents) {
                addParent(snap, parent);
            }
            snap.unresolved = source->unresolved;
            return snap;
        }
        snap.roots.push_back(
            Root{event.key, event.name, event.path,
                 event.fnCarrier});
        if (event.provenNoEnv) {
            snap.envKind = EnvKind::ProvenNoEnv;
        }
        if (borrowBindingKeys.count(event.key)) {
            addParent(snap, event.key);
            snap.unresolved = !provenance.count(event.key);
        }
        return snap;
    }
    // Anonymous temporary with no tracked temp state: the
    // borrow roots at the temporary slot named by the
    // projection/scan/pick source stamp. The escape check
    // above still owns storing it past its construct.
    if (isTempSlot(event.name)) {
        snap.roots.push_back(
            Root{anonRootKey(event.name), event.name, event.path});
        return snap;
    }
    if (isTempSlot(event.valueText)) {
        snap.roots.push_back(Root{anonRootKey(event.valueText),
                                  event.valueText, event.path});
        return snap;
    }
    snap.unresolved = true;
    return snap;
}

std::shared_ptr<const ProvState> BorrowCheckState::unionSlot(const std::shared_ptr<const ProvState>& current, const ProvState& snap) {
    if (!snap.present) {
        return current;
    }
    if (!current) {
        return std::make_shared<const ProvState>(snap);
    }
    if (provStateEqual(*current, snap)) {
        return current;
    }
    ProvState merged = *current;
    unionProvState(merged, snap);
    if (provStateEqual(*current, merged)) {
        return current;
    }
    return std::make_shared<const ProvState>(
        std::move(merged));
}

std::shared_ptr<const ProvState> BorrowCheckState::applySnapshot(std::shared_ptr<const ProvState> current, const std::string& target, const ProvState& snap, bool unionInto) {
    // An unknown value (unresolved, and no named root --
    // at most the anonymous temporary slot it was read
    // from) never clears the previous roots: it may borrow
    // the same owner, and the frontend multi-candidate
    // guard owns the owners this layer cannot name. The
    // temporary root unions in beside the previous roots.
    const bool onlyAnonRoots =
        !snap.roots.empty() &&
        std::all_of(snap.roots.begin(), snap.roots.end(),
                    [](const Root& root) {
                        return isAnonRootKey(root.key);
                    });
    if (snap.unresolved &&
        (snap.roots.empty() || onlyAnonRoots)) {
        if (!current || !current->present) {
            return std::make_shared<const ProvState>(snap);
        }
        std::shared_ptr<const ProvState> result =
            unionSlot(current, snap);
        if (result->name.empty() && !snap.name.empty()) {
            ProvState named = *result;
            named.name = snap.name;
            result = std::make_shared<const ProvState>(
                std::move(named));
        }
        return result;
    }
    std::shared_ptr<const ProvState> result = current;
    if (unionInto) {
        result = unionSlot(current, snap);
    } else if (!current ||
               !provStateEqual(*current, snap)) {
        // Keep the shared value when the rebind writes
        // the same provenance the slot already holds
        // (a carrier rebound to the same owner inside a
        // scan): pointer sharing keeps the fixpoint
        // compares cheap on revisits.
        result = std::make_shared<const ProvState>(snap);
    }
    if (result->name.empty()) {
        const auto named = bindingNames.find(target);
        if (named != bindingNames.end()) {
            ProvState namedState = *result;
            namedState.name = named->second;
            result = std::make_shared<const ProvState>(
                std::move(namedState));
        }
    }
    return result;
}

ProvState BorrowCheckState::staticSnapshot(const std::string& name) {
    ProvState snap;
    snap.present = true;
    snap.roots.push_back(Root{staticRootKey, "static text", {}});
    snap.name = name;
    snap.envKind = EnvKind::ProvenNoEnv;
    return snap;
}

ProvState BorrowCheckState::unknownSnapshot(const std::string& name, bool mut) {
    ProvState snap;
    snap.present = true;
    snap.unresolved = true;
    snap.mut = mut;
    snap.name = name;
    return snap;
}

ProvStateMap BorrowCheckState::transferInst(const EventList& events, const ProvStateMap& in) {
    const ProvStateMap& pre = in;
    std::vector<TransferAction>& actions =
        transferActions;
    std::vector<std::string>& created =
        transferCreated;
    actions.clear();
    created.clear();
    const auto createdContains =
        [&](const std::string& target) {
            return std::find(created.begin(),
                             created.end(), target) !=
                   created.end();
        };
    const auto createdInsert =
        [&](const std::string& target) {
            if (!createdContains(target)) {
                created.push_back(target);
            }
        };
    for (size_t ei = 0; ei < events.size(); ++ei) {
        const MirOperandEvent& event = events[ei];
        if ((event.kind == MirEventKind::Borrow ||
             event.kind == MirEventKind::BorrowMut) &&
            (!event.createsKey.empty() ||
             !event.createsName.empty())) {
            const bool tempTarget = event.createsKey.empty();
            const std::string target = tempTarget
                ? tempStateKey(event.createsName)
                : event.createsKey;
            const bool unionInto = createdContains(target) ||
                (event.provenanceOnly && !event.scopedCarrier &&
                 !tempTarget);
            actions.push_back(TransferAction{
                target, resolveSource(event, pre), unionInto});
            createdInsert(target);
            continue;
        }
        if (event.kind != MirEventKind::Define) {
            continue;
        }
        const MirOperandEvent* init =
            ei > 0 ? &events.front() : nullptr;
        const bool initIsBorrow = init && !init->key.empty() &&
            (init->placeKind == MirPlaceKind::Ref ||
             init->placeKind == MirPlaceKind::RefMut ||
             init->placeKind == MirPlaceKind::Carrier ||
             // An Fn-carrier copy (`var g = f`) inherits
             // the source closure's environment knowledge,
             // so a static copy stays proven no-env.
             event.fnCarrier);
        // Moving an Fn value/container into the target is
        // an ownership transfer, not a borrow of the
        // source slot (mirrors the creation collection):
        // a root at the source slot moves to the target
        // slot, the source parent link drops, and an
        // unknown-origin value (parameter) roots at the
        // target slot itself. A borrow-carrier copy
        // (init kind Borrow/Read) keeps the source root.
        const bool fnTransfer = initIsBorrow && event.fnCarrier &&
            init->kind == MirEventKind::Move &&
            init->key != event.key;
        const auto transferSnapshot =
            [&](ProvState snap, const std::string& targetKey,
                const std::string& targetName) {
                for (Root& root : snap.roots) {
                    if (root.key == init->key) {
                        root.key = targetKey;
                        root.name = targetName;
                        root.placeRoot = true;
                    }
                }
                std::vector<std::string> parents;
                for (const std::string& parent : snap.parents) {
                    if (parent != init->key &&
                        parent != targetKey) {
                        parents.push_back(parent);
                    }
                }
                snap.parents = std::move(parents);
                if (snap.roots.empty() && !snap.unresolved &&
                    snap.envKind != EnvKind::ProvenNoEnv) {
                    snap.roots.push_back(Root{targetKey,
                                              targetName, {},
                                              true});
                }
                return snap;
            };
        if (event.key.empty()) {
            // Temp slot binding/store (branch result slot).
            const std::string target = tempStateKey(event.name);
            if (createdContains(target)) {
                continue;
            }
            if (!event.initialized) {
                TransferAction action;
                action.target = target;
                action.erase = true;
                actions.push_back(std::move(action));
            } else {
                const auto temp =
                    provAt(pre, tempStateKey(event.valueText));
                if (temp && temp->present &&
                    event.valueText != event.name) {
                    actions.push_back(TransferAction{
                        target, *temp, false});
                } else if (isStaticLiteral(event.valueText)) {
                    actions.push_back(TransferAction{
                        target, staticSnapshot(event.name),
                        false});
                } else if (initIsBorrow) {
                    ProvState snap = resolveSource(*init, pre);
                    if (fnTransfer) {
                        snap = transferSnapshot(
                            std::move(snap),
                            anonRootKey(event.name), event.name);
                    }
                    actions.push_back(TransferAction{
                        target, snap, false});
                } else {
                    actions.push_back(TransferAction{
                        target,
                        unknownSnapshot(event.name, false),
                        false});
                }
            }
            createdInsert(target);
            continue;
        }
        const std::string& target = event.key;
        if (createdContains(target)) {
            continue;
        }
        if (!event.initialized) {
            TransferAction action;
            action.target = target;
            action.erase = true;
            actions.push_back(std::move(action));
            continue;
        }
        const bool borrowTyped =
            event.placeKind == MirPlaceKind::Ref ||
            event.placeKind == MirPlaceKind::RefMut ||
            event.placeKind == MirPlaceKind::Carrier;
        const auto temp = provAt(pre, tempStateKey(event.valueText));
        const bool tempPresent = temp && temp->present &&
            event.valueText != event.name;
        if (!borrowTyped && !borrowBindingKeys.count(target) &&
            !tempPresent && !event.fnCarrier) {
            // Plain owned/plain (re)define: no borrow state.
            TransferAction action;
            action.target = target;
            action.erase = true;
            actions.push_back(std::move(action));
            continue;
        }
        if (tempPresent) {
            ProvState snap = *temp;
            snap.mut = snap.mut ||
                event.placeKind == MirPlaceKind::RefMut;
            snap.name = event.name;
            if (event.fnCarrier ||
                event.placeKind == MirPlaceKind::Owned) {
                for (Root& root : snap.roots) {
                    if (root.placeRoot &&
                        isAnonRootKey(root.key)) {
                        root.key = target;
                        root.name = event.name;
                        root.path = {};
                    }
                }
            }
            actions.push_back(TransferAction{
                target, snap, false});
        } else if (isStaticLiteral(event.valueText)) {
            actions.push_back(TransferAction{
                target, staticSnapshot(event.name), false});
        } else if (init && init->key == target) {
            // Self copy keeps the held value's provenance.
            TransferAction action;
            action.target = target;
            action.keepSelf = true;
            action.keepSelfName = event.name;
            actions.push_back(std::move(action));
        } else if (initIsBorrow) {
            ProvState snap = resolveSource(*init, pre);
            if (fnTransfer) {
                snap = transferSnapshot(std::move(snap), target,
                                        event.name);
            }
            snap.mut = snap.mut ||
                event.placeKind == MirPlaceKind::RefMut;
            snap.name = event.name;
            if (event.fnCarrier ||
                event.placeKind == MirPlaceKind::Owned) {
                for (Root& root : snap.roots) {
                    if (root.placeRoot &&
                        isAnonRootKey(root.key)) {
                        root.key = target;
                        root.name = event.name;
                        root.path = {};
                    }
                }
            }
            actions.push_back(TransferAction{
                target, snap, false});
        } else {
            actions.push_back(TransferAction{
                target,
                unknownSnapshot(
                    event.name,
                    event.placeKind == MirPlaceKind::RefMut),
                false});
        }
        if (fnTransfer && init) {
            const auto borrowers =
                envRootBorrowers.find(init->key);
            if (borrowers != envRootBorrowers.end()) {
                for (const std::string& borrowerKey :
                     borrowers->second) {
                    if (borrowerKey == target ||
                        createdContains(borrowerKey)) {
                        continue;
                    }
                    const auto slotState =
                        provAt(pre, borrowerKey);
                    if (!slotState ||
                        !slotState->present) {
                        continue;
                    }
                    ProvState snap = *slotState;
                    bool retargeted = false;
                    for (Root& root : snap.roots) {
                        if (root.key == init->key) {
                            root.key = target;
                            root.name = event.name;
                            root.path = {};
                            retargeted = true;
                        }
                    }
                    if (retargeted) {
                        actions.push_back(
                            TransferAction{borrowerKey,
                                           snap, false});
                    }
                }
            }
        }
        createdInsert(target);
    }
    // Apply actions to touched slots only; copy the
    // whole map only when a slot actually changes.
    std::vector<std::pair<
        size_t, std::shared_ptr<const ProvState>>>&
        touched = transferTouched;
    touched.clear();
    const auto currentSlot =
        [&](size_t slot)
        -> std::shared_ptr<const ProvState> {
        for (const auto& [touchedSlot, value] : touched) {
            if (touchedSlot == slot) {
                return value;
            }
        }
        const auto* value = in.find(slot);
        return value ? *value : nullptr;
    };
    for (const TransferAction& action : actions) {
        const auto slot = provSlot(action.target);
        if (!slot.has_value()) {
            continue;
        }
        std::shared_ptr<const ProvState> next;
        if (action.erase) {
            next = nullptr;
        } else if (action.keepSelf) {
            next = currentSlot(*slot);
            if (!next) {
                next = std::make_shared<const ProvState>(
                    unknownSnapshot(action.keepSelfName,
                                    false));
            }
        } else {
            next = applySnapshot(currentSlot(*slot),
                                 action.target, action.snap,
                                 action.unionInto);
        }
        bool recorded = false;
        for (auto& [touchedSlot, value] : touched) {
            if (touchedSlot == *slot) {
                value = next;
                recorded = true;
            }
        }
        if (!recorded) {
            touched.emplace_back(*slot, next);
        }
    }
    ProvStateMap result = in;
    for (const auto& [slot, value] : touched) {
        result = value ? result.set(slot, value)
                       : result.erase(slot);
    }
    return result;
}

void BorrowCheckState::prepareForwardFlow() {
    // --- Forward flow-sensitive provenance -------------------------
    // The flow-insensitive provenance above names every root a
    // borrow binding may ever hold; that rejects a carrier
    // rebound to a payload-less value (`c = None`,
    // `r = Fail(...)`, `s = "static"`) on every path reaching
    // an owner mutation, and a mutation in the branch where
    // the carrier holds `None` while the other branch assigns
    // `Some(view)`. This forward may-dataflow tracks, per
    // program point, the roots the value currently held may
    // borrow: a known rebind replaces the state (payload-less
    // is the static root), an unknown rebind keeps the
    // previous roots and marks the state unresolved, joins
    // union, and loops iterate to a fixpoint so a back edge
    // carrying `Some(view)` reaches a mutation at the loop
    // head. The conflict scan below reads roots/mut/parents
    // from this state when present and falls back to the
    // flow-insensitive provenance otherwise, so a state the
    // dataflow cannot prove never drops a root.
    initialProv = emptyProvMap();
    for (const std::string& key : borrowBindingKeys) {
        if (definedInFunction.count(key) || !provenance.count(key)) {
            continue;
        }
        // Borrow parameter: the owner lives outside, rooted at
        // the parameter identity itself.
        ProvState state;
        state.present = true;
        state.roots = provenance[key].roots;
        for (const ParentLink& parent : provenance[key].parents) {
            addParent(state, parent.key);
        }
        state.mut = provenance[key].mut;
        state.unresolved = provenance[key].unresolved;
        state.name = provenance[key].name;
        initialProv = initialProv.set(
            *provSlot(key),
            std::make_shared<const ProvState>(std::move(state)));
    }

    // Snapshot of the value a creation/adoption event reads,
    // resolved against the state before the instruction.

    // Slot-level form of applying a snapshot: returns the
    // slot's new shared value, or the current one when
    // nothing semantic changes. The forward state is a
    // persistent slot map (below), so
    // a transfer that changes no slot -- the common case
    // when a nested scan header is revisited with the
    // same carrier provenance -- reuses the predecessor
    // state object instead of copying hundreds of slot
    // pointers (with atomic refcount traffic) per revisit.


    // Transfer one instruction: creations and defines replace
    // (or, for aggregate field stores and several provenance
    // sources into one temp, union) the target state with a
    // snapshot of the value read, resolved pre-instruction.
    // The state moves through the transfer: copying the
    // whole provenance map per instruction made nested
    // scans cubic (map size, block count, and worklist
    // revisits all grow with nesting depth). Snapshots
    // still resolve against the pre-instruction state:
    // they are all collected first, then applied in
    // order to the moved-in state.
    // The forward state is the persistent slot map
    // itself (copying it is one root pointer): joins
    // prune at shared subtrees, and a transfer/join that
    // changes no slot returns the predecessor map, so
    // identity detects the no-op.
    emptyFlow = emptyProvMap();
    initialFlow = initialProv;
    // Borrowers rooted at an environment slot, by root
    // key: an Fn ownership transfer of that slot to a
    // plain binding (`val m2 = m`) retargets those
    // borrowers' roots to the new binding, so consuming
    // or dropping the new binding while a derived result
    // lives still conflicts exactly as consuming the
    // maker did.
    for (const auto& [borrowKey, prov] : provenance) {
        for (const Root& root : prov.roots) {
            if (!root.key.empty()) {
                envRootBorrowers[root.key].push_back(
                    borrowKey);
            }
        }
    }

    // Scratch reused across transfer calls (never
    // re-entered: resolveSource/applySnapshot do not
    // transfer): a fresh actions vector and created
    // hash set per instruction per worklist pop was
    // allocation traffic proportional to pops, and the
    // created set holds at most one entry per event in
    // the instruction, so a linear scan is exact and
    // cheaper than hashing every target key.

    blockHasTryFail.assign(count, 0);
    for (const MirEdge& edge : cfg.edges) {
        if (edge.kind == MirEdgeKind::TryFail) {
            blockHasTryFail[edge.from] = 1;
        }
    }
    // Slots a block's transfer can read or write: the
    // source and target slots of its borrow creations
    // and defines (resolveSource reads the event key
    // and the value temp; applySnapshot reads the
    // target's current value), plus the borrower slots
    // an Fn ownership transfer retargets. Every other
    // slot passes through the block untouched, so the
    // transfer's effect is a delta over these slots
    // that depends only on their exact contents.
    blockRelevantSlots.assign(count, {});
    for (size_t b = 0; b < count; ++b) {
        std::vector<size_t>& relevant =
            blockRelevantSlots[b];
        const auto addKey = [&](const std::string& key) {
            if (const auto slot = provSlot(key)) {
                relevant.push_back(*slot);
            }
        };
        const auto addTemp = [&](const std::string& name) {
            addKey(tempStateKey(name));
        };
        for (const EventList& events : blockEvents[b]) {
            for (size_t ei = 0; ei < events.size(); ++ei) {
                const MirOperandEvent& event = events[ei];
                if ((event.kind == MirEventKind::Borrow ||
                     event.kind ==
                         MirEventKind::BorrowMut) &&
                    (!event.createsKey.empty() ||
                     !event.createsName.empty())) {
                    addKey(event.key);
                    addTemp(event.valueText);
                    if (event.createsKey.empty()) {
                        addTemp(event.createsName);
                    } else {
                        addKey(event.createsKey);
                    }
                    continue;
                }
                if (event.kind != MirEventKind::Define) {
                    continue;
                }
                addTemp(event.valueText);
                if (event.key.empty()) {
                    addTemp(event.name);
                } else {
                    addKey(event.key);
                }
                const MirOperandEvent* init =
                    ei > 0 ? &events.front() : nullptr;
                if (!init) {
                    continue;
                }
                addKey(init->key);
                addTemp(init->valueText);
                const bool initIsBorrow =
                    !init->key.empty() &&
                    (init->placeKind == MirPlaceKind::Ref ||
                     init->placeKind ==
                         MirPlaceKind::RefMut ||
                     init->placeKind ==
                         MirPlaceKind::Carrier ||
                     event.fnCarrier);
                const bool fnTransfer = initIsBorrow &&
                    event.fnCarrier &&
                    init->kind == MirEventKind::Move &&
                    init->key != event.key;
                if (fnTransfer) {
                    const auto borrowers =
                        envRootBorrowers.find(init->key);
                    if (borrowers !=
                        envRootBorrowers.end()) {
                        for (const std::string& borrowerKey :
                             borrowers->second) {
                            addKey(borrowerKey);
                        }
                    }
                }
            }
        }
        std::sort(relevant.begin(), relevant.end());
        relevant.erase(
            std::unique(relevant.begin(), relevant.end()),
            relevant.end());
    }
    // Slot liveness for the forward state: which slots'
    // incoming values a block can still read (its transfer
    // reads, plus the conflict scan's reads of the state
    // before each instruction), and which it writes.
    // Edge states are pruned to the successor's live-in
    // slots below. Without pruning, a slot defined inside
    // a scan/loop body (the scan item, the span temp, a
    // body-local carrier) rides the back edge into the
    // header state and from there into every outer
    // header, so each header state grows one slot per
    // nesting level and the worklist revisits every block
    // once per level (41k pops for 601 blocks at depth
    // 200, each pop joining and comparing states of
    // O(depth) slots). A pruned slot is one no successor
    // block reads before rewriting it, so neither the
    // transfer nor the conflict scan can observe its
    // absence: every state read is a gen read here or a
    // read of a slot written earlier in the same block,
    // and a live borrow's slot is read by the use event
    // that keeps it live. The one subtle read is
    // applySnapshot's unknown-value union with the
    // target's previous roots: a write whose snapshot
    // may be unresolved therefore reads its target,
    // unless the snapshot is provably resolved (a static
    // value, an environment/place root, or a borrow of a
    // plain owner place with no tracked provenance, whose
    // snapshot roots at that place and is never
    // unresolved). A define from a temp slot written
    // earlier in the same block by a provably resolved
    // creation (`%t = data.span()` then `val v = %t`, the
    // carrier-per-level shape) is the same case one step
    // removed: the temp's snapshot has a named root (or
    // is static/environment-rooted), so applySnapshot
    // replaces the target's previous roots instead of
    // unioning them, and the define does not read its
    // target. Treating it as a read made every body-local
    // carrier slot live-in at every outer header, so the
    // slot climbed one header per worklist sweep and the
    // forward provenance worklist popped O(depth^2) times
    // (80k pops for 601 blocks at depth 200) even though
    // each pop's delta was a slot no outer block reads.
    // The resolved-written tracking below is per block
    // and exact: a slot counts only while its last write
    // in the block is a creation/define whose snapshot
    // cannot be the unresolved empty/anonymous form
    // applySnapshot unions into the previous value.
}

} // namespace borrow_check_detail

} // namespace claw::frontend::mir_analysis
