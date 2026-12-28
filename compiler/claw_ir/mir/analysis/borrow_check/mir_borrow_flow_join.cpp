// Slot liveness, block transfer, and predecessor joins for
// the forward provenance flow (see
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

bool BorrowCheckState::creationResolved(const MirOperandEvent& event) {
        if (event.envOwned || event.rootPlace ||
            isStaticLiteral(event.valueText) ||
            event.key == staticRootKey) {
            return true;
        }
        return !event.key.empty() &&
               !borrowBindingKeys.count(event.key) &&
               !provenance.count(event.key);
}

ProvStateMap BorrowCheckState::pruneToLiveIn(const ProvStateMap& state, size_t block) {
        const SlotSet& live = slotLiveIn[block];
        ProvStateMap result = state;
        if (slotCount - slotLiveCount[block] <
            state.size()) {
            for (size_t w = 0; w < slotWords; ++w) {
                uint64_t deadBits = ~live[w];
                if (w == slotWords - 1 &&
                    slotCount % 64 != 0) {
                    deadBits &=
                        (uint64_t{1} << (slotCount % 64)) -
                        1;
                }
                while (deadBits != 0) {
                    const unsigned bit =
                        __builtin_ctzll(deadBits);
                    deadBits &= deadBits - 1;
                    const size_t slot = w * 64 + bit;
                    if (result.find(slot)) {
                        result = result.erase(slot);
                    }
                }
            }
            return result;
        }
        // One bulk traversal instead of collecting
        // the dead slots and erasing them one at a
        // time: each single erase path-copied the
        // root-to-leaf path, and a carrier-per-level
        // back-edge state holds O(depth) slots of
        // which most are dead at an outer header, so
        // the per-slot erases were the prune's
        // dominant cost per worklist pop. The kept
        // set, the canonical trie shape, and the
        // identity of an unchanged state are exactly
        // the erase sequence's.
        return state.retainKeys([&](size_t slot) {
            return ((live[slot / 64] >> (slot % 64)) &
                    uint64_t{1}) != 0;
        });
}

bool BorrowCheckState::provStateExactEqual(const ProvState& a, const ProvState& b) {
        if (a.present != b.present || a.mut != b.mut ||
            a.unresolved != b.unresolved ||
            a.envKind != b.envKind || a.name != b.name ||
            a.roots.size() != b.roots.size() ||
            a.parents != b.parents) {
            return false;
        }
        for (size_t i = 0; i < a.roots.size(); ++i) {
            const Root& left = a.roots[i];
            const Root& right = b.roots[i];
            if (left.key != right.key ||
                left.name != right.name ||
                left.path != right.path ||
                left.placeRoot != right.placeRoot) {
                return false;
            }
        }
        return true;
}

BlockTransfer BorrowCheckState::transferBlock(size_t b, const ProvStateMap& in) {
    TransferCache& cache = transferCaches[b];
    if (cache.valid && !blockHasTryFail[b]) {
        if (in.sharesRootWith(cache.in)) {
            BlockTransfer result;
            result.out = cache.out;
            return result;
        }
        bool relevantSame = true;
        for (const size_t slot :
             blockRelevantSlots[b]) {
            const auto* current = in.find(slot);
            const auto* cached = cache.in.find(slot);
            if (!current || !cached) {
                relevantSame = !current && !cached;
            } else if (*current != *cached &&
                       !provStateExactEqual(**current,
                                            **cached)) {
                relevantSame = false;
            }
            if (!relevantSame) {
                break;
            }
        }
        if (relevantSame) {
            BlockTransfer result;
            result.out = in;
            for (const auto& [slot, value] :
                 cache.delta) {
                result.out =
                    value ? result.out.set(slot, value)
                          : result.out.erase(slot);
            }
            return result;
        }
    }
    BlockTransfer result;
    ProvStateMap state = in;
    for (const EventList& events : blockEvents[b]) {
        state = transferInst(events, state);
        // Mid-block states are read only by try-fail
        // edges; recording a full map copy after every
        // instruction of every block is the other half
        // of the nested-scan cubic cost.
        if (blockHasTryFail[b]) {
            result.afterInst.push_back(state);
        }
    }
    result.out = state;
    if (!blockHasTryFail[b]) {
        cache.delta.clear();
        for (const size_t slot :
             blockRelevantSlots[b]) {
            const auto* before = in.find(slot);
            const auto* after = state.find(slot);
            const std::shared_ptr<const ProvState>
                beforeValue =
                    before ? *before : nullptr;
            const std::shared_ptr<const ProvState>
                afterValue = after ? *after : nullptr;
            if (beforeValue != afterValue) {
                cache.delta.emplace_back(slot,
                                         afterValue);
            }
        }
        cache.in = in;
        cache.out = state;
        cache.valid = true;
    }
    return result;
}

bool BorrowCheckState::slotSubset(const ProvStateMap& smaller, const ProvStateMap& larger) {
        return smaller.isSubsetOf(
            larger,
            [&](const std::shared_ptr<const ProvState>&
                    source,
                const std::shared_ptr<const ProvState>*
                    current) {
                return current && *current &&
                       (source == *current ||
                        provStateSubset(*source,
                                        **current));
            });
}

ProvStateMap BorrowCheckState::unionInto(const ProvStateMap& into, const ProvStateMap& candidate) {
        return into.unionWith(
            candidate,
            [&](const std::shared_ptr<const ProvState>&
                    current,
                const std::shared_ptr<const ProvState>&
                    source) {
                return current == source
                           ? current
                           : unionSlot(current, *source);
            });
}

ProvStateMap BorrowCheckState::joinPredecessors(size_t b, const MustEnterScan* onlyRegion, bool seedInitial) {
        // Candidates on the stack: a join runs per
        // worklist pop, and most blocks have one or
        // two predecessor edges, so a heap vector per
        // pop was allocation traffic proportional to
        // pops. Overflow (many predecessors) spills
        // to a vector with the same contents/order.
        std::array<ProvStateMap, 8> stackCandidates;
        std::vector<ProvStateMap> heapCandidates;
        size_t candidateCount = 0;
        const auto addCandidate =
            [&](const ProvStateMap& candidate) {
                if (candidateCount <
                    stackCandidates.size()) {
                    stackCandidates[candidateCount++] =
                        candidate;
                } else {
                    if (heapCandidates.empty()) {
                        heapCandidates.assign(
                            stackCandidates.begin(),
                            stackCandidates.end());
                    }
                    heapCandidates.push_back(candidate);
                    ++candidateCount;
                }
            };
        if (seedInitial) {
            addCandidate(initialFlow);
        }
        for (const size_t edgeIndex : cfg.predecessors[b]) {
            if (!edgeProvSet[edgeIndex]) {
                continue;
            }
            const MirEdge& edge = cfg.edges[edgeIndex];
            if (onlyRegion && !onlyRegion->region[edge.from]) {
                continue;
            }
            addCandidate(edgeProv[edgeIndex]);
        }
        if (candidateCount == 0) {
            return emptyFlow;
        }
        const ProvStateMap* candidates =
            heapCandidates.empty()
                ? stackCandidates.data()
                : heapCandidates.data();
        if (candidateCount == 1) {
            return candidates[0];
        }
        size_t largestIdx = 0;
        for (size_t i = 1; i < candidateCount; ++i) {
            if (candidates[i].size() >
                candidates[largestIdx].size()) {
                largestIdx = i;
            }
        }
        ProvStateMap largest = candidates[largestIdx];
        // Delta join: a predecessor edge state grows
        // one carrier slot at a time as the nest's
        // live set propagates out, so a header is
        // revisited O(depth) times with a one-slot
        // change, and the full join below (subset
        // test plus union walk over every present
        // slot, the two candidates sharing few
        // subtrees because they were built along
        // different paths) made each revisit
        // O(depth). Successive versions of one
        // candidate are path-copy related, so their
        // diff is the changed slots alone; only
        // those slots are re-folded over the current
        // candidates, in the full join's fold order
        // (largest first, then the rest in order),
        // which reproduces its slot set and values
        // exactly for the changed slots; an unchanged
        // slot keeps the previous joined value, which
        // the full join would reproduce up to the
        // name/root-order fields provStateEqual
        // ignores (the largest candidate flips between
        // the entry and back edges as their sizes
        // alternate growing, so requiring the same
        // fold base would miss on nearly every pop,
        // measured). A changed candidate count falls
        // back to the full join.
        JoinCache& cache = onlyRegion
                               ? backJoinCaches[b]
                               : joinCaches[b];
        if (cache.valid &&
            cache.candidates.size() == candidateCount) {
            // Changed slots on the stack in the
            // common case (a predecessor grew by a
            // carrier slot or two): a heap vector
            // per join was allocation traffic
            // proportional to worklist pops.
            // Overflow spills to a vector with the
            // same contents and order.
            std::array<size_t, 16> stackChanged;
            std::vector<size_t> heapChanged;
            size_t changedCount = 0;
            const auto changedSlots = [&]() {
                return heapChanged.empty()
                           ? stackChanged.data()
                           : heapChanged.data();
            };
            for (size_t i = 0; i < candidateCount; ++i) {
                cache.candidates[i].diffSlots(
                    candidates[i],
                    [&](size_t slot,
                        const std::shared_ptr<
                            const ProvState>*) {
                        const size_t* slots =
                            changedSlots();
                        if (std::find(slots,
                                      slots +
                                          changedCount,
                                      slot) !=
                            slots + changedCount) {
                            return;
                        }
                        if (!heapChanged.empty()) {
                            heapChanged.push_back(slot);
                        } else if (changedCount <
                                   stackChanged.size()) {
                            stackChanged[changedCount] =
                                slot;
                        } else {
                            heapChanged.assign(
                                stackChanged.begin(),
                                stackChanged.end());
                            heapChanged.push_back(slot);
                        }
                        ++changedCount;
                    });
            }
            if (changedCount == 0) {
                return cache.joined;
            }
            ProvStateMap result = cache.joined;
            for (size_t changedIndex = 0;
                 changedIndex < changedCount;
                 ++changedIndex) {
                const size_t slot =
                    changedSlots()[changedIndex];
                std::shared_ptr<const ProvState> value;
                bool have = false;
                const auto foldCandidate =
                    [&](size_t i) {
                        const auto* entry =
                            candidates[i].find(slot);
                        if (!entry) {
                            return;
                        }
                        if (!have) {
                            value = *entry;
                            have = true;
                        } else if (value != *entry) {
                            value = unionSlot(value,
                                              **entry);
                        }
                    };
                foldCandidate(largestIdx);
                for (size_t i = 0; i < candidateCount;
                     ++i) {
                    if (i != largestIdx) {
                        foldCandidate(i);
                    }
                }
                result = have ? result.set(slot, value)
                              : result.erase(slot);
            }
            cache.candidates.assign(
                candidates, candidates + candidateCount);
            cache.joined = result;
            return result;
        }
        // Would unioning `other` into `largest` change
        // any slot? The subset test prunes at shared
        // subtrees, so the nested-scan header case
        // (entry edge a subset of the back edge) costs
        // the changed slots, not every present slot.
        bool changes = false;
        for (size_t i = 0; i < candidateCount; ++i) {
            const ProvStateMap& candidate = candidates[i];
            if (candidate.sharesRootWith(largest)) {
                continue;
            }
            changes = changes ||
                      !slotSubset(candidate, largest);
            if (changes) {
                break;
            }
        }
        ProvStateMap result = largest;
        if (changes) {
            for (size_t i = 0; i < candidateCount; ++i) {
                const ProvStateMap& candidate =
                    candidates[i];
                if (candidate.sharesRootWith(largest)) {
                    continue;
                }
                result = unionInto(result, candidate);
            }
        }
        cache.candidates.assign(
            candidates, candidates + candidateCount);
        cache.joined = result;
        cache.largestIdx = largestIdx;
        cache.valid = true;
        return result;
}

bool BorrowCheckState::provFlowEqual(const ProvStateMap& a, const ProvStateMap& b) {
        return a.equals(
            b,
            [](const std::shared_ptr<const ProvState>& left,
               const std::shared_ptr<const ProvState>&
                   right) {
                return left == right ||
                       provStateEqual(*left, *right);
            });
}

void BorrowCheckState::computeForwardFlow() {
    slotCount = provKeyIndex.size();
    slotWords = (slotCount + 63) / 64;
    slotGen.assign(count, SlotSet(slotWords, 0));
    slotKill.assign(count, SlotSet(slotWords, 0));
    // Temp slots any event in the function writes: a
    // define whose value temp is not one of them cannot
    // find a present temp state, so its snapshot is the
    // init/static/unknown form below, never a stale
    // temp value from a predecessor block.
    for (const auto& events : blockEvents) {
        for (const EventList& list : events) {
            for (const MirOperandEvent& event : list) {
                if ((event.kind == MirEventKind::Borrow ||
                     event.kind == MirEventKind::BorrowMut) &&
                    event.createsKey.empty() &&
                    !event.createsName.empty()) {
                    if (const auto slot = provSlot(
                            tempStateKey(event.createsName))) {
                        tempWrittenSlots.insert(*slot);
                    }
                }
                if (event.kind == MirEventKind::Define &&
                    event.key.empty() && !event.name.empty()) {
                    if (const auto slot = provSlot(
                            tempStateKey(event.name))) {
                        tempWrittenSlots.insert(*slot);
                    }
                }
            }
        }
    }
    for (size_t b = 0; b < count; ++b) {
        SlotSet& gen = slotGen[b];
        SlotSet& kill = slotKill[b];
        std::unordered_set<size_t> written;
        // Slots whose last write in this block holds a
        // snapshot that cannot be applySnapshot's
        // unresolved empty/anonymous form, with the
        // instruction index of that write: a define reads
        // its value temp from the pre-instruction state,
        // so only a temp resolved by an earlier
        // instruction proves the define's snapshot.
        std::unordered_map<size_t, size_t> resolvedWritten;
        const auto readSlot = [&](std::optional<size_t> slot) {
            if (slot.has_value() && !written.count(*slot)) {
                gen[*slot / 64] |= uint64_t{1} << (*slot % 64);
            }
        };
        const auto writeSlot = [&](std::optional<size_t> slot) {
            if (slot.has_value()) {
                kill[*slot / 64] |= uint64_t{1} << (*slot % 64);
                written.insert(*slot);
            }
        };
        const auto readKey = [&](const std::string& key) {
            if (!key.empty()) {
                readSlot(provSlot(key));
            }
        };
        const auto readTemp = [&](const std::string& name) {
            if (!name.empty()) {
                readSlot(provSlot(tempStateKey(name)));
            }
        };
        const auto slotResolvedBefore =
            [&](std::optional<size_t> slot, size_t instIndex) {
                if (!slot.has_value()) {
                    return false;
                }
                const auto found = resolvedWritten.find(*slot);
                return found != resolvedWritten.end() &&
                       found->second < instIndex;
            };
        // Whether a creation event's snapshot cannot be
        // the unresolved empty/anonymous form, mirroring
        // resolveSource: an environment/place/static root
        // is never unresolved; an owner place adds its own
        // named root beside any source roots; a source
        // slot resolved earlier in the block contributes
        // its named roots (or a resolved rootless state);
        // an absent named source roots at itself, which
        // the resolved-written source case already covers
        // only when present, so a plain source with no
        // tracked provenance keeps the creationResolved
        // reading above. Anything else may hold the
        // unknown form and stays a target read.
        const auto creationSnapshotResolved =
            [&](const MirOperandEvent& event, size_t instIndex) {
                if (event.envOwned || event.rootPlace ||
                    isStaticLiteral(event.valueText) ||
                    event.key == staticRootKey) {
                    return true;
                }
                if (event.ownerPlace && !event.key.empty() &&
                    event.key.rfind("$name:", 0) != 0) {
                    return true;
                }
                if ((event.key.empty() ||
                     event.key.rfind("$name:", 0) == 0) &&
                    event.valueText != event.createsName &&
                    slotResolvedBefore(
                        provSlot(tempStateKey(event.valueText)),
                        instIndex)) {
                    return true;
                }
                if (!event.key.empty() &&
                    event.key.rfind("$name:", 0) != 0 &&
                    slotResolvedBefore(provSlot(event.key),
                                       instIndex)) {
                    return true;
                }
                return false;
            };
        for (size_t instIndex = 0;
             instIndex < blockEvents[b].size(); ++instIndex) {
            const EventList& events = blockEvents[b][instIndex];
            for (size_t ei = 0; ei < events.size(); ++ei) {
                const MirOperandEvent& event = events[ei];
                if ((event.kind == MirEventKind::Borrow ||
                     event.kind == MirEventKind::BorrowMut) &&
                    (!event.createsKey.empty() ||
                     !event.createsName.empty())) {
                    readKey(event.key);
                    readTemp(event.valueText);
                    const std::optional<size_t> target =
                        event.createsKey.empty()
                            ? provSlot(tempStateKey(
                                  event.createsName))
                            : provSlot(event.createsKey);
                    const bool unionInto =
                        event.provenanceOnly &&
                        !event.scopedCarrier &&
                        !event.createsKey.empty();
                    const bool snapshotResolved =
                        creationSnapshotResolved(event, instIndex);
                    if (unionInto ||
                        (!snapshotResolved &&
                         (!creationResolved(event) ||
                          event.createsName.empty()))) {
                        readSlot(target);
                    }
                    writeSlot(target);
                    if (target.has_value()) {
                        if (snapshotResolved && !unionInto) {
                            resolvedWritten[*target] = instIndex;
                        } else {
                            resolvedWritten.erase(*target);
                        }
                    }
                    continue;
                }
                if (event.kind != MirEventKind::Define) {
                    if (!event.provenanceOnly) {
                        readKey(event.key);
                    }
                    continue;
                }
                readTemp(event.valueText);
                const MirOperandEvent* init =
                    ei > 0 ? &events.front() : nullptr;
                bool initIsBorrow = false;
                if (init) {
                    readKey(init->key);
                    readTemp(init->valueText);
                    initIsBorrow =
                        !init->key.empty() &&
                        (init->placeKind == MirPlaceKind::Ref ||
                         init->placeKind ==
                             MirPlaceKind::RefMut ||
                         init->placeKind ==
                             MirPlaceKind::Carrier ||
                         event.fnCarrier);
                    const bool fnTransfer =
                        initIsBorrow && event.fnCarrier &&
                        init->kind == MirEventKind::Move &&
                        init->key != event.key;
                    if (fnTransfer) {
                        const auto borrowers =
                            envRootBorrowers.find(init->key);
                        if (borrowers !=
                            envRootBorrowers.end()) {
                            for (const std::string&
                                     borrowerKey :
                                 borrowers->second) {
                                if (borrowerKey != event.key) {
                                    readKey(borrowerKey);
                                    writeSlot(
                                        provSlot(borrowerKey));
                                }
                            }
                        }
                    }
                }
                if (event.redefine && !event.provenanceOnly) {
                    // The conflict scan reads the place's
                    // roots before a redefining store.
                    readKey(event.key);
                }
                const std::optional<size_t> target =
                    event.key.empty()
                        ? provSlot(tempStateKey(event.name))
                        : provSlot(event.key);
                const bool selfCopy =
                    init && !event.key.empty() &&
                    init->key == event.key;
                // The define's snapshot is the value temp's
                // state when that temp is present, else the
                // init creation's snapshot, else a static or
                // unknown value; a plain literal define of a
                // non-borrow binding erases the slot instead.
                // Each resolved form replaces the target's
                // previous roots, so none of them reads it.
                const bool tempResolved =
                    event.valueText != event.name &&
                    slotResolvedBefore(
                        provSlot(tempStateKey(event.valueText)),
                        instIndex);
                const bool borrowTyped =
                    event.placeKind == MirPlaceKind::Ref ||
                    event.placeKind == MirPlaceKind::RefMut ||
                    event.placeKind == MirPlaceKind::Carrier;
                const bool plainLiteral =
                    !event.valueText.empty() &&
                    (std::isdigit(static_cast<unsigned char>(
                         event.valueText.front())) ||
                     event.valueText == "true" ||
                     event.valueText == "false");
                const bool plainErase =
                    !event.key.empty() && !borrowTyped &&
                    !borrowBindingKeys.count(event.key) &&
                    !event.fnCarrier && plainLiteral;
                // Strict form for marking the target
                // resolved-written: only a snapshot proven
                // non-unknown above may prove a later
                // define in the block, never the looser
                // creationResolved reading alone.
                const bool defineSnapshotResolved =
                    event.initialized &&
                    (isStaticLiteral(event.valueText) ||
                     tempResolved ||
                     (initIsBorrow && init &&
                      (tempResolved ||
                       !tempWrittenSlots.count(
                           provSlot(tempStateKey(
                                        event.valueText))
                               .value_or(
                                   std::numeric_limits<
                                       size_t>::max()))) &&
                      creationSnapshotResolved(*init,
                                               instIndex)));
                const bool defineResolved =
                    event.initialized &&
                    (defineSnapshotResolved || plainErase ||
                     (init &&
                      (init->kind == MirEventKind::Borrow ||
                       init->kind ==
                           MirEventKind::BorrowMut) &&
                      creationResolved(*init)));
                if (selfCopy ||
                    (event.initialized &&
                     (!defineResolved ||
                      event.name.empty()))) {
                    readSlot(target);
                }
                writeSlot(target);
                if (target.has_value() && !selfCopy) {
                    if (defineSnapshotResolved) {
                        resolvedWritten[*target] = instIndex;
                    } else {
                        resolvedWritten.erase(*target);
                    }
                }
            }
        }
    }
    slotLiveIn.assign(count, SlotSet(slotWords, 0));
    slotLiveOut.assign(count, SlotSet(slotWords, 0));
    {
        RpoWorklist slotWorklist(rpoPosition,
                                 cfg.reversePostOrder,
                                 /*maxFirst=*/true);
        const auto slotEnqueue = [&](size_t block) {
            if (block < count && cfg.reachable[block]) {
                slotWorklist.enqueue(block);
            }
        };
        for (const size_t block : cfg.reversePostOrder) {
            slotEnqueue(block);
        }
        SlotSet out(slotWords, 0);
        SlotSet in(slotWords, 0);
        while (!slotWorklist.empty()) {
            const size_t b = slotWorklist.pop();
            std::fill(out.begin(), out.end(), 0);
            for (const size_t edgeIndex : cfg.successors[b]) {
                const MirEdge& edge = cfg.edges[edgeIndex];
                if (!edge.to.has_value() ||
                    !cfg.reachable[*edge.to]) {
                    continue;
                }
                const SlotSet& successorIn =
                    slotLiveIn[*edge.to];
                for (size_t w = 0; w < slotWords; ++w) {
                    out[w] |= successorIn[w];
                }
            }
            for (size_t w = 0; w < slotWords; ++w) {
                in[w] = slotGen[b][w] |
                        (out[w] & ~slotKill[b][w]);
            }
            if (out != slotLiveOut[b] || in != slotLiveIn[b]) {
                slotLiveOut[b] = out;
                slotLiveIn[b] = in;
                for (const size_t edgeIndex :
                     cfg.predecessors[b]) {
                    slotEnqueue(cfg.edges[edgeIndex].from);
                }
            }
        }
    }
    // Live-slot count per block, for the prune strategy
    // below: iterating the slots that are not live and
    // erasing the present ones costs O(slot words +
    // dead candidates), scanning the state for dead
    // slots costs O(present slots); a header state at
    // carrier-per-level nesting holds O(depth) present
    // slots of which few are dead on the back edge, so
    // the dead-candidate walk is the cheaper side there,
    // and the present scan wins when most slots are
    // dead (a plain nested scan's small state).
    slotLiveCount.assign(count, 0);
    for (size_t b = 0; b < count; ++b) {
        size_t total = 0;
        for (const uint64_t word : slotLiveIn[b]) {
            total += static_cast<size_t>(
                __builtin_popcountll(word));
        }
        slotLiveCount[b] = total;
    }
    // Exact slot-content equality, name and root
    // identity included: provStateEqual ignores those,
    // but a delta reused across entry states must
    // produce the same names and root order a fresh
    // transfer would, not only the same may-set.
    // A revisit whose entry state is the identical map
    // object as last time (a predecessor grew only in
    // slots the join already covered) reuses the cached
    // exit state instead of re-walking every event. A
    // revisit whose relevant slots hold exactly the
    // same contents as the cached entry -- the common
    // carrier-per-level case, where the growth is in
    // inner carriers' slots this block never reads --
    // applies the cached delta to the new entry state:
    // by induction over the block's instructions, each
    // read sees the same contents it saw in the cached
    // transfer (an entry slot by the relevance test, a
    // slot written earlier in the block by the previous
    // step), so every written slot gets the same value
    // and untouched slots pass through from the new
    // entry. Re-resolving every event's snapshot
    // (strings and root vectors) per worklist pop was
    // the remaining per-pop allocation traffic.
    transferCaches.assign(count, TransferCache{});

    entryBlock = cfg.reversePostOrder.empty()
        ? 0
        : cfg.reversePostOrder.front();
    edgeProv.assign(cfg.edges.size(), ProvStateMap{});
    edgeProvSet.assign(cfg.edges.size(), 0);
    // Per-edge prune cache: the last unpruned state sent
    // over the edge and its pruned form. An edge state
    // grows one carrier slot at a time as the nest's
    // live set propagates out (tens of thousands of
    // worklist pops at depth 200), and pruning each
    // successive state from scratch walked every present
    // slot per pop. The delta between successive states
    // is a handful of slots (diffSlots prunes at shared
    // subtrees), so the pruned form is the previous one
    // with the live part of the delta applied: exactly
    // the slot set a fresh prune of the new state keeps,
    // in the same canonical trie shape set/erase build.
    pruneCaches.assign(cfg.edges.size(), PruneCache{});
    blockProvIn.assign(count, emptyFlow);
    // Worklist form of the same fixpoint equations (see
    // the liveness worklist above), in reverse-postorder
    // order for this forward analysis: a block is
    // revisited only when a predecessor edge state
    // actually changed, instead of re-transferring every
    // block per round.
    RpoWorklist provWorklist(rpoPosition,
                             cfg.reversePostOrder,
                             /*maxFirst=*/false);
    const auto provEnqueue = [&](size_t block) {
        if (block < count && cfg.reachable[block]) {
            provWorklist.enqueue(block);
        }
    };
    for (const size_t block : cfg.reversePostOrder) {
        provEnqueue(block);
    }
    // Join predecessor edge states, starting from the
    // predecessor with the most present slots so the most
    // slot values keep their shared identity (pointer
    // equality in the fixpoint compares) instead of being
    // re-merged into fresh copies. When every other
    // predecessor's slots are already covered by the
    // largest (the nested-scan header case: the entry edge
    // is a subset of the back edge), the largest state
    // object is reused as-is. `onlyRegion` restricts to
    // must-enter back edges; `seedInitial` unions the
    // entry parameter state.
    // Per-block join cache for the delta path below:
    // the candidate states of the last join and its
    // result. Separate caches for the ordinary join and
    // the must-enter back-edge join of the same block.
    joinCaches.assign(count, JoinCache{});
    backJoinCaches.assign(count, JoinCache{});
    // State equality over present slots, pruning at
    // shared subtrees: equal slot sets with equal values
    // is map equality without scanning every key slot.
    while (!provWorklist.empty()) {
        const size_t b = provWorklist.pop();
        {
            ProvStateMap in =
                joinPredecessors(b, nullptr, b == entryBlock);
            blockProvIn[b] = in;
            const BlockTransfer transfer = transferBlock(b, in);
            // Must-enter scan: the exit edge is only taken
            // after an iteration ran, so its state comes from
            // the back edges alone, not the first arrival --
            // the forward mirror of the liveness split above.
            // A carrier rebound to `None` in the body is then
            // payload-less after the scan, while a maybe-empty
            // scan keeps the pre-scan state on its exit edge.
            std::optional<ProvStateMap> mustEnterExit;
            const auto& scanIt = mustEnterScans[b];
            if (scanIt.has_value()) {
                ProvStateMap backIn = joinPredecessors(
                    b, &*scanIt, false);
                mustEnterExit = transferBlock(b, backIn).out;
            }
            for (const size_t edgeIndex : cfg.successors[b]) {
                const MirEdge& edge = cfg.edges[edgeIndex];
                ProvStateMap next;
                if (edge.kind == MirEdgeKind::TryFail &&
                    edge.instIndex < transfer.afterInst.size()) {
                    // Mid-block edge: state right after the try.
                    next = transfer.afterInst[edge.instIndex];
                } else if (edge.kind == MirEdgeKind::ScanExit &&
                           mustEnterExit.has_value()) {
                    next = *mustEnterExit;
                } else {
                    next = transfer.out;
                }
                // Prune slots the successor cannot read
                // before rewriting (slot liveness above):
                // they would otherwise ride back edges
                // into outer headers and grow every header
                // state by one slot per nesting level.
                if (edge.to.has_value() &&
                    cfg.reachable[*edge.to] &&
                    !(edgeProvSet[edgeIndex] &&
                      next.sharesRootWith(
                          edgeProv[edgeIndex]))) {
                    PruneCache& cache =
                        pruneCaches[edgeIndex];
                    if (cache.valid &&
                        cache.unpruned.sharesRootWith(next)) {
                        next = cache.pruned;
                    } else if (cache.valid) {
                        const SlotSet& live =
                            slotLiveIn[*edge.to];
                        ProvStateMap result = cache.pruned;
                        cache.unpruned.diffSlots(
                            next,
                            [&](size_t slot,
                                const std::shared_ptr<
                                    const ProvState>* value) {
                                if (value &&
                                    ((live[slot / 64] >>
                                      (slot % 64)) &
                                     uint64_t{1}) != 0) {
                                    result =
                                        result.set(slot, *value);
                                } else {
                                    result = result.erase(slot);
                                }
                            });
                        cache.unpruned = next;
                        cache.pruned = result;
                        next = result;
                    } else {
                        ProvStateMap pruned =
                            pruneToLiveIn(next, *edge.to);
                        cache.unpruned = next;
                        cache.pruned = pruned;
                        cache.valid = true;
                        next = pruned;
                    }
                }
                if (!edgeProvSet[edgeIndex] ||
                    !provFlowEqual(edgeProv[edgeIndex], next)) {
                    edgeProv[edgeIndex] = next;
                    edgeProvSet[edgeIndex] = 1;
                    if (edge.to.has_value()) {
                        provEnqueue(*edge.to);
                    }
                }
            }
        }
    }
    // State before each instruction, from the fixpoint block
    // inputs, for the conflict scan.
    instProv.assign(count, {});
    for (const size_t b : cfg.reversePostOrder) {
        ProvStateMap state = blockProvIn[b];
        for (const EventList& events : blockEvents[b]) {
            instProv[b].push_back(state);
            state = transferInst(events, state);
        }
    }
}

} // namespace borrow_check_detail

} // namespace claw::frontend::mir_analysis
