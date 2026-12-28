// Backward may-liveness of borrow bindings (see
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

std::optional<size_t> BorrowCheckState::provSlot(const std::string& key) {
    const auto found = provKeyIndex.find(key);
    if (found == provKeyIndex.end()) {
        return std::nullopt;
    }
    return found->second;
}

std::shared_ptr<const ProvState> BorrowCheckState::provAt(const ProvStateMap& map, const std::string& key) {
    const auto slot = provSlot(key);
    if (!slot.has_value()) {
        return nullptr;
    }
    const auto* value = map.find(*slot);
    return value ? *value : nullptr;
}

std::vector<Root> BorrowCheckState::rootsOf(const MirOperandEvent& event, const ProvStateMap& state) {
    std::vector<Root> roots;
    if (event.key.empty() && isTempSlot(event.name)) {
        roots.push_back(Root{anonRootKey(event.name), event.name,
                             event.path});
        return roots;
    }
    const auto flow = provAt(state, event.key);
    if (flow && flow->present) {
        for (const Root& root : flow->roots) {
            roots.push_back(Root{root.key, root.name,
                                 joinPath(root.path, event.path),
                                 root.placeRoot});
        }
        return roots;
    }
    const auto found = provenance.find(event.key);
    if (found == provenance.end()) {
        roots.push_back(Root{event.key, event.name, event.path});
        return roots;
    }
    for (const Root& root : found->second.roots) {
        roots.push_back(
            Root{root.key, root.name, joinPath(root.path, event.path),
                 root.placeRoot});
    }
    return roots;
}

void BorrowCheckState::liveBit(LiveSet& set, size_t index) {
    set[index / 64] |= uint64_t{1} << (index % 64);
}

bool BorrowCheckState::liveTest(const LiveSet& set, size_t index) {
    return (set[index / 64] >> (index % 64)) & uint64_t{1};
}

bool BorrowCheckState::isAncestor(size_t maybeAncestor, const std::string& key) {
    const auto found = borrowIndex.find(key);
    return found != borrowIndex.end() &&
        liveTest(ancestorSets[found->second], maybeAncestor);
}

void BorrowCheckState::applyBackward(LiveSet& live, const EventList& events) {
    for (size_t ei = events.size(); ei-- > 0;) {
        const MirOperandEvent& event = events[ei];
        // A borrow creation defines its carrier: liveness of
        // the created binding does not flow before it. This
        // is the kill that keeps a scan item (redefined at
        // the scan header every iteration) from looking live
        // across an owner mutation after the scan, on the
        // loop path back into the next scan.
        const auto created = borrowIndex.find(event.createsKey);
        if (!event.createsKey.empty() &&
            created != borrowIndex.end()) {
            live[created->second / 64] &=
                ~(uint64_t{1} << (created->second % 64));
        }
        if (event.provenanceOnly || event.key.empty()) {
            continue;
        }
        const auto index = borrowIndex.find(event.key);
        if (index == borrowIndex.end()) {
            continue;
        }
        // Dropping a carrier (Span/closure view) ends its
        // borrow; it is not a use that keeps it live across
        // an owner mutation before the scheduled drop.
        if (event.kind == MirEventKind::Define ||
            event.kind == MirEventKind::Drop) {
            live[index->second / 64] &=
                ~(uint64_t{1} << (index->second % 64));
        } else {
            liveBit(live, index->second);
        }
    }
}

void BorrowCheckState::computeLiveness() {
    // Fixed key universe for the flow state slots: every
    // binding/temp key an event can read or define.
    const auto provKey = [&](const std::string& key) {
        if (!key.empty() && !provKeyIndex.count(key)) {
            provKeyIndex[key] = provKeyIndex.size();
        }
    };
    for (const std::string& key : borrowBindingKeys) {
        provKey(key);
    }
    for (const auto& events : blockEvents) {
        for (const EventList& list : events) {
            for (const MirOperandEvent& event : list) {
                provKey(event.key);
                provKey(event.createsKey);
                provKey(tempStateKey(event.name));
                provKey(tempStateKey(event.createsName));
                provKey(tempStateKey(event.valueText));
            }
        }
    }

    // Roots an event acts on: the borrow's roots at this
    // program point (flow state, when the dataflow below has
    // one for the key) joined with the event's own field
    // segment, the flow-insensitive provenance as fallback, or
    // the event place itself.
    // Borrow bindings get fixed bit indices: liveness and
    // ancestor sets are bitsets over this universe. The
    // string-set form copied and hashed a set of binding
    // keys per block per worklist revisit, and nested
    // must-enter scans revisit blocks per nesting level
    // with live sets growing per level -- cubic in depth
    // (depth 200 took ~1 s of CPU in this gate alone in a
    // Release build, ~5 s Debug). Bitset transfer is a few
    // word operations per block, and the worklists below
    // run in dataflow order (reverse postorder descending
    // for this backward analysis, ascending for the forward
    // provenance pass) instead of stack order, which
    // propagated one nesting level per round.
    borrowKeys.reserve(provenance.size());
    for (const auto& [key, prov] : provenance) {
        (void)prov;
        borrowKeys.push_back(key);
    }
    std::sort(borrowKeys.begin(), borrowKeys.end());
    for (size_t i = 0; i < borrowKeys.size(); ++i) {
        borrowIndex[borrowKeys[i]] = i;
    }
    liveWords = (borrowKeys.size() + 63) / 64;
    // Transitive parent (reborrow ancestor) bitsets, once:
    // the conflict scan asks this per event per live
    // borrow, and a fresh DFS with a hash set per question
    // was the other cubic term when many carriers stay
    // live across nested scans.
    ancestorSets.assign(borrowKeys.size(), LiveSet(liveWords, 0));
    for (size_t i = 0; i < borrowKeys.size(); ++i) {
        std::vector<size_t> stack;
        const auto seed = provenance.find(borrowKeys[i]);
        if (seed != provenance.end()) {
            for (const ParentLink& parent : seed->second.parents) {
                const auto found = borrowIndex.find(parent.key);
                if (found != borrowIndex.end()) {
                    stack.push_back(found->second);
                }
            }
        }
        while (!stack.empty()) {
            const size_t current = stack.back();
            stack.pop_back();
            if (liveTest(ancestorSets[i], current)) {
                continue;
            }
            liveBit(ancestorSets[i], current);
            const auto found = provenance.find(borrowKeys[current]);
            if (found == provenance.end()) {
                continue;
            }
            for (const ParentLink& parent : found->second.parents) {
                const auto parentIndex = borrowIndex.find(parent.key);
                if (parentIndex != borrowIndex.end()) {
                    stack.push_back(parentIndex->second);
                }
            }
        }
    }

    // --- Backward may-liveness of borrow bindings ------------------
    // A Define kills the binding's liveness, including a plain
    // store that rebinds a carrier (`r = ref x`): uses after the
    // store read the new borrow, so the old one is dead across an
    // owner mutation before the store. Writing through a borrow
    // is a Mutate event, not a Define, so `cell = 5` keeps the
    // carrier live. Events run in reverse within an instruction
    // so a right-hand-side use (`r = r`) stays live before the
    // store that kills it.
    count = fn.blocks.size();
    // Per-block gen/kill summaries of applyBackward, so a
    // block transfer is gen | (out & ~kill) word operations
    // instead of re-walking every event with hash lookups
    // on every revisit. Gen holds uses no earlier (in
    // reverse order) kill in the block satisfies; a kill
    // also clears gen, exactly as applyBackward erases.
    blockGen.assign(count, LiveSet(liveWords, 0));
    blockKill.assign(count, LiveSet(liveWords, 0));
    for (size_t b = 0; b < count; ++b) {
        LiveSet& gen = blockGen[b];
        LiveSet& kill = blockKill[b];
        for (size_t ii = blockEvents[b].size(); ii-- > 0;) {
            const EventList& events = blockEvents[b][ii];
            for (size_t ei = events.size(); ei-- > 0;) {
                const MirOperandEvent& event = events[ei];
                const auto created =
                    borrowIndex.find(event.createsKey);
                if (!event.createsKey.empty() &&
                    created != borrowIndex.end()) {
                    liveBit(kill, created->second);
                    gen[created->second / 64] &=
                        ~(uint64_t{1} << (created->second % 64));
                }
                if (event.provenanceOnly || event.key.empty()) {
                    continue;
                }
                const auto index = borrowIndex.find(event.key);
                if (index == borrowIndex.end()) {
                    continue;
                }
                if (event.kind == MirEventKind::Define ||
                    event.kind == MirEventKind::Drop) {
                    liveBit(kill, index->second);
                    gen[index->second / 64] &=
                        ~(uint64_t{1} << (index->second % 64));
                } else {
                    liveBit(gen, index->second);
                }
            }
        }
    }
    // Must-enter scan headers (Array[T, N] with N > 0, or a
    // non-empty range/vec/string literal): the exit
    // edge is never taken on the first arrival, only after an
    // iteration has run. Liveness into the header therefore
    // splits by arrival: an entry predecessor sees only what
    // the body itself needs (liveInFirstArrival), while a
    // back edge from inside the body (iteration end or skip)
    // sees the ordinary header liveness, exit use included.
    // A carrier rebound on every body path -- both branches,
    // every pick branch, an inner loop/scan, a stop/skip/
    // return after the rebind -- is then dead at an owner
    // mutation before the scan, while a skip/stop path that
    // reaches the exit read without rebinding keeps it live
    // through the body's own liveness. The body region is
    // every block reachable from the body without crossing
    // this header or exit; edges from the region into the
    // header are exactly the back edges.
    for (size_t b = 0; b < count; ++b) {
        blockByLabel.emplace(fn.blocks[b].label, b);
    }
    // Indexed by header block: the worklists below ask
    // per pop and per successor edge, and a hash lookup
    // per pop is traffic proportional to pops.
    mustEnterScans.assign(count, std::nullopt);
    for (size_t b = 0; b < count; ++b) {
        for (const MirInst& inst : fn.blocks[b].insts) {
            const auto* scan = std::get_if<MirScanInst>(&inst);
            if (!scan || !scanMustEnter(*scan)) {
                continue;
            }
            const auto bodyIt = blockByLabel.find(scan->bodyLabel);
            const auto exitIt = blockByLabel.find(scan->exitLabel);
            if (bodyIt == blockByLabel.end() ||
                exitIt == blockByLabel.end() ||
                bodyIt->second == b ||
                bodyIt->second == exitIt->second) {
                continue;
            }
            MustEnterScan entry;
            entry.body = bodyIt->second;
            entry.exit = exitIt->second;
            entry.region.assign(count, 0);
            std::vector<size_t> stack{entry.body};
            while (!stack.empty()) {
                const size_t current = stack.back();
                stack.pop_back();
                if (current == b || current == entry.exit ||
                    !cfg.reachable[current] ||
                    entry.region[current]) {
                    continue;
                }
                entry.region[current] = 1;
                for (const size_t edgeIndex : cfg.successors[current]) {
                    const MirEdge& edge = cfg.edges[edgeIndex];
                    if (edge.to.has_value()) {
                        stack.push_back(*edge.to);
                    }
                }
            }
            mustEnterScans[b] = std::move(entry);
        }
    }
    liveIn.assign(count, LiveSet(liveWords, 0));
    liveOut.assign(count, LiveSet(liveWords, 0));
    liveInFirstArrival.assign(count, LiveSet(liveWords, 0));
    // Worklist chaotic iteration of the same equations,
    // in reverse-postorder-descending order (successors
    // before predecessors for this backward analysis): a
    // block is revisited only when a successor's liveIn
    // (or a scan body's, for first-arrival) actually grew.
    rpoPosition.assign(count, count);
    for (size_t i = 0; i < cfg.reversePostOrder.size(); ++i) {
        rpoPosition[cfg.reversePostOrder[i]] = i;
    }
    firstArrivalDependents.assign(count, {});
    for (size_t header = 0; header < count; ++header) {
        if (mustEnterScans[header].has_value()) {
            firstArrivalDependents
                [mustEnterScans[header]->body]
                    .push_back(header);
        }
    }
    RpoWorklist worklist(rpoPosition, cfg.reversePostOrder,
                         /*maxFirst=*/true);
    const auto enqueue = [&](size_t block) {
        if (block < count && cfg.reachable[block]) {
            worklist.enqueue(block);
        }
    };
    for (const size_t block : cfg.reversePostOrder) {
        enqueue(block);
    }
    // Scratch live sets reused across pops: allocating
    // three bitset vectors per pop was allocation traffic
    // proportional to pops, and pops grow with nesting
    // depth (a live set grows one carrier at a time as
    // it propagates out of a carrier-per-level nest).
    LiveSet out(liveWords, 0);
    LiveSet live(liveWords, 0);
    LiveSet firstLive(liveWords, 0);
    while (!worklist.empty()) {
        const size_t b = worklist.pop();
        std::fill(out.begin(), out.end(), 0);
        for (const size_t edgeIndex : cfg.successors[b]) {
            const MirEdge& edge = cfg.edges[edgeIndex];
            if (!edge.to.has_value() || !cfg.reachable[*edge.to]) {
                continue;
            }
            const auto& header = mustEnterScans[*edge.to];
            const LiveSet& successorLive =
                header.has_value() && !header->region[b]
                    ? liveInFirstArrival[*edge.to]
                    : liveIn[*edge.to];
            for (size_t w = 0; w < liveWords; ++w) {
                out[w] |= successorLive[w];
            }
        }
        for (size_t w = 0; w < liveWords; ++w) {
            live[w] = blockGen[b][w] |
                      (out[w] & ~blockKill[b][w]);
        }
        std::fill(firstLive.begin(), firstLive.end(), 0);
        const auto& mustEnter = mustEnterScans[b];
        if (mustEnter.has_value()) {
            // First arrival: only the body edge can be
            // taken, so exit liveness does not flow here.
            const LiveSet& bodyLive =
                liveIn[mustEnter->body];
            for (size_t w = 0; w < liveWords; ++w) {
                firstLive[w] = blockGen[b][w] |
                               (bodyLive[w] &
                                ~blockKill[b][w]);
            }
        }
        if (out != liveOut[b] || live != liveIn[b] ||
            firstLive != liveInFirstArrival[b]) {
            liveOut[b] = out;
            liveIn[b] = live;
            liveInFirstArrival[b] = firstLive;
            for (const size_t edgeIndex : cfg.predecessors[b]) {
                enqueue(cfg.edges[edgeIndex].from);
            }
            for (const size_t header :
                 firstArrivalDependents[b]) {
                enqueue(header);
            }
        }
    }
}

} // namespace borrow_check_detail

} // namespace claw::frontend::mir_analysis
