#include "claw_ownership/ownership_internal.h"

#include <algorithm>
#include <limits>

// Structured may-live proof for last-use borrow release: see
// ownership_liveness.cpp for the walker that records the
// event stream and the release guards around this proof.

namespace claw::frontend {

namespace {

// Structured may-live proof over one carrier's event stream.
// `live` means some path reaching the current point still
// holds the old borrow without passing a kill; `stopLive` /
// `skipLive` are paths that left through stop/skip with the
// old borrow live and have not yet crossed the repeat they
// target. A segment transform only depends on the incoming
// `live` bit, and a dead fallthrough ends the segment: every
// later item is either unreachable or reads the new borrow.
struct BorrowFlowProof {
    // Entries borrow the walker's event/exit records:
    // copying each entry's context chain (one pointer per
    // nesting level) into every proof query was itself
    // quadratic in depth per carrier.
    struct Entry {
        size_t sequence = 0;
        CarrierEventKind kind = CarrierEventKind::Use;
        bool isExit = false;
        CarrierExitKind exitKind = CarrierExitKind::Return;
        const std::string* bindingKey = nullptr;
        const std::vector<const void*>* context = nullptr;
    };
    using Segment = FlowSegmentCacheEntry;

    std::vector<Entry> entries;
    const std::unordered_map<const void*, CarrierContextInfo>& contexts;
    const std::unordered_map<const void*, CarrierAltGroup>& altGroups;
    std::string bindingKey;
    std::unordered_map<FlowSegmentKey, FlowSegmentCacheEntry,
                       FlowSegmentKeyHash>& segmentCache;
    std::unordered_map<FlowCrossingKey, bool,
                       FlowCrossingKeyHash>& crossingCache;
    // Scratch context-prefix stack for segment(): the
    // first prefixLen entries name the segment's context
    // chain. Child segments overwrite the slot at their
    // depth instead of copying the whole prefix vector
    // per child (quadratic in nesting depth per carrier).
    std::vector<const void*> prefix;

    BorrowFlowProof(const std::vector<CarrierLivenessEvent>& events,
                    const std::vector<CarrierExitEvent>& exits,
                    const std::unordered_map<const void*, CarrierContextInfo>& contextMap,
                    const std::unordered_map<const void*, CarrierAltGroup>& groupMap,
                    std::string key,
                    std::unordered_map<
                        std::string,
                        std::unordered_map<FlowSegmentKey,
                                           FlowSegmentCacheEntry,
                                           FlowSegmentKeyHash>>& cache,
                    std::unordered_map<
                        std::string,
                        std::unordered_map<FlowCrossingKey, bool,
                                           FlowCrossingKeyHash>>&
                        crossings)
        : contexts(contextMap), altGroups(groupMap),
          bindingKey(key), segmentCache(cache[bindingKey]),
          crossingCache(crossings[bindingKey]) {
        // Events and exits are each recorded in walker
        // sequence order, and sequences are unique across
        // both, so merging the two sorted streams gives
        // the entry order without a sort per query.
        entries.reserve(events.size() + exits.size());
        size_t ei = 0;
        size_t xi = 0;
        while (ei < events.size() || xi < exits.size()) {
            if (xi == exits.size() ||
                (ei < events.size() &&
                 events[ei].sequence < exits[xi].sequence)) {
                const auto& event = events[ei++];
                entries.push_back(Entry{event.sequence, event.kind,
                                        false,
                                        CarrierExitKind::Return,
                                        &event.bindingKey,
                                        &event.context});
            } else {
                const auto& exit = exits[xi++];
                entries.push_back(Entry{exit.sequence,
                                        CarrierEventKind::Use, true,
                                        exit.kind, nullptr,
                                        &exit.context});
            }
        }
    }

    // First entry at or after a sequence position. The
    // proof's answers depend on positions only through
    // which entries they select, so memo keys bucket
    // positions by this index.
    size_t entryIndexAt(size_t sequence) const {
        const auto first = std::lower_bound(
            entries.begin(), entries.end(), sequence,
            [](const Entry& entry, size_t value) {
                return entry.sequence < value;
            });
        return static_cast<size_t>(first - entries.begin());
    }

    const CarrierContextInfo* contextInfo(const void* id) const {
        const auto it = contexts.find(id);
        return it == contexts.end() ? nullptr : &it->second;
    }

    // Memoized segment transform: it depends only on the
    // carrier binding, the entries the sequence range
    // selects, and the innermost context of the prefix
    // (the prefix chain is the unique structured path
    // containing the range), so each nesting level's body
    // segment is evaluated once per carrier across all
    // proof queries, however many statements inside it
    // ask. The caller keeps prefix[0..prefixLen) naming
    // the segment's context chain.
    Segment segment(size_t prefixLen, size_t lo, size_t hi) {
        const FlowSegmentKey key{
            entryIndexAt(lo), entryIndexAt(hi), prefixLen,
            prefixLen == 0 ? nullptr : prefix[prefixLen - 1]};
        if (const auto found = segmentCache.find(key);
            found != segmentCache.end()) {
            return found->second;
        }
        Segment result = segmentImpl(prefixLen, lo, hi);
        segmentCache.emplace(key, result);
        return result;
    }

    // Evaluate a child segment whose context is `child`
    // at depth prefixLen of the current prefix.
    Segment childSegment(size_t prefixLen, const void* child,
                         size_t lo, size_t hi) {
        if (prefix.size() <= prefixLen) {
            prefix.resize(prefixLen + 1);
        }
        prefix[prefixLen] = child;
        return segment(prefixLen + 1, lo, hi);
    }

    // Evaluate the entries in [lo, hi) that sit directly in
    // the prefix (the first `prefixLen` contexts of
    // `prefixFull`) or in a structured child of it, with
    // the old borrow live on entry. The sequence range is
    // one contiguous textual region inside the prefix, so
    // every entry in it belongs to the segment.
    Segment segmentImpl(size_t prefixLen, size_t lo, size_t hi) {
        Segment result;
        result.outgoingLive = true;
        const auto first = std::lower_bound(
            entries.begin(), entries.end(), lo,
            [](const Entry& entry, size_t value) {
                return entry.sequence < value;
            });
        size_t index = static_cast<size_t>(first - entries.begin());
        while (index < entries.size() && entries[index].sequence < hi) {
            const Entry& entry = entries[index];
            if (entry.context->size() == prefixLen) {
                // A leaf use/kill/exit with the borrow live.
                if (entry.isExit) {
                    if (entry.exitKind == CarrierExitKind::Stop) {
                        result.stopLive = true;
                    } else if (entry.exitKind == CarrierExitKind::Skip) {
                        result.skipLive = true;
                    }
                    result.outgoingLive = false;
                    return result;
                }
                if (entry.kind == CarrierEventKind::Use) {
                    result.mayUse = true;
                    return result;
                }
                if (entry.bindingKey && *entry.bindingKey == bindingKey) {
                    result.outgoingLive = false;
                    return result;
                }
                // A shadowed same-name kill: the outer carrier
                // is still live, keep evaluating.
                ++index;
                continue;
            }
            if (entry.context->size() < prefixLen) {
                // Outside the segment's context: the walker
                // never produces this inside a contiguous
                // region, so fail closed.
                result.mayUse = true;
                return result;
            }
            const void* child = (*entry.context)[prefixLen];
            const CarrierContextInfo* info = contextInfo(child);
            if (!info) {
                result.mayUse = true;
                return result;
            }
            size_t itemEnd = info->endSequence;
            Segment item;
            bool itemLive = true;
            switch (info->kind) {
            case CarrierContextKind::AltBranch: {
                const auto groupIt = altGroups.find(info->group);
                if (groupIt == altGroups.end()) {
                    result.mayUse = true;
                    return result;
                }
                const CarrierAltGroup& group = groupIt->second;
                itemEnd = group.endSequence;
                itemLive = false;
                for (size_t branch = 0; branch < group.branches.size();
                     ++branch) {
                    if (group.literal.has_value() &&
                        branch != (*group.literal ? 0u : 1u)) {
                        continue;
                    }
                    const void* branchId = group.branches[branch];
                    if (!branchId) {
                        // A missing else keeps the borrow live.
                        itemLive = true;
                        continue;
                    }
                    const CarrierContextInfo* branchInfo =
                        contextInfo(branchId);
                    if (!branchInfo) {
                        result.mayUse = true;
                        return result;
                    }
                    const Segment branchResult = childSegment(
                        prefixLen, branchId,
                        branchInfo->startSequence,
                        branchInfo->endSequence);
                    item.mayUse = item.mayUse || branchResult.mayUse;
                    itemLive = itemLive || branchResult.outgoingLive;
                    item.stopLive = item.stopLive || branchResult.stopLive;
                    item.skipLive = item.skipLive || branchResult.skipLive;
                    if (item.mayUse) {
                        result.mayUse = true;
                        return result;
                    }
                }
                break;
            }
            case CarrierContextKind::Repeat: {
                if (info->neverEnters) {
                    itemLive = true;
                    break;
                }
                const Segment body = childSegment(
                    prefixLen, child, info->startSequence,
                    info->endSequence);
                item.mayUse = body.mayUse;
                itemLive = body.stopLive || info->maySkip;
                if (info->fallthroughExits) {
                    itemLive = itemLive || body.outgoingLive || body.skipLive;
                }
                // Stop/skip are consumed by this repeat.
                break;
            }
            case CarrierContextKind::TryFail: {
                const Segment fail = childSegment(
                    prefixLen, child, info->startSequence,
                    info->endSequence);
                item.mayUse = fail.mayUse;
                item.stopLive = fail.stopLive;
                item.skipLive = fail.skipLive;
                // The success path skips the fail block and
                // keeps the borrow live; the fail path
                // diverges, so its outgoing state is dropped.
                itemLive = true;
                break;
            }
            case CarrierContextKind::Optional: {
                if (info->neverEnters) {
                    itemLive = true;
                    break;
                }
                const Segment right = childSegment(
                    prefixLen, child, info->startSequence,
                    info->endSequence);
                item.mayUse = right.mayUse;
                item.stopLive = right.stopLive;
                item.skipLive = right.skipLive;
                // Skipping the right operand keeps the borrow
                // live unless a literal left operand forced it.
                itemLive = info->maySkip || right.outgoingLive;
                break;
            }
            case CarrierContextKind::Closure:
                // The closure guard blocks release for every
                // mentioned carrier before the proof runs; an
                // entry here means that guard was bypassed, so
                // fail closed.
                result.mayUse = true;
                return result;
            }
            result.stopLive = result.stopLive || item.stopLive;
            result.skipLive = result.skipLive || item.skipLive;
            if (item.mayUse) {
                result.mayUse = true;
                return result;
            }
            const size_t itemIndex = index;
            while (index < entries.size() &&
                   entries[index].sequence < itemEnd) {
                ++index;
            }
            if (index == itemIndex) {
                ++index;
            }
            if (!itemLive) {
                result.outgoingLive = false;
                return result;
            }
        }
        return result;
    }

    // No path from just after `stmtSequence`, inside
    // `stmtContext`, reads the carrier before a kill.
    bool noUseBeforeKill(size_t stmtSequence,
                         const std::vector<const void*>& stmtContext) {
        prefix = stmtContext;
        return solve(stmtContext.size(), stmtSequence + 1,
                     true, false, false);
    }

    // Crossing state: inside the first `contextLen`
    // contexts of prefix, at position `pos`, with the
    // may-live bits. Memoized per carrier (see
    // FlowCrossingKey): the result depends only on the
    // innermost context, the entries at or after `pos`,
    // and the bits, so a proof asked from deep inside
    // nested scans/loops reuses every outer crossing an
    // earlier statement already proved instead of
    // re-walking all levels per statement per carrier.
    bool solve(size_t contextLen, size_t pos, bool live,
               bool stopLive, bool skipLive) {
        const FlowCrossingKey key{
            contextLen == 0 ? nullptr : prefix[contextLen - 1],
            entryIndexAt(pos),
            static_cast<uint8_t>((live ? 1 : 0) |
                                 (stopLive ? 2 : 0) |
                                 (skipLive ? 4 : 0))};
        if (const auto found = crossingCache.find(key);
            found != crossingCache.end()) {
            return found->second;
        }
        const bool result =
            solveUncached(contextLen, pos, live, stopLive, skipLive);
        crossingCache.emplace(key, result);
        return result;
    }

    bool solveUncached(size_t contextLen, size_t pos, bool live,
                       bool stopLive, bool skipLive) {
        if (contextLen == 0) {
            if (!live && !stopLive && !skipLive) {
                return true;
            }
            // Pending exits at the top have no repeat to
            // cross (sema rejects stop/skip there); treat
            // them as live paths into the rest.
            const Segment rest = segment(
                0, pos, std::numeric_limits<size_t>::max());
            return !rest.mayUse;
        }
        const void* child = prefix[contextLen - 1];
        const CarrierContextInfo* info = contextInfo(child);
        if (!info) {
            return false;
        }
        if (live) {
            const Segment rest =
                segment(contextLen, pos, info->endSequence);
            if (rest.mayUse) {
                return false;
            }
            live = rest.outgoingLive;
            stopLive = stopLive || rest.stopLive;
            skipLive = skipLive || rest.skipLive;
        }
        // Cross the innermost context outward. Only the
        // path through this context matters: sibling
        // branches never run on it.
        pos = info->endSequence;
        switch (info->kind) {
        case CarrierContextKind::AltBranch: {
            const auto groupIt = altGroups.find(info->group);
            if (groupIt == altGroups.end()) {
                return false;
            }
            // A statement inside the branch a literal
            // condition proves dead never runs, so the
            // borrow may release there even though a use
            // after the group (the write-through store
            // the value feeds) keeps it live on every
            // path that does run: `cell = if false {
            // pool.reset(); None } else { ... }` stays
            // legal exactly as definite assignment trusts
            // the same literal.
            if (groupIt->second.literal.has_value()) {
                const size_t liveBranch =
                    *groupIt->second.literal ? 0u : 1u;
                if (liveBranch < groupIt->second.branches.size() &&
                    groupIt->second.branches[liveBranch] != child) {
                    return true;
                }
            }
            pos = groupIt->second.endSequence;
            break;
        }
        case CarrierContextKind::TryFail:
            // The fail path diverges; only pending exits
            // that target an outer repeat continue.
            live = false;
            break;
        case CarrierContextKind::Optional:
            // A statement in a short-circuit operand a
            // literal left side proves never evaluates is
            // on a dead path: releasing there cannot hide
            // a live borrow, exactly as in a dead branch.
            if (info->neverEnters) {
                return true;
            }
            break;
        case CarrierContextKind::Closure:
            return false;
        case CarrierContextKind::Repeat: {
            if (info->neverEnters) {
                // The statement sits in a body that never
                // runs (`loop false { pool.reset() }` in a
                // value branch): a dead path, so the
                // borrow may release there.
                return true;
            }
            bool exitLive = stopLive;
            if (info->fallthroughExits) {
                exitLive = exitLive || live || skipLive;
            }
            // Later iterations re-enter with the fallthrough
            // or skip state; evaluating the body once with
            // the borrow live covers them, because the
            // may-live bit cannot grow past live.
            if (live || skipLive) {
                const Segment body = segment(
                    contextLen, info->startSequence,
                    info->endSequence);
                if (body.mayUse) {
                    return false;
                }
                exitLive = exitLive || body.stopLive;
                if (info->fallthroughExits) {
                    exitLive = exitLive || body.outgoingLive ||
                               body.skipLive;
                }
            }
            live = exitLive;
            stopLive = false;
            skipLive = false;
            break;
        }
        }
        return solve(contextLen - 1, pos, live, stopLive, skipLive);
    }
};

} // namespace

namespace ownership_detail {

bool carrierNoUseBeforeKill(
    const std::vector<CarrierLivenessEvent>& events,
    const std::vector<CarrierExitEvent>& exits,
    const std::unordered_map<const void*, CarrierContextInfo>& contexts,
    const std::unordered_map<const void*, CarrierAltGroup>& altGroups,
    const std::string& bindingKey, size_t stmtSequence,
    const std::vector<const void*>& stmtContext,
    std::unordered_map<
        std::string,
        std::unordered_map<FlowSegmentKey, FlowSegmentCacheEntry,
                           FlowSegmentKeyHash>>& segmentCache,
    std::unordered_map<
        std::string,
        std::unordered_map<FlowCrossingKey, bool,
                           FlowCrossingKeyHash>>& crossingCache) {
    BorrowFlowProof proof(events, exits, contexts, altGroups,
                          bindingKey, segmentCache, crossingCache);
    return proof.noUseBeforeKill(stmtSequence, stmtContext);
}

} // namespace ownership_detail

} // namespace claw::frontend
