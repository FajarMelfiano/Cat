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
    // quadratic in depth per carrier. The merged entry
    // stream is not materialized either: events are this
    // carrier's (a handful) but exits are every
    // return/stop/skip in the function (one per nesting
    // level in a loop nest), so merging the two streams
    // into a fresh vector per proof query cost
    // O(exits) allocation and copying per carrier per
    // statement, before the memoized solve below could
    // answer from its cache. Both streams are recorded
    // in walker sequence order with unique sequences, so
    // the proof walks them as a two-pointer merge and
    // skips a child item's range with binary searches
    // instead of stepping over every entry inside it.
    struct Entry {
        size_t sequence = 0;
        CarrierEventKind kind = CarrierEventKind::Use;
        bool isExit = false;
        CarrierExitKind exitKind = CarrierExitKind::Return;
        const std::string* bindingKey = nullptr;
        const std::vector<const void*>* context = nullptr;
    };
    using Segment = FlowSegmentCacheEntry;

    const std::vector<CarrierLivenessEvent>& events;
    const std::vector<CarrierExitEvent>& exits;
    const FlatMemoMap<const void*, CarrierContextInfo>& contexts;
    const FlatMemoMap<const void*, CarrierAltGroup>& altGroups;
    std::string_view bindingKey;
    FlatMemoMap<FlowSegmentKey, FlowSegmentCacheEntry,
                FlowSegmentKeyHash>& segmentCache;
    // Shared cache for segments holding none of this
    // carrier's events (see flowSharedSegmentCache).
    FlatMemoMap<FlowSegmentKey, FlowSegmentCacheEntry,
                FlowSegmentKeyHash>& sharedSegmentCache;
    FlatMemoMap<FlowCrossingKey, bool,
                FlowCrossingKeyHash>& crossingCache;
    // Scratch context-prefix stack for segment(): the
    // first prefixLen entries name the segment's context
    // chain. Child segments overwrite the slot at their
    // depth instead of copying the whole prefix vector
    // per child (quadratic in nesting depth per carrier).
    // The buffer itself is the checker's, reused across
    // proof queries: allocating and copying the chain
    // per query was the same quadratic term one level up.
    std::vector<const void*>& prefix;
    FlatMemoMap<const void*, bool>& chainFailsClosed;
    // Function exit reads the carrier (a self-store
    // guard on a `ref mut` parameter root escapes to
    // the caller): a return/fallthrough with the borrow
    // live is a use, not a kill.
    bool exitIsUse = false;

    BorrowFlowProof(const std::vector<CarrierLivenessEvent>& eventStream,
                    const std::vector<CarrierExitEvent>& exitStream,
                    const FlatMemoMap<const void*, CarrierContextInfo>& contextMap,
                    const FlatMemoMap<const void*, CarrierAltGroup>& groupMap,
                    std::string_view key,
                    FlowCarrierCache& cache,
                    FlatMemoMap<FlowSegmentKey,
                                FlowSegmentCacheEntry,
                                FlowSegmentKeyHash>& sharedCache,
                    std::vector<const void*>& prefixScratch,
                    FlatMemoMap<const void*, bool>&
                        failsClosedMemo,
                    bool exitReadsCarrier = false)
        : events(eventStream), exits(exitStream),
          contexts(contextMap), altGroups(groupMap),
          bindingKey(key), segmentCache(cache.segments),
          sharedSegmentCache(sharedCache),
          crossingCache(cache.crossings),
          prefix(prefixScratch),
          chainFailsClosed(failsClosedMemo),
          exitIsUse(exitReadsCarrier) {}

    // First entry at or after a sequence position. The
    // proof's answers depend on positions only through
    // which entries they select, so memo keys bucket
    // positions by this index.
    size_t entryIndexAt(size_t sequence) const {
        const auto firstEvent = std::lower_bound(
            events.begin(), events.end(), sequence,
            [](const CarrierLivenessEvent& event, size_t value) {
                return event.sequence < value;
            });
        const auto firstExit = std::lower_bound(
            exits.begin(), exits.end(), sequence,
            [](const CarrierExitEvent& exit, size_t value) {
                return exit.sequence < value;
            });
        return static_cast<size_t>(firstEvent - events.begin()) +
               static_cast<size_t>(firstExit - exits.begin());
    }

    const CarrierContextInfo* contextInfo(const void* id) const {
        return contexts.find(id);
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
        // A range holding none of this carrier's events
        // transforms by the exit stream and the contexts
        // alone, identically for every carrier: share
        // those segments across carriers, keyed by the
        // exit range they select. At carrier-per-level
        // nesting most body segments a proof crosses
        // hold no event of the queried carrier, and
        // evaluating each once per carrier was quadratic
        // in depth before any statement ran.
        const auto eventIndexAt = [&](size_t sequence) {
            return static_cast<size_t>(
                std::lower_bound(
                    events.begin(), events.end(), sequence,
                    [](const CarrierLivenessEvent& event,
                       size_t value) {
                        return event.sequence < value;
                    }) -
                events.begin());
        };
        if (eventIndexAt(lo) == eventIndexAt(hi)) {
            // Keyed by the raw sequence range: segment
            // ranges are context boundaries (or a
            // statement position to a context boundary),
            // identical across carriers, so the raw range
            // selects the same exits without binary
            // searching the exit stream per segment call.
            const FlowSegmentKey key{
                lo, hi, prefixLen,
                prefixLen == 0 ? nullptr
                               : prefix[prefixLen - 1],
                exitIsUse};
            if (const auto* found =
                    sharedSegmentCache.find(key)) {
                return *found;
            }
            Segment result = segmentImpl(prefixLen, lo, hi);
            sharedSegmentCache.emplace(key, result);
            return result;
        }
        const FlowSegmentKey key{
            entryIndexAt(lo), entryIndexAt(hi), prefixLen,
            prefixLen == 0 ? nullptr : prefix[prefixLen - 1],
            exitIsUse};
        if (const auto* found = segmentCache.find(key)) {
            return *found;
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
        // Two-pointer merge of the event and exit streams
        // (see the struct comment): `nextEntry` peeks the
        // earlier of the two heads without consuming it.
        const auto eventAtOrAfter = [&](size_t from, size_t sequence) {
            const auto first = std::lower_bound(
                events.begin() + static_cast<std::ptrdiff_t>(from),
                events.end(), sequence,
                [](const CarrierLivenessEvent& event, size_t value) {
                    return event.sequence < value;
                });
            return static_cast<size_t>(first - events.begin());
        };
        const auto exitAtOrAfter = [&](size_t from, size_t sequence) {
            const auto first = std::lower_bound(
                exits.begin() + static_cast<std::ptrdiff_t>(from),
                exits.end(), sequence,
                [](const CarrierExitEvent& exit, size_t value) {
                    return exit.sequence < value;
                });
            return static_cast<size_t>(first - exits.begin());
        };
        size_t eventIndex = eventAtOrAfter(0, lo);
        size_t exitIndex = exitAtOrAfter(0, lo);
        const auto nextEntry = [&]() -> Entry {
            if (exitIndex == exits.size() ||
                (eventIndex < events.size() &&
                 events[eventIndex].sequence <
                     exits[exitIndex].sequence)) {
                const auto& event = events[eventIndex];
                return Entry{event.sequence, event.kind, false,
                             CarrierExitKind::Return,
                             &event.bindingKey, event.context.get()};
            }
            const auto& exit = exits[exitIndex];
            return Entry{exit.sequence, CarrierEventKind::Use,
                         true, exit.kind, nullptr, exit.context.get()};
        };
        const auto advanceEntry = [&](const Entry& entry) {
            if (entry.isExit) {
                ++exitIndex;
            } else {
                ++eventIndex;
            }
        };
        while ((eventIndex < events.size() ||
                exitIndex < exits.size())) {
            const Entry entry = nextEntry();
            if (entry.sequence >= hi) {
                break;
            }
            if (entry.context->size() == prefixLen) {
                // A leaf use/kill/exit with the borrow live.
                if (entry.isExit) {
                    if (exitIsUse &&
                        entry.exitKind ==
                            CarrierExitKind::Return) {
                        // The guard escapes to the caller
                        // with the borrow live: the caller
                        // may read the slot after return.
                        result.mayUse = true;
                        return result;
                    }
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
                advanceEntry(entry);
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
                const CarrierAltGroup* groupPtr =
                    altGroups.find(info->group);
                if (!groupPtr) {
                    result.mayUse = true;
                    return result;
                }
                const CarrierAltGroup& group = *groupPtr;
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
            // Skip the item's whole range in both streams
            // by binary search: stepping entry by entry
            // over a nested item re-walked every inner
            // exit at every nesting level of every
            // carrier's segment.
            const size_t skippedEvents =
                eventAtOrAfter(eventIndex, itemEnd);
            const size_t skippedExits =
                exitAtOrAfter(exitIndex, itemEnd);
            if (skippedEvents == eventIndex &&
                skippedExits == exitIndex) {
                advanceEntry(entry);
            } else {
                eventIndex = skippedEvents;
                exitIndex = skippedExits;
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
    // True when crossing out of the statement's context
    // chain can fail closed (a closure context, or a
    // context the walker never recorded): the zero-bits
    // shortcut in solve() must not bypass that.
    bool prefixFailsClosed = false;

    bool noUseBeforeKill(size_t stmtSequence,
                         const std::vector<const void*>& stmtContext) {
        prefix.assign(stmtContext.begin(),
                      stmtContext.end());
        // The chain is the unique structured path to its
        // innermost context, so the fails-closed answer
        // memoizes on that id instead of re-hashing every
        // context on the chain per proof query.
        prefixFailsClosed = false;
        if (!stmtContext.empty()) {
            const void* innermost = stmtContext.back();
            if (const auto* found =
                    chainFailsClosed.find(innermost)) {
                prefixFailsClosed = *found;
            } else {
                for (const void* id : stmtContext) {
                    const CarrierContextInfo* info =
                        contextInfo(id);
                    if (!info ||
                        info->kind ==
                            CarrierContextKind::Closure) {
                        prefixFailsClosed = true;
                        break;
                    }
                }
                chainFailsClosed.emplace(innermost,
                                         prefixFailsClosed);
            }
        }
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
        // No live path remains: crossing further contexts
        // only transforms the three bits (a repeat's exit
        // state is a combination of them, a try-fail
        // clears live), so zero bits stay zero to the top
        // and no later use can read the old borrow.
        // Walking every outer level per carrier anyway
        // was quadratic in nesting depth. A closure or
        // unrecorded context still fails closed below.
        if (!live && !stopLive && !skipLive &&
            !prefixFailsClosed) {
            return true;
        }
        // Keyed by the raw position: crossings converge
        // on context end sequences exactly, so the raw
        // position hits the same memo entries the entry
        // index bucketed, without binary searching both
        // streams per crossing level per carrier.
        const FlowCrossingKey key{
            contextLen == 0 ? nullptr : prefix[contextLen - 1],
            pos,
            static_cast<uint8_t>((live ? 1 : 0) |
                                 (stopLive ? 2 : 0) |
                                 (skipLive ? 4 : 0))};
        if (const auto* found = crossingCache.find(key)) {
            return *found;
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
            if (rest.mayUse) {
                return false;
            }
            // Falling off the end with the borrow live
            // escapes exactly like a return when the
            // caller owns the root.
            return !exitIsUse ||
                   (!rest.outgoingLive && !rest.stopLive &&
                    !rest.skipLive);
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
            const CarrierAltGroup* group =
                altGroups.find(info->group);
            if (!group) {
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
            if (group->literal.has_value()) {
                const size_t liveBranch =
                    *group->literal ? 0u : 1u;
                if (liveBranch < group->branches.size() &&
                    group->branches[liveBranch] != child) {
                    return true;
                }
            }
            pos = group->endSequence;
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
    const FlatMemoMap<const void*, CarrierContextInfo>& contexts,
    const FlatMemoMap<const void*, CarrierAltGroup>& altGroups,
    std::string_view bindingKey, size_t stmtSequence,
    const std::vector<const void*>& stmtContext,
    FlowCarrierCache& carrierCache,
    FlatMemoMap<FlowSegmentKey, FlowSegmentCacheEntry,
                FlowSegmentKeyHash>& sharedSegmentCache,
    std::vector<const void*>& prefixScratch,
    FlatMemoMap<const void*, bool>& chainFailsClosed,
    bool exitIsUse) {
    BorrowFlowProof proof(events, exits, contexts, altGroups,
                          bindingKey, carrierCache,
                          sharedSegmentCache, prefixScratch,
                          chainFailsClosed, exitIsUse);
    return proof.noUseBeforeKill(stmtSequence, stmtContext);
}

} // namespace ownership_detail

} // namespace claw::frontend
