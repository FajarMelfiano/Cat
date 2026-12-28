// Release of dead lexical borrows before a statement, over
// the walker's recorded events (see ownership_liveness.cpp).

#include "claw_ownership/ownership_internal.h"
#include "claw_ownership/ownership_liveness_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <functional>
#include <limits>
#include <string_view>

namespace claw::frontend {

using namespace ownership_detail;


void OwnershipChecker::releaseDeadLexicalBorrows(const Stmt* stmt) {
    if (!stmt || !stmt->span.isValid()) {
        return;
    }
    const size_t* stmtSeq = stmtSequence.find(stmt);
    const CarrierContextChain* stmtCtx =
        stmtContext.find(stmt);
    const bool haveStmtPos = stmtSeq != nullptr &&
                             stmtCtx != nullptr;

    // Phase 0: self-store guards with a named slot
    // (`h.arm()` stored into `h.fs[]`, guarding `h.xs`)
    // release once no later use touches that slot or
    // the whole root, even while a disjoint sibling is
    // still used: after the stored closure's last call,
    // pushing the sibling cannot stale a buffer nothing
    // reads again (call-then-push). The proof is the
    // carrier flow proof over the root's events filtered
    // to whole-root and slot-overlapping uses plus
    // kills of the exact binding, so a later call,
    // extraction, alias derivation, whole-root hand-off,
    // or a loop back edge to any of those keeps the
    // guard. A clone on an alias/extraction carrier is
    // not released here (its carrier is not the root
    // binding; it keeps its own liveness and still
    // conflicts), and a closure-mentioned root never
    // releases early: a captured root may be read when
    // the closure runs, after any later statement.
    // Inside the storing frame itself the root may be a
    // `ref mut` parameter (`self` in `arm`, an explicit
    // `h: ref mut Holder`): no later slot use in this
    // frame proves nothing, because the caller owns the
    // root and may call the stored closure after return.
    // The proof then counts function exit as a slot use,
    // so only a kill of the slot (a whole-field
    // replacement, a whole-binding rebind) on every path
    // before exit releases the guard there
    // (integrasi47 audit).
    if (haveStmtPos && hasSelfGuardTokens) {
        const auto pathsOverlap =
            [](const std::vector<std::string>& left,
               const std::vector<std::string>& right) {
                const size_t common =
                    std::min(left.size(), right.size());
                for (size_t i = 0; i < common; ++i) {
                    if (left[i] != right[i]) {
                        return false;
                    }
                }
                return true;
            };
        for (auto& [name, state] : varStates) {
            if (state.backendBindingKey.empty()) {
                continue;
            }
            const auto infoIt = carrierNameInfo.find(name);
            if (infoIt != carrierNameInfo.end() &&
                infoIt->second.closureMentioned) {
                continue;
            }
            const auto eventsIt =
                carrierEventsByName.find(name);
            if (eventsIt == carrierEventsByName.end()) {
                continue;
            }
            std::vector<size_t> deadIds;
            for (const BorrowToken& token :
                 state.activeBorrows) {
                if (!token.selfGuard ||
                    !token.carrierAccessPath.has_value() ||
                    token.carrierBindingKey !=
                        state.backendBindingKey.str()) {
                    continue;
                }
                std::vector<CarrierLivenessEvent> filtered;
                for (const CarrierLivenessEvent& event :
                     eventsIt->second) {
                    if (event.bindingKey !=
                        state.backendBindingKey.str()) {
                        continue;
                    }
                    if (event.metadataOnly &&
                        event.usePath.size() <
                            token.carrierAccessPath->size() &&
                        pathsOverlap(
                            event.usePath,
                            *token.carrierAccessPath)) {
                        continue;
                    }
                    if (event.kind ==
                        CarrierEventKind::Kill) {
                        // A kill releases this guard only
                        // when the place it kills contains
                        // the slot: a whole-binding rebind
                        // (empty path) or a whole-field
                        // replacement above the slot.
                        if (event.usePath.size() <=
                                token.carrierAccessPath
                                    ->size() &&
                            pathsOverlap(
                                event.usePath,
                                *token.carrierAccessPath)) {
                            filtered.push_back(event);
                        }
                        continue;
                    }
                    if (event.usePath.empty() ||
                        pathsOverlap(
                            event.usePath,
                            *token.carrierAccessPath)) {
                        filtered.push_back(event);
                    }
                }
                std::string cacheKey =
                    state.backendBindingKey.str() +
                    "|selfguard|";
                for (const std::string& segment :
                     *token.carrierAccessPath) {
                    cacheKey += segment;
                    cacheKey += '/';
                }
                const bool exitIsUse =
                    state.isParameter &&
                    state.type->viewKind == "ref mut";
                if (ownership_detail::carrierNoUseBeforeKill(
                        filtered, carrierExits,
                        carrierContexts, carrierAltGroups,
                        state.backendBindingKey.str(),
                        *stmtSeq, **stmtCtx,
                        flowSegmentCache[cacheKey],
                        flowSharedSegmentCache,
                        flowPrefixScratch,
                        flowChainFailsClosed, exitIsUse)) {
                    deadIds.push_back(token.borrowId);
                }
            }
            if (!deadIds.empty()) {
                state.activeBorrows.eraseIf(
                    [&](const BorrowToken& token) {
                        return std::find(
                                   deadIds.begin(),
                                   deadIds.end(),
                                   token.borrowId) !=
                               deadIds.end();
                    });
            }
        }
    }

    // Phase 1: decide which carriers are dead at this
    // statement (textual last use, cached proof, or a
    // fresh flow proof). The proof is a pure query, so
    // evaluating it before the token guards below only
    // fills its cache earlier; a carrier the guards veto
    // keeps exactly the state it had. Deciding first
    // means the token indices of phase 2 are built only
    // for carriers that can actually release, and only
    // over those carriers: building full indices
    // (hashing every binding and every active token)
    // at nearly every statement was the dominant
    // carrier-per-level cost, because a must-enter scan
    // makes every outer carrier proof-dead at its entry
    // statement even after an outer level already
    // released its token.
    struct Candidate {
        // Views into varStates: the map is not mutated
        // while candidates are decided, and phase 3 only
        // resets lexical borrows / erases tokens, so the
        // key and binding-key strings stay put. Copying
        // both strings per candidate per statement was
        // allocation traffic at carrier-per-level nesting.
        std::string_view name;
        std::string_view backendBindingKey;
        SharedLexicalBorrow lexicalToken;
        std::vector<size_t> borrowIds;
        bool closureGuard = false;
        bool sharedWithOther = false;
        // A `ref mut` parameter carrier: its ordinary
        // tokens release at last use like any carrier's
        // (a held-claim guard on `p: ref mut Pool` ends
        // when `p` is last read), but a self-store guard
        // tagged with it escapes to the caller and is
        // kept out of this candidate's release set;
        // phase 0 and the whole-field kill decide it.
        bool keepSelfGuards = false;
    };
    std::vector<Candidate> candidates;
    for (auto& [name, state] : varStates) {
        // A borrow carrier, a closure binding, or a container
        // holding a closure (`Holder`, `Vec[fn]`, `Maybe[fn]`)
        // is a carrier: its tagged capture tokens end at its
        // last use exactly like a `ref` carrier's token.
        // Cached on the shared type: asking the carrier
        // test (several string compares) for every
        // binding at every statement was a quadratic
        // term of its own at carrier-per-level nesting.
        bool carrierType;
        if (const auto cached = state.type.cachedCarrier()) {
            carrierType = *cached;
        } else {
            carrierType =
                ownership_detail::isBorrowCarrierType(
                    state.type);
            state.type.setCachedCarrier(carrierType);
        }
        // fn-deep is only consulted for non-carrier
        // containers and the escaping guard below; asking
        // it for every carrier at every statement made
        // release quadratic in live carriers before any
        // proof ran.
        std::optional<bool> fnDeepCache;
        const auto fnDeep = [&]() {
            if (!fnDeepCache.has_value()) {
                fnDeepCache = typeContainsFnDeep(state.type);
            }
            return *fnDeepCache;
        };
        if (state.isClosureCapture || state.backendBindingKey.empty() ||
            (!carrierType && !fnDeep())) {
            continue;
        }
        if (!state.carrierInfoResolved) {
            const auto infoIt = carrierNameInfo.find(name);
            state.carrierInfoResolved = true;
            state.hasCarrierInfo =
                infoIt != carrierNameInfo.end();
            if (state.hasCarrierInfo) {
                state.carrierInfo = infoIt->second;
            }
        }
        const CarrierNameInfo* info =
            state.hasCarrierInfo ? &state.carrierInfo
                                 : nullptr;
        // A carrier defined outside this repeating body: the
        // next iteration may read it again, so only the flow
        // proof below (which re-evaluates the body for the
        // back edge) may release it here, and a loop-condition
        // use of its name blocks even that.
        const bool outerCarrierInLoop =
            state.definedLoopDepth < loopDepth;
        if (outerCarrierInLoop && info && info->loopCondition) {
            continue;
        }
        // The textual shortcut is only sound when no use
        // event sits after this statement in walker order:
        // a write-through target use is recorded after the
        // value it stores, so its span (`cell = if flag {
        // pool.reset(); None } else { ... }`, the target on
        // an earlier line than the branch) is textually
        // before the branch statement while the use itself
        // runs after it. Such a carrier falls through to
        // the flow proof, which sees the deferred use.
        const bool useEventAfterStmt =
            haveStmtPos && info && info->hasUseEvent &&
            info->lastUseSequence > *stmtSeq;
        const bool escapingParamCarrier =
            state.isParameter &&
            state.type->viewKind == "ref mut";
        const bool textualDead =
            !outerCarrierInLoop && !useEventAfterStmt &&
            (!info || !info->hasLastUse ||
             spanBefore(info->lastUse, stmt->span));
        bool dead = textualDead;
        if (!textualDead) {
            // Flow-aware release: no path from this statement
            // reads the carrier before a kill of the exact same
            // binding, so every later use reads a new borrow (or
            // the carrier is dead on that path).
            if (!haveStmtPos || !info || !info->hasEvents) {
                continue;
            }
            // A cached true proof also answers a
            // statement in a descendant structured
            // context inside its validity window: every
            // path from the deeper statement, prefixed
            // by the path that reached it, is a path
            // from the proved statement, and the window
            // (until the next kill of this binding or
            // exit) guarantees the prefix contains no
            // kill that would make the deeper borrow a
            // different one. A false proof does not
            // transfer (its witness may run through a
            // sibling branch), and neither does a true
            // proof to a shallower or sibling context.
            // At carrier-per-level nesting this answers
            // every outer carrier at every inner level
            // from the one proof at the outermost scan.
            const bool proofCacheHit =
                state.proofValid &&
                state.proofGeneration == walkerGeneration &&
                *stmtSeq < state.proofValidUntil &&
                ((state.proofContextSize ==
                      (*stmtCtx)->size() &&
                  state.proofInnermost ==
                      ((*stmtCtx)->empty()
                           ? nullptr
                           : (*stmtCtx)->back())) ||
                 (state.proofResult &&
                  state.proofContextSize <=
                      (*stmtCtx)->size() &&
                  (state.proofContextSize == 0 ||
                   (**stmtCtx)
                           [state.proofContextSize - 1] ==
                       state.proofInnermost)));
            if (proofCacheHit) {
                if (!state.proofResult) {
                    continue;
                }
                dead = true;
            } else {
                const auto events =
                    carrierEventsByName.find(name);
                if (events == carrierEventsByName.end()) {
                    continue;
                }
                const bool noUseBeforeKill =
                    ownership_detail::carrierNoUseBeforeKill(
                        events->second, carrierExits,
                        carrierContexts, carrierAltGroups,
                        state.backendBindingKey.str(),
                        *stmtSeq, **stmtCtx,
                        flowSegmentCache
                            [state.backendBindingKey.str()],
                        flowSharedSegmentCache,
                        flowPrefixScratch,
                        flowChainFailsClosed);
                // Valid until the next event that can change
                // the answer: any event after a false result,
                // the next kill of this binding after a true
                // one (see the proof cache on TrackedVar).
                size_t validUntil =
                    std::numeric_limits<size_t>::max();
                for (const CarrierLivenessEvent& event :
                     events->second) {
                    if (event.sequence <= *stmtSeq) {
                        continue;
                    }
                    if (!noUseBeforeKill ||
                        (event.kind ==
                             CarrierEventKind::Kill &&
                         event.bindingKey ==
                             state.backendBindingKey)) {
                        validUntil = event.sequence;
                        break;
                    }
                }
                for (const CarrierExitEvent& exit :
                     carrierExits) {
                    if (exit.sequence > *stmtSeq) {
                        validUntil =
                            std::min(validUntil, exit.sequence);
                        break;
                    }
                }
                state.proofValid = true;
                state.proofResult = noUseBeforeKill;
                state.proofInnermost =
                    (*stmtCtx)->empty()
                        ? nullptr
                        : (*stmtCtx)->back();
                state.proofContextSize =
                    (*stmtCtx)->size();
                state.proofValidUntil = validUntil;
                state.proofGeneration = walkerGeneration;
                dead = noUseBeforeKill;
            }
        }
        if (!dead) {
            continue;
        }
        Candidate candidate;
        candidate.name = name;
        candidate.backendBindingKey =
            state.backendBindingKey.str();
        candidate.lexicalToken = state.lexicalBorrow;
        // A closure-mentioned or escaping carrier may still
        // release its own tokens when every token is guarded
        // by a clone that stays active on the ultimate owner
        // (a borrow-capture clone, a copy/store adoption
        // clone) or whose clone has provably ended (a
        // transient call, a carrier rebind). Without such a
        // clone the carrier's token is the only guard on an
        // owner a stored/returned/captured closure may read
        // after any later statement, so it stays lexical.
        candidate.closureGuard =
            info && (info->closureMentioned ||
                     (info->escaping && fnDeep()));
        candidate.keepSelfGuards = escapingParamCarrier;
        if (candidate.lexicalToken.has_value() &&
            candidate.lexicalToken->borrowId != 0) {
            candidate.borrowIds.push_back(
                candidate.lexicalToken->borrowId);
        }
        candidates.push_back(std::move(candidate));
    }
    if (candidates.empty()) {
        return;
    }

    // Phase 2: each candidate's active tokens -- the one
    // it still holds lexically (seeded above), plus every
    // token it acquired that a branch/loop join carried
    // past the point where the lexical token was merged
    // away or replaced by another path's token. The
    // carrier binding key on the token keeps an alias
    // carrier's equal token out of this set. One scan
    // over the bindings and their active tokens answers
    // every candidate at once, keyed by candidate
    // carrier key / borrow id, instead of indexing all
    // bindings and tokens whether they can release or
    // not.
    {
        // Open-addressing candidate table: one
        // allocation, no per-entry node, rebuilt per
        // statement over candidates only.
        size_t capacity = 16;
        while (capacity < candidates.size() * 2) {
            capacity *= 2;
        }
        std::vector<std::pair<std::string_view, size_t>>
            candidateByKey(
                capacity,
                {std::string_view{},
                 std::numeric_limits<size_t>::max()});
        const size_t mask = capacity - 1;
        const auto slotOf = [&](std::string_view key) {
            size_t slot =
                std::hash<std::string_view>{}(key) & mask;
            while (candidateByKey[slot].second !=
                       std::numeric_limits<size_t>::max() &&
                   candidateByKey[slot].first != key) {
                slot = (slot + 1) & mask;
            }
            return slot;
        };
        // Several candidates can share one carrier key
        // (an inherited token's bindings); chain them
        // so every one collects the key's token ids,
        // exactly as the old key index answered each.
        std::vector<size_t> nextCandidate(
            candidates.size(),
            std::numeric_limits<size_t>::max());
        for (size_t i = 0; i < candidates.size(); ++i) {
            std::pair<std::string_view, size_t>& entry =
                candidateByKey[slotOf(
                    candidates[i].backendBindingKey)];
            nextCandidate[i] = entry.second;
            entry = {candidates[i].backendBindingKey, i};
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    if (active.carrierBindingKey.empty() ||
                        active.borrowId == 0) {
                        return;
                    }
                    size_t found =
                        candidateByKey
                            [slotOf(active.carrierBindingKey)]
                                .second;
                    while (found !=
                           std::numeric_limits<
                               size_t>::max()) {
                        if (active.selfGuard &&
                            candidates[found]
                                .keepSelfGuards) {
                            found = nextCandidate[found];
                            continue;
                        }
                        std::vector<size_t>& ids =
                            candidates[found].borrowIds;
                        if (std::find(
                                ids.begin(), ids.end(),
                                active.borrowId) ==
                            ids.end()) {
                            ids.push_back(active.borrowId);
                        }
                        found = nextCandidate[found];
                    }
                });
        }
    }
    // A token shared with another live binding (a pick
    // branch binding or a try binding inheriting the
    // carrier's token) stays until scope end, since
    // releasing through one name would unprotect the
    // other. The closure guard needs, per candidate
    // token, whether some active token is a reborrow
    // descendant of it. Both are one scan each, over
    // candidate ids only.
    size_t totalCandidateIds = 0;
    for (const Candidate& candidate : candidates) {
        totalCandidateIds += candidate.borrowIds.size();
    }
    size_t idCapacity = 16;
    while (idCapacity < totalCandidateIds * 2) {
        idCapacity *= 2;
    }
    std::vector<std::pair<size_t, size_t>> candidateById(
        idCapacity,
        {std::numeric_limits<size_t>::max(),
         std::numeric_limits<size_t>::max()});
    const size_t idMask = idCapacity - 1;
    const auto idSlotOf = [&](size_t id) {
        size_t slot = (id * 0x9e3779b97f4a7c15ULL) & idMask;
        while (candidateById[slot].first !=
                   std::numeric_limits<size_t>::max() &&
               candidateById[slot].first != id) {
            slot = (slot + 1) & idMask;
        }
        return slot;
    };
    for (size_t i = 0; i < candidates.size(); ++i) {
        for (const size_t id : candidates[i].borrowIds) {
            std::pair<size_t, size_t>& entry =
                candidateById[idSlotOf(id)];
            if (entry.first ==
                std::numeric_limits<size_t>::max()) {
                entry = {id, i};
            } else if (entry.second != i) {
                // One token id in several candidates is
                // a shared token: every holder is vetoed,
                // not only the first one indexed. The
                // holder scan below then only has to
                // catch a non-candidate holder of a
                // single-candidate token.
                candidates[entry.second].sharedWithOther =
                    true;
                candidates[i].sharedWithOther = true;
            }
        }
    }
    const auto candidateIndexOf = [&](size_t id) {
        return candidateById[idSlotOf(id)].second;
    };
    if (totalCandidateIds != 0) {
        for (const auto& [name, state] : varStates) {
            if (!state.lexicalBorrow.has_value() ||
                state.lexicalBorrow->borrowId == 0) {
                continue;
            }
            const size_t found = candidateIndexOf(
                state.lexicalBorrow->borrowId);
            if (found !=
                    std::numeric_limits<size_t>::max() &&
                candidates[found].name !=
                    std::string_view(name)) {
                candidates[found].sharedWithOther = true;
            }
        }
    }
    std::unordered_set<size_t> descendantAncestorIds;
    const bool anyClosureGuard = std::any_of(
        candidates.begin(), candidates.end(),
        [](const Candidate& candidate) {
            return candidate.closureGuard &&
                   !candidate.borrowIds.empty();
        });
    if (anyClosureGuard && totalCandidateIds != 0) {
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    for (const size_t ancestor :
                         active.reborrowAncestorIds) {
                        if (ancestor != active.borrowId &&
                            candidateIndexOf(ancestor) !=
                                std::numeric_limits<
                                    size_t>::max()) {
                            descendantAncestorIds.insert(
                                ancestor);
                        }
                    }
                });
        }
    }

    std::vector<const Candidate*> dead;
    for (const Candidate& candidate : candidates) {
        if (candidate.borrowIds.empty() &&
            !candidate.lexicalToken.has_value()) {
            continue;
        }
        if (candidate.closureGuard) {
            bool guarded = !candidate.borrowIds.empty();
            for (const size_t borrowId :
                 candidate.borrowIds) {
                if (endedCaptureSourceIds.count(borrowId)) {
                    continue;
                }
                if (!descendantAncestorIds.count(borrowId)) {
                    guarded = false;
                    break;
                }
            }
            if (!guarded) {
                continue;
            }
        }
        if (candidate.sharedWithOther) {
            continue;
        }
        dead.push_back(&candidate);
    }
    if (dead.empty()) {
        return;
    }

    // Phase 3: release every dead carrier's tokens in
    // one pass. The released tokens are capture clones
    // whose guard has provably ended on every path from
    // here (last use, or no use before a kill): record
    // their source tokens as ended, exactly as a rebind
    // kill does, so the source carrier (`sa` captured by
    // a closure stored in a loop, its clone released at
    // the loop tail) may release at its own last use
    // instead of staying lexical forever. Recording is
    // a set insert over ancestors, so batching every
    // dead carrier's ending tokens records exactly the
    // per-carrier sequence's set.
    size_t totalDeadIds = 0;
    for (const Candidate* candidate : dead) {
        totalDeadIds += candidate->borrowIds.size();
    }
    size_t deadCapacity = 16;
    while (deadCapacity < totalDeadIds * 2) {
        deadCapacity *= 2;
    }
    std::vector<size_t> deadIds(
        deadCapacity, std::numeric_limits<size_t>::max());
    const size_t deadMask = deadCapacity - 1;
    const auto deadSlotOf = [&](size_t id) {
        size_t slot =
            (id * 0x9e3779b97f4a7c15ULL) & deadMask;
        while (deadIds[slot] !=
                   std::numeric_limits<size_t>::max() &&
               deadIds[slot] != id) {
            slot = (slot + 1) & deadMask;
        }
        return slot;
    };
    for (const Candidate* candidate : dead) {
        for (const size_t id : candidate->borrowIds) {
            deadIds[deadSlotOf(id)] = id;
        }
    }
    const auto isDeadId = [&](size_t id) {
        return deadIds[deadSlotOf(id)] == id;
    };
    if (totalDeadIds != 0) {
        std::vector<BorrowToken> ending;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    if (isDeadId(active.borrowId)) {
                        ending.push_back(active);
                    }
                });
        }
        noteCaptureTokensEnded(ending);
    }
    for (const Candidate* carrier : dead) {
        const auto it =
            varStates.find(std::string(carrier->name));
        if (it != varStates.end() &&
            it->second.lexicalBorrow.has_value() &&
            carrier->lexicalToken.has_value() &&
            it->second.lexicalBorrow->borrowId ==
                carrier->lexicalToken->borrowId) {
            BorrowToken released = *carrier->lexicalToken;
            if (released.carrierBindingKey.empty()) {
                released.carrierBindingKey =
                    it->second.backendBindingKey;
            }
            if (!released.carrierBindingKey.empty()) {
                releasedLexicalGuards
                    [released.carrierBindingKey] =
                    SharedBorrowToken::make(
                        released);
            }
            it->second.lexicalBorrow.reset();
        }
    }
    // Release by exact borrow id: two shared borrows of
    // one owner hold equal tokens, and equality release
    // could drop the wrong carrier's token.
    if (totalDeadIds != 0) {
        for (auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.eraseIf(
                [&](const BorrowToken& active) {
                    return isDeadId(active.borrowId);
                });
        }
    }
    // A lexical token without an id (transient
    // acquisition) releases by equality on its root, as
    // before.
    for (const Candidate* carrier : dead) {
        if (carrier->lexicalToken.has_value() &&
            carrier->lexicalToken->borrowId == 0) {
            const BorrowToken& token =
                *carrier->lexicalToken;
            const auto rootIt =
                varStates.find(borrowTokenRootEntryKey(token));
            if (rootIt != varStates.end() &&
                rootIt->second.bindingIdentity ==
                    token.rootBindingIdentity) {
                rootIt->second.activeBorrows.eraseLastEqual(
                    token);
            }
        }
    }
}

} // namespace claw::frontend
