#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <iterator>
#include <unordered_set>

namespace claw::frontend {

using namespace ownership_detail;

namespace {

// Whether two tracked types differ in their Fn category tree
// (borrow View vs move Owned vs non-capturing Plain at any Fn
// node). A loop back edge that only changes the literal a
// closure slot holds still changes the next iteration's
// consume/drop decisions, so it counts as an entry difference
// for the re-validation pass.
bool fnCategoryTreeDiffers(const ResolvedType& left,
                           const ResolvedType& right) {
    if (left.name != right.name ||
        left.params.size() != right.params.size()) {
        return false;
    }
    if (left.name == "Fn" && left.category != right.category) {
        return true;
    }
    for (size_t i = 0; i < left.params.size(); ++i) {
        if (fnCategoryTreeDiffers(left.params[i], right.params[i])) {
            return true;
        }
    }
    return false;
}

// Whether joining edge's Fn categories into base's
// changes base at any Fn node (the may-borrow lattice
// View > Owned > Plain > Unknown, as in
// mergeTrackedState's joinFnCategoryTree).
bool fnCategoryJoinDiffers(const ResolvedType& base,
                           const ResolvedType& edge) {
    if (base.name != edge.name ||
        base.params.size() != edge.params.size()) {
        return false;
    }
    if (base.name == "Fn") {
        const auto rank = [](TypeCategory category) {
            switch (category) {
                case TypeCategory::View: return 3;
                case TypeCategory::Owned: return 2;
                case TypeCategory::Plain: return 1;
                default: return 0;
            }
        };
        if (rank(edge.category) > rank(base.category)) {
            return true;
        }
    }
    for (size_t i = 0; i < base.params.size(); ++i) {
        if (fnCategoryJoinDiffers(base.params[i],
                                  edge.params[i])) {
            return true;
        }
    }
    return false;
}

} // namespace

void OwnershipChecker::checkRepeatedBody(const std::function<void()>& runIteration,
                                         LoopEntry entry) {
    // Non-const: the fused pass below rewrites each
    // entry to its after-loop value and moves the map
    // into the after state, instead of building a
    // second map with a node allocation and a key copy
    // per binding per nesting level.
    auto baseline = varStates;
    // Released-guard record as of entry: a guard released
    // inside the body must not cover an entry guard, only
    // one release had already proved dead before the loop
    // (the must-enter scan entry release). The guards are
    // shared, so the snapshot is a vector of pointers,
    // not a copy of the map and every guard's strings
    // per nesting level.
    std::vector<SharedBorrowToken>
        baselineReleasedGuards;
    baselineReleasedGuards.reserve(
        releasedLexicalGuards.size());
    for (const auto& [key, guard] : releasedLexicalGuards) {
        (void)key;
        baselineReleasedGuards.push_back(guard);
    }
    const bool baselineReachable = pathReachable;
    const size_t diagnosticsBefore = diagnostics.size();

    loopEdgeStack.emplace_back();
    ++loopDepth;
    runIteration();
    --loopDepth;
    LoopEdgeCollector edges = std::move(loopEdgeStack.back());
    loopEdgeStack.pop_back();

    // The body-end state is varStates itself until the
    // second pass replaces it; retaining a copy of every
    // binding (and an owner's whole borrow list) per
    // nesting level was pure overhead, since mergeEdge
    // below already falls back to the baseline for
    // bindings an edge does not carry.
    const auto& bodyState = varStates;
    const bool bodyReachable = pathReachable;

    // State at the top of a later iteration: first entry
    // merged with every back edge (fallthrough and
    // `skip`). Materialized only when the second pass
    // actually runs (below): copying every binding per
    // nesting level to answer entryDiffers was quadratic
    // allocation traffic, and the difference test reads
    // the merged fields directly from the edges.
    const auto mergeEdge = [&](std::unordered_map<std::string, TrackedVar>& target,
                               const std::unordered_map<std::string, TrackedVar>& edge) {
        // Merge each baseline binding's edge state (or its
        // baseline state when the edge does not carry it)
        // directly: materializing the retained map first
        // copied every TrackedVar per edge per level.
        for (auto& [name, state] : target) {
            const auto found = edge.find(name);
            // An edge that does not carry the binding
            // merges the baseline state, which is the
            // target's own entry value here: the target
            // is seeded from the baseline (restored
            // where the fused pass rewrote it).
            mergeTrackedState(
                state,
                found != edge.end() ? found->second : state);
        }
    };
    // State after the loop, by how control can actually leave.
    // The zero-iteration edge only flows out when the body may
    // be skipped; an unconditional loop leaves only through
    // `stop`, and a scan over an Array (always at least one
    // element) or a provably non-empty range/vec/string literal leaves
    // through its body edges. `loop false`
    // keeps the entry state and its body's edges are dead.
    // The after state and the entry-difference test
    // below both read every baseline binding's state on
    // the same edges (the body/skip back edges, plus
    // `stop` for the after state), so they are computed
    // in one fused pass over the baseline further down:
    // separate retain/merge/entry passes each re-hashed
    // every binding name into every edge map and copied
    // the baseline map again, per nesting level. The
    // edge roles here are exactly the old construction:
    // a may-skip loop seeds the after state from the
    // baseline and merges every exit edge, a must-enter
    // or stop-only loop retains the first exit edge and
    // merges the rest, and `loop false` keeps the entry
    // state. No exit edge at all (an unconditional loop
    // without `stop`) leaves no after state.
    using StateMap =
        std::unordered_map<std::string, TrackedVar>;
    struct EdgeRole {
        const StateMap* edge;
        bool back;
        bool after;
    };
    std::vector<EdgeRole> edgeRoles;
    bool afterSeedBaseline = false;
    if (entry == LoopEntry::NeverEnter) {
        afterSeedBaseline = true;
    } else if (entry == LoopEntry::StopOnlyExit) {
        if (bodyReachable) {
            edgeRoles.push_back({&bodyState, true, false});
        }
        for (const auto& skipState : edges.skipStates) {
            edgeRoles.push_back({&skipState, true, false});
        }
        for (const auto& stopState : edges.stopStates) {
            edgeRoles.push_back({&stopState, false, true});
        }
    } else if (entry == LoopEntry::BodyEdgesExit) {
        if (bodyReachable) {
            edgeRoles.push_back({&bodyState, true, true});
        }
        for (const auto& skipState : edges.skipStates) {
            edgeRoles.push_back({&skipState, true, true});
        }
        for (const auto& stopState : edges.stopStates) {
            edgeRoles.push_back({&stopState, false, true});
        }
    } else {
        afterSeedBaseline = true;
        if (bodyReachable) {
            edgeRoles.push_back({&bodyState, true, true});
        }
        for (const auto& skipState : edges.skipStates) {
            edgeRoles.push_back({&skipState, true, true});
        }
        for (const auto& stopState : edges.stopStates) {
            edgeRoles.push_back({&stopState, false, true});
        }
    }
    const bool hasAfterEdge = std::any_of(
        edgeRoles.begin(), edgeRoles.end(),
        [](const EdgeRole& role) { return role.after; });
    std::optional<StateMap> afterState;
    // The entry-difference test only gates the second
    // pass below; when that pass cannot run (never
    // enters, unreachable entry, or the first pass
    // already reported), computing it is wasted work
    // per nesting level.
    const bool needEntryDiffers =
        entry != LoopEntry::NeverEnter &&
        baselineReachable &&
        diagnostics.size() == diagnosticsBefore;
    bool entryDiffers = false;

    // Active borrows compare as guard identities, not as
    // a token list: rebinding a carrier in the body
    // (`s = a.span()`) mints a fresh token id for the same
    // guard (same root, path, kind, carrier, and capture
    // source), and the back-edge merge keeps both the old
    // and the new token, so the list grows on every pass
    // even though a later iteration reads exactly the
    // borrow profile the first one did. The baseline list
    // can also be shorter than the entry list for the
    // same guard: last-use release at a must-enter scan
    // entry already proved the carrier's old borrow dead
    // (the body rebinds it before any exit read), so its
    // token is gone from the owner's active list and the
    // carrier's lexical borrow was reset; the released
    // guard record (releasedLexicalGuards) still names
    // the guard the rebind recreates. Comparing lists therefore
    // re-ran every nested scan/loop body that rebinds a
    // carrier -- exponential in nesting depth (depth 12
    // took seconds, depth 16 hung `claw check`).
    //
    // The second pass only has work when a later iteration
    // may hold a guard the first did not: an entry guard
    // already named by a baseline active token or by a
    // baseline carrier's lexical borrow is the same guard
    // profile, and a guard the body kills only makes the
    // next iteration freer than the first (the lexical
    // comparison below still catches a carrier rebound to
    // a different or payload-less value). A genuinely new
    // guard (a different root, path, kind, carrier, or
    // capture source reaching the next iteration, such as
    // a closure first stored into a container in the body)
    // still differs and re-validates.
    const auto sameGuard = [](const BorrowToken& a,
                              const BorrowToken& b) {
        return a == b &&
            a.carrierBindingKey == b.carrierBindingKey &&
            a.captureSourceName == b.captureSourceName &&
            a.captureSourceBindingIdentity ==
                b.captureSourceBindingIdentity &&
            a.moveCarrierCapture == b.moveCarrierCapture &&
            a.reservedPlace == b.reservedPlace;
    };
    // Lexical guards by pointer into the baseline and
    // released-guard records; only a guard whose carrier
    // key must be filled from its binding is copied.
    // Copying every carrier's token per nesting level
    // (strings and access paths included) was quadratic
    // allocation traffic on its own. The list itself is
    // built lazily on the first candidate the baseline
    // active list does not cover: when every entry list
    // is the baseline list object unchanged (carrier
    // live through the body), building it at every
    // nesting level was the same quadratic term.
    // Owning handles: the fused pass below rewrites
    // baseline entries to after values while later
    // bindings still consult this list, so a raw
    // pointer into an entry could dangle.
    std::optional<std::vector<
        SharedBorrowToken>>
        baselineLexicalGuardsCache;
    const auto baselineLexicalGuards =
        [&]() -> const std::vector<
            SharedBorrowToken>& {
        if (!baselineLexicalGuardsCache.has_value()) {
            baselineLexicalGuardsCache.emplace();
            auto& guards = *baselineLexicalGuardsCache;
            guards.reserve(baselineReleasedGuards.size() +
                           baseline.size());
            for (const auto& guard :
                 baselineReleasedGuards) {
                guards.push_back(guard);
            }
            for (const auto& [name, state] : baseline) {
                (void)name;
                if (state.lexicalBorrow.has_value()) {
                    if (state.lexicalBorrow
                            ->carrierBindingKey.empty()) {
                        BorrowToken guard =
                            *state.lexicalBorrow;
                        guard.carrierBindingKey =
                            state.backendBindingKey;
                        guards.push_back(
                            SharedBorrowToken::make(
                                std::move(guard)));
                    } else {
                        guards.push_back(
                            state.lexicalBorrow.shared());
                    }
                }
            }
        }
        return *baselineLexicalGuardsCache;
    };
    // Coverage is a set-membership test over guard
    // identities. Scanning both lists per entry guard is
    // quadratic in the guards one owner holds (one per
    // carrier-per-level nesting), at every level; index
    // the lexical guards once and each binding's baseline
    // guards on demand, keyed on exactly the fields
    // sameGuard compares.
    struct GuardKey {
        const BorrowToken* token;
        bool operator==(const GuardKey& other) const {
            const BorrowToken& a = *token;
            const BorrowToken& b = *other.token;
            return a == b &&
                a.carrierBindingKey == b.carrierBindingKey &&
                a.captureSourceName == b.captureSourceName &&
                a.captureSourceBindingIdentity ==
                    b.captureSourceBindingIdentity &&
                a.moveCarrierCapture == b.moveCarrierCapture &&
                a.reservedPlace == b.reservedPlace;
        }
    };
    struct GuardKeyHash {
        size_t operator()(const GuardKey& key) const {
            const BorrowToken& token = *key.token;
            size_t hash = std::hash<std::string>{}(token.rootName);
            const auto mix = [&hash](size_t value) {
                hash ^= value + 0x9e3779b97f4a7c15ULL +
                    (hash << 6) + (hash >> 2);
            };
            for (const std::string& step : token.accessPath) {
                mix(std::hash<std::string>{}(step));
            }
            mix(std::hash<std::string>{}(token.viewKind));
            mix(std::hash<std::string>{}(
                token.rootBindingIdentity));
            mix(std::hash<std::string>{}(token.carrierBindingKey));
            mix(std::hash<std::string>{}(token.captureSourceName));
            mix(std::hash<std::string>{}(
                token.captureSourceBindingIdentity));
            mix(token.moveCarrierCapture ? 1 : 0);
            mix(token.reservedPlace ? 1 : 0);
            return hash;
        }
    };
    using GuardSet =
        std::unordered_set<GuardKey, GuardKeyHash>;
    const auto guardSetOf =
        [](const BorrowTokenList& guards) {
            GuardSet set;
            set.reserve(guards.size() * 2);
            guards.forEachToken(
                [&](const BorrowToken& guard) {
                    set.insert(GuardKey{&guard});
                });
            return set;
        };
    // Built lazily on the first guard the baseline list
    // itself does not cover: at carrier-per-level
    // nesting most bindings' entry list is the baseline
    // list object unchanged, and indexing every lexical
    // guard (hashing seven strings each) at every level
    // was quadratic on its own.
    std::optional<GuardSet> lexicalGuardSet;
    const auto lexicalGuards = [&]() -> const GuardSet& {
        if (!lexicalGuardSet.has_value()) {
            lexicalGuardSet.emplace();
            lexicalGuardSet->reserve(
                baselineLexicalGuards().size() * 2);
            for (const auto& guard :
                 baselineLexicalGuards()) {
                lexicalGuardSet->insert(
                    GuardKey{guard.get()});
            }
        }
        return *lexicalGuardSet;
    };
    const auto guardsCovered =
        [&](const BorrowTokenList& entryGuards,
            const BorrowTokenList& baselineGuards) {
            if (entryGuards.empty() ||
                entryGuards.sharesWith(baselineGuards)) {
                return true;
            }
            // Only entry tokens whose treap node the
            // baseline list does not share can be
            // uncovered: a shared-subtree token is a
            // baseline guard itself. At carrier-per-level
            // nesting that is the one rebind token, so
            // indexing every baseline/lexical guard into
            // hash sets per nesting level (the old path
            // whenever the lists differed) is replaced by
            // a direct scan per candidate; the indexes
            // are built only when the candidate set is
            // large (branch joins sharing little).
            std::vector<const BorrowToken*> candidates;
            entryGuards.tokensNotSharedWith(baselineGuards,
                                            candidates);
            // The lexical list size is bounded by the
            // released record plus the baseline bindings;
            // using the bound keeps the threshold test
            // from building the list it is deciding
            // whether to scan.
            if (candidates.size() *
                    (baselineGuards.size() +
                     baselineReleasedGuards.size() +
                     baseline.size()) <=
                8192) {
                for (const BorrowToken* candidate :
                     candidates) {
                    const BorrowToken& token = *candidate;
                    const bool covered =
                        baselineGuards.anyToken(
                            [&](const BorrowToken& other) {
                                return sameGuard(token, other);
                            }) ||
                        std::any_of(
                            baselineLexicalGuards().begin(),
                            baselineLexicalGuards().end(),
                            [&](const auto& other) {
                                return sameGuard(token,
                                                 *other);
                            });
                    if (!covered) {
                        return false;
                    }
                }
                return true;
            }
            const GuardSet baselineGuardSet =
                guardSetOf(baselineGuards);
            for (const BorrowToken* candidate : candidates) {
                if (!baselineGuardSet.count(
                        GuardKey{candidate}) &&
                    !lexicalGuards().count(
                        GuardKey{candidate})) {
                    return false;
                }
            }
            return true;
        };
    // The merged entry state differs from the baseline
    // exactly when some back edge's merged fields do:
    // storage joins, static-borrow and proven-independent-
    // tuple ANDs, the lexical
    // borrow survives only when every edge holds the
    // same one at an initialized join, Fn categories
    // join, and the merged guard list is covered exactly
    // when every edge's list is. Reading those off the
    // edges avoids materializing the entry map (and
    // merging every binding) at every nesting level.
    // Original entry values the fused pass rewrites,
    // kept only while the second pass may still run:
    // it seeds from the baseline, which the pass
    // rewrites in place into the after state. A binding
    // whose after value is field-for-field its entry
    // value needs no record.
    std::vector<std::pair<std::string, TrackedVar>>
        savedOriginals;
    const auto sameTrackedVar =
        [](const TrackedVar& a, const TrackedVar& b) {
            return a.type.sharesWith(b.type) &&
                a.isMutableStorage == b.isMutableStorage &&
                a.storageState == b.storageState &&
                a.activeBorrows.sharesWith(b.activeBorrows) &&
                a.lexicalBorrow.sharesWith(b.lexicalBorrow) &&
                a.backendBindingKey == b.backendBindingKey &&
                a.bindingIdentity == b.bindingIdentity &&
                a.isStaticBorrow == b.isStaticBorrow &&
                a.isClosureCapture == b.isClosureCapture &&
                a.isParameter == b.isParameter &&
                a.declaredUninitialized ==
                    b.declaredUninitialized &&
                a.definedLoopDepth == b.definedLoopDepth &&
                a.carrierInfoResolved ==
                    b.carrierInfoResolved &&
                a.hasCarrierInfo == b.hasCarrierInfo &&
                a.proofValid == b.proofValid &&
                a.proofResult == b.proofResult &&
                a.proofInnermost == b.proofInnermost &&
                a.proofContextSize == b.proofContextSize &&
                a.proofValidUntil == b.proofValidUntil &&
                a.proofGeneration == b.proofGeneration &&
                a.provenIndependentTuple ==
                    b.provenIndependentTuple &&
                a.provenWritableSpan == b.provenWritableSpan &&
                a.knownHarmlessPlaces ==
                    b.knownHarmlessPlaces;
        };
    {
        const bool hasAfterState =
            afterSeedBaseline || hasAfterEdge;
        if (hasAfterState && needEntryDiffers) {
            // The lexical guard list reads baseline
            // lexical borrows; build it before the pass
            // rewrites entries to after values.
            (void)baselineLexicalGuards();
        }
        // Edge states for one binding, on the stack in
        // the common case (body plus a skip/stop or
        // two); a body with many exits spills.
        std::array<const TrackedVar*, 8> stackStates;
        std::vector<const TrackedVar*> heapStates;
        for (auto& [name, before] : baseline) {
            const TrackedVar** edgeStates =
                stackStates.data();
            if (edgeRoles.size() > stackStates.size()) {
                heapStates.assign(edgeRoles.size(),
                                  nullptr);
                edgeStates = heapStates.data();
            }
            for (size_t i = 0; i < edgeRoles.size(); ++i) {
                const StateMap& edge = *edgeRoles[i].edge;
                const auto found = edge.find(name);
                edgeStates[i] = found != edge.end()
                                    ? &found->second
                                    : &before;
            }
            if (needEntryDiffers && !entryDiffers) {
                StorageState mergedStorage =
                    before.storageState;
                bool staticKept = before.isStaticBorrow;
                bool tupleKept =
                    before.provenIndependentTuple;
                bool lexicalKept = true;
                bool differs = false;
                for (size_t i = 0; i < edgeRoles.size();
                     ++i) {
                    if (!edgeRoles[i].back) {
                        continue;
                    }
                    const TrackedVar& state =
                        *edgeStates[i];
                    // An edge holding the baseline binding
                    // itself (every merged field shared or
                    // equal: the common carrier-per-level
                    // case, where the body touched one
                    // binding of O(depth)) contributes no
                    // difference: the storage/static/tuple
                    // joins keep the baseline values, the
                    // lexical borrow is kept, the guard list
                    // is the baseline list, and joining a
                    // type's Fn categories into itself
                    // cannot raise any of them. Testing
                    // that directly skips the guard-coverage
                    // and Fn-tree walks per untouched
                    // binding per nesting level.
                    if (state.storageState ==
                            before.storageState &&
                        state.isStaticBorrow ==
                            before.isStaticBorrow &&
                        state.provenIndependentTuple ==
                            before.provenIndependentTuple &&
                        state.knownHarmlessPlaces ==
                            before.knownHarmlessPlaces &&
                        state.lexicalBorrow.sharesWith(
                            before.lexicalBorrow) &&
                        state.activeBorrows.sharesWith(
                            before.activeBorrows) &&
                        state.type.sharesWith(before.type)) {
                        continue;
                    }
                    mergedStorage = mergeStorageState(
                        mergedStorage, state.storageState);
                    staticKept =
                        staticKept && state.isStaticBorrow;
                    tupleKept = tupleKept &&
                        state.provenIndependentTuple;
                    lexicalKept = lexicalKept &&
                        state.lexicalBorrow ==
                            before.lexicalBorrow;
                    if (!guardsCovered(
                            state.activeBorrows,
                            before.activeBorrows) ||
                        fnCategoryJoinDiffers(before.type,
                                              state.type)) {
                        differs = true;
                        break;
                    }
                }
                const bool lexicalDiffers =
                    before.lexicalBorrow.has_value() &&
                    (!lexicalKept ||
                     mergedStorage !=
                         StorageState::Initialized);
                if (differs ||
                    mergedStorage != before.storageState ||
                    staticKept != before.isStaticBorrow ||
                    tupleKept !=
                        before.provenIndependentTuple ||
                    lexicalDiffers) {
                    entryDiffers = true;
                }
            }
            if (hasAfterState) {
                // Seed from the baseline or the first
                // exit edge, then merge the remaining
                // exit edges in order: exactly the old
                // retain-then-mergeEdge construction,
                // read off the edge states already found
                // for this binding. The result rewrites
                // the baseline entry in place; the map
                // itself becomes the after state below.
                // The untouched binding (the body changed
                // one of O(depth) bindings) reaches here
                // with every exit edge holding its entry
                // value field-for-field: materializing
                // that after value and assigning it back
                // copied the TrackedVar twice per binding
                // per nesting level for no state change,
                // so those shapes keep the entry as-is.
                // A seeded join of identical edges is
                // the identity merge except for its
                // lexical reset on a maybe-unavailable
                // slot, applied directly below.
                size_t afterCount = 0;
                const TrackedVar* onlyAfter = nullptr;
                bool allAfterSame = true;
                for (size_t i = 0; i < edgeRoles.size();
                     ++i) {
                    if (!edgeRoles[i].after) {
                        continue;
                    }
                    ++afterCount;
                    onlyAfter = edgeStates[i];
                    allAfterSame = allAfterSame &&
                        sameTrackedVar(*edgeStates[i],
                                       before);
                }
                if (allAfterSame && afterSeedBaseline) {
                    if (afterCount > 0 &&
                        before.storageState !=
                            StorageState::Initialized &&
                        before.lexicalBorrow.has_value()) {
                        if (needEntryDiffers) {
                            savedOriginals.emplace_back(
                                name, before);
                        }
                        before.lexicalBorrow.reset();
                    }
                } else if (allAfterSame &&
                           afterCount == 1) {
                    // After value is the entry itself.
                    (void)onlyAfter;
                } else {
                    std::optional<TrackedVar> afterValue;
                    if (afterSeedBaseline) {
                        afterValue = before;
                    }
                    for (size_t i = 0;
                         i < edgeRoles.size(); ++i) {
                        if (!edgeRoles[i].after) {
                            continue;
                        }
                        if (!afterValue.has_value()) {
                            afterValue = *edgeStates[i];
                        } else {
                            mergeTrackedState(
                                *afterValue,
                                *edgeStates[i]);
                        }
                    }
                    if (needEntryDiffers &&
                        !sameTrackedVar(*afterValue,
                                        before)) {
                        savedOriginals.emplace_back(
                            name, before);
                    }
                    before = std::move(*afterValue);
                }
            }
        }
        if (hasAfterState) {
            afterState = std::move(baseline);
        }
    }

    // Re-validate one iteration from the back-edge entry state. Diagnostics
    // and drop scheduling from this pass merge into the first pass: a
    // binding that only holds a value from the second iteration on (for
    // example assigned conditionally in the body) still needs its
    // conditional drop before reassignment, or the previous iteration's
    // value leaks. Borrow provenance from the first pass stays
    // authoritative. Skipping
    // it when the first pass already reported an error keeps nested loops
    // from multiplying work; the program is rejected either way.
    if (entryDiffers && entry != LoopEntry::NeverEnter && baselineReachable &&
        diagnostics.size() == diagnosticsBefore) {
        const auto savedDiagnostics = diagnostics;
        auto savedResult = ownershipResult;
        const auto savedProvenance = borrowProvenance;
        const auto savedScopeStack = scopeStack;
        const size_t savedNextBindingIdentity = nextBindingIdentity;

        // Materialize the entry state before replacing
        // varStates: bodyState aliases varStates, so
        // seeding varStates from the baseline first would
        // merge the baseline with itself and lose the
        // body back edge. When the fused pass rewrote
        // the baseline into the after state, restore the
        // saved entry values over it first.
        auto entryState =
            afterState.has_value() ? *afterState : baseline;
        for (const auto& [name, original] :
             savedOriginals) {
            entryState[name] = original;
        }
        if (bodyReachable) {
            mergeEdge(entryState, bodyState);
        }
        for (const auto& skipState : edges.skipStates) {
            mergeEdge(entryState, skipState);
        }
        varStates = std::move(entryState);
        pathReachable = baselineReachable;
        loopEdgeStack.emplace_back();
        ++loopDepth;
        runIteration();
        --loopDepth;
        loopEdgeStack.pop_back();

        std::vector<Diagnostic> fresh;
        for (size_t i = savedDiagnostics.size(); i < diagnostics.size(); ++i) {
            const auto& candidate = diagnostics[i];
            const auto duplicate = [&](const Diagnostic& other) {
                return other.message == candidate.message &&
                    other.span.line == candidate.span.line &&
                    other.span.column == candidate.span.column &&
                    other.span.length == candidate.span.length;
            };
            if (std::none_of(savedDiagnostics.begin(), savedDiagnostics.end(), duplicate) &&
                std::none_of(fresh.begin(), fresh.end(), duplicate)) {
                fresh.push_back(candidate);
            }
        }
        diagnostics = savedDiagnostics;
        diagnostics.insert(diagnostics.end(), fresh.begin(), fresh.end());
        // Union the second pass's drop scheduling into the first
        // pass's. When the passes disagree on conditionality the
        // conditional (flag-guarded) form wins: it drops exactly
        // when a value is present on either iteration.
        const auto mergeDrops = [](auto& target, const auto& source) {
            for (const auto& [key, drops] : source) {
                auto& merged = target[key];
                for (const auto& drop : drops) {
                    const auto existing = std::find_if(
                        merged.begin(), merged.end(),
                        [&](const DropAction& other) {
                            return other.name == drop.name &&
                                other.bindingKey == drop.bindingKey;
                        });
                    if (existing == merged.end()) {
                        merged.push_back(drop);
                    } else {
                        existing->conditional =
                            existing->conditional || drop.conditional;
                    }
                }
            }
        };
        mergeDrops(savedResult.dropsBeforeStmt, ownershipResult.dropsBeforeStmt);
        mergeDrops(savedResult.dropsAtBlockEnd, ownershipResult.dropsAtBlockEnd);
        for (const auto& [expr, clears] : ownershipResult.dropFlagClears) {
            auto& merged = savedResult.dropFlagClears[expr];
            for (const auto& clear : clears) {
                if (std::find_if(merged.begin(), merged.end(),
                                 [&](const DropFlagClear& other) {
                                     return other.name == clear.name &&
                                         other.bindingKey == clear.bindingKey;
                                 }) == merged.end()) {
                    merged.push_back(clear);
                }
            }
        }
        ownershipResult = savedResult;
        borrowProvenance = savedProvenance;
        scopeStack = savedScopeStack;
        nextBindingIdentity = savedNextBindingIdentity;
    }

    if (afterState.has_value()) {
        varStates = std::move(*afterState);
        pathReachable = baselineReachable;
    } else {
        // No exit edge at all (unconditional loop without
        // `stop`, or every body edge returns): what follows
        // cannot run.
        varStates = baseline;
        pathReachable = false;
    }
}

void OwnershipChecker::checkStmt(Stmt* stmt) {
    if (!pathReachable) {
        return;
    }
    // Dataflow borrow: a carrier with no use at or after this
    // statement no longer borrows its owner (see
    // ownership_liveness.cpp for the conservative guards).
    releaseDeadLexicalBorrows(stmt);

    if (auto* bind = dynamic_cast<BindingStmt*>(stmt)) {
        if (bind->tuplePattern) {
            const ResolvedType tupleType = bind->value ? typeOfExpr(bind->value.get()) : makeUnknownType();
            const auto* identifierSource = bind->value ? dynamic_cast<IdentExpr*>(bind->value.get()) : nullptr;
            const bool projectedSource = bind->value &&
                (dynamic_cast<MemberExpr*>(bind->value.get()) || dynamic_cast<IndexExpr*>(bind->value.get()));
            if (tupleType.name == "Tuple" && tupleType.isOwned() && projectedSource) {
                reportError(
                    bind->value.get(),
                    "Cannot destructure an owned tuple projection; move the whole tuple into a local first.");
            }
            // Independence is proven before the value is
            // consumed: consuming a maker element clears
            // the derived guard that proves dependence.
            const bool provenIndependent =
                bind->value &&
                tupleValueProvenIndependent(bind->value.get());
            if (bind->value) {
                checkExpr(bind->value.get(), tupleType.name == "Tuple" && tupleType.isOwned() &&
                    !identifierSource && !projectedSource);
                if (!pathReachable) {
                    return;
                }
            }

            if (tupleType.name == "Tuple") {
                if (identifierSource) {
                    auto* source = identifierSource;
                    const auto sourceIt = varStates.find(source->name);
                    if (sourceIt != varStates.end() && isDefinitelyInitialized(sourceIt->second.storageState)) {
                        auto& sourceState = sourceIt->second;
                        recordDropFlagClear(source, source->name, sourceState);
                        std::unordered_set<std::string> ownedVisiting;
                        if (sourceState.isClosureCapture &&
                            pickTypeContainsOwned(sourceState.type, ownedVisiting) &&
                            rejectCaptureMove(source, source->name, sourceState)) {
                            sourceState.storageState = StorageState::Moved;
                            sourceState.activeBorrows.clear();
                        } else if (hasActiveBorrow(sourceState)) {
                            // The aggregate's own envguard /
                            // maker-pair stamp is not a view
                            // blocking the destructure; the
                            // named maker-pair rejection below
                            // decides that separation.
                            const BorrowToken* borrow = nullptr;
                            for (const BorrowToken& active :
                                 sourceState.activeBorrows) {
                                const std::string& root =
                                    active.rootBindingIdentity;
                                if (active.storedElementGuard) {
                                    pendingPickStoredGuards
                                        .push_back(active);
                                    continue;
                                }
                                if (active.carrierBindingKey ==
                                        sourceState
                                            .backendBindingKey &&
                                    (root ==
                                         "envguard:" +
                                             sourceState
                                                 .backendBindingKey ||
                                     root ==
                                         "aggregate:" +
                                             sourceState
                                                 .backendBindingKey)) {
                                    continue;
                                }
                                borrow = &active;
                                break;
                            }
                            if (borrow) {
                                const auto origin = borrowOrigin(*borrow);
                                if (origin.has_value() && origin->isValid()) {
                                    reportError(source->span, ownerConflictMessage(source->name, *borrow, "move"),
                                        "move occurs here", {DiagnosticLabel{*origin, "borrow starts here", {}}});
                                } else {
                                    reportError(source, ownerConflictMessage(source->name, *borrow, "move"));
                                }
                            } else {
                                sourceState.storageState = StorageState::Moved;
                                sourceState.activeBorrows.clear();
                            }

                        } else {
                            sourceState.storageState = StorageState::Moved;
                            sourceState.activeBorrows.clear();
                        }
                    }
                }
            }

            registerTuplePatternBindings(bind->tuplePattern.get(), tupleType);
            // Destructured closure elements adopt the
            // tuple's capture guards exactly as a plain
            // binding copy does: without this the guard
            // ended at the destructure and mutating the
            // captured owner before calling the extracted
            // closure passed `check` (a use-after-free
            // through the captured view). When the
            // elements are not proven independent (a
            // parameter tuple, an imported/contract maker
            // pair, a local maker/result pair), each
            // extracted closure additionally guards every
            // sibling binding: one element may borrow
            // another element's environment, so no sibling
            // may be consumed, mutated, or dropped before
            // the extracted closure's last use. That
            // provenance relation, not a blanket
            // destructure rejection, is what keeps the
            // dangerous separation `CAT0202` while the
            // ordinary destructure-and-call form is exact.
            // A discarded owned element cannot be guarded
            // that way (it drops at the destructure), so
            // discarding one beside an extracted closure
            // of an unproven tuple stays rejected.
            {
                struct PatternBinding {
                    std::string name;
                    std::string key;
                    ResolvedType type;
                    std::string path;
                };
                std::vector<PatternBinding> bindings;
                bool discardedOwner = false;
                const std::function<void(const PickPattern*,
                                         const ResolvedType&,
                                         const std::string&)>
                    collect = [&](const PickPattern* pattern,
                                  const ResolvedType& type,
                                  const std::string& path) {
                        if (!pattern) {
                            return;
                        }
                        if (pattern->kind ==
                            PickPatternKind::Binding) {
                            bindings.push_back(
                                {pattern->name,
                                 pattern->backendBindingKey,
                                 type, path});
                            return;
                        }
                        if (pattern->kind ==
                            PickPatternKind::Wildcard) {
                            // A discarded element drops at
                            // the destructure; only a plain
                            // scalar owns no environment an
                            // extracted closure could borrow.
                            static const std::unordered_set<
                                std::string>
                                plainScalars = {
                                    "Int8", "Int16", "Int32",
                                    "Int64", "UInt8", "UInt16",
                                    "UInt32", "UInt64", "USize",
                                    "ISize", "Float32", "Float64",
                                    "Bool", "Char", "Unit"};
                            if (type.isOwned() &&
                                !plainScalars.count(type.name)) {
                                discardedOwner = true;
                            }
                            return;
                        }
                        if (pattern->kind ==
                                PickPatternKind::Tuple &&
                            type.name == "Tuple") {
                            for (size_t i = 0;
                                 i < pattern->elements.size() &&
                                 i < type.params.size();
                                 ++i) {
                                collect(
                                    pattern->elements[i].get(),
                                    type.params[i],
                                    path + "." +
                                        std::to_string(i));
                            }
                        }
                    };
                collect(bind->tuplePattern.get(), tupleType, "");
                size_t fnDeepBindings = 0;
                for (const PatternBinding& binding : bindings) {
                    if (typeContainsFnDeep(binding.type)) {
                        ++fnDeepBindings;
                    }
                }
                // Proven independent elements (a literal
                // pair, a call whose body returns
                // independent closures, a proven tuple
                // binding) need no sibling guard: neither
                // element's environment is owned by the
                // other. Every other tuple -- a parameter
                // pair, an imported/contract maker pair, a
                // local maker/result pair -- may hold an
                // element borrowing a sibling's
                // environment, so each extracted closure
                // guards every owned sibling binding until
                // its last use instead of the destructure
                // being rejected outright.
                const bool unprovenPair =
                    !provenIndependent ||
                    !pendingAggregateTransferTokens.empty();
                if (unprovenPair && discardedOwner &&
                    fnDeepBindings >= 1) {
                    reportError(
                        bind,
                        "Cannot destructure this tuple "
                        "discarding an element beside an "
                        "extracted closure: the closure may "
                        "borrow the discarded element's "
                        "environment, which drops at the "
                        "destructure. Hint: bind every "
                        "element and keep it alive until the "
                        "closure's last call, or keep the "
                        "pair together in its tuple.");
                }
                if (unprovenPair) {
                    static const std::unordered_set<
                        std::string>
                        plainScalars = {
                            "Int8", "Int16", "Int32",
                            "Int64", "UInt8", "UInt16",
                            "UInt32", "UInt64", "USize",
                            "ISize", "Float32", "Float64",
                            "Bool", "Char", "Unit"};
                    for (const PatternBinding& carrier :
                         bindings) {
                        if (carrier.key.empty() ||
                            !typeContainsFnDeep(
                                carrier.type)) {
                            continue;
                        }
                        for (const PatternBinding& root :
                             bindings) {
                            if (root.key == carrier.key ||
                                root.type.isView() ||
                                (!typeContainsFnDeep(
                                     root.type) &&
                                 (!root.type.isOwned() ||
                                  plainScalars.count(
                                      root.type.name)))) {
                                continue;
                            }
                            auto rootIt =
                                varStates.find(root.name);
                            if (rootIt == varStates.end() ||
                                rootIt->second
                                    .backendBindingKey !=
                                    root.key) {
                                continue;
                            }
                            BorrowToken token;
                            token.rootName = root.name;
                            token.viewKind = "ref";
                            token.rootBindingIdentity =
                                rootIt->second
                                    .bindingIdentity;
                            token.borrowId =
                                nextBorrowId++;
                            token.carrierBindingKey =
                                carrier.key;
                            token.originSpan = bind->span;
                            rootIt->second.activeBorrows
                                .push_back(
                                    std::move(token));
                        }
                    }
                }
                for (const PatternBinding& binding :
                     bindings) {
                    adoptPendingPickStoredGuards(
                        binding.name);
                }
                pendingPickStoredGuards.clear();
                if (bind->value) {
                    for (const PatternBinding& binding :
                         bindings) {
                        if (binding.key.empty() ||
                            !typeContainsFnDeep(binding.type)) {
                            continue;
                        }
                        duplicateClosureCaptureTokens(
                            bind->value.get(), binding.key);
                        if (!identifierSource) {
                            acquireCarrierCandidateTokens(
                                bind->value.get(), tupleType,
                                binding.key, bind, 0, false);
                        }
                        recordClaimSummary(
                            binding.key, binding.name,
                            claimSummaryAtPath(
                                claimSummaryOf(
                                    bind->value.get()),
                                binding.path));
                    }
                }
            }
            return;
        }

const auto bindingTypeIt = semantic->result().bindingTypes.find(bind);
        const ResolvedType bindingType = bindingTypeIt != semantic->result().bindingTypes.end()
            ? bindingTypeIt->second
            : makeUnknownType();

        const size_t closureFrameDepth = pendingClosureCaptureFrames.size();
        const bool provenIndependentTuple =
            bind->value && bindingType.name == "Tuple" &&
            tupleValueProvenIndependent(bind->value.get());
        // A whole-root move (`var h2 = h`) adopts the
        // source's capture guards before the initializer
        // is checked: consuming the source clears its
        // active borrows, so adopting afterwards cloned
        // nothing and a self-store guard stayed behind on
        // the moved-from root while the new root's
        // sibling grew under the stored closure
        // (integrasi47 audit). The retargeted clone waits
        // in pendingSelfGuardTokens until defineTrackedVar
        // below; the original token still guards the move
        // itself through markSelfGuardedTransfer.
        const bool adoptedIdentSource = [&] {
            const auto* ident =
                bind->value
                    ? dynamic_cast<const IdentExpr*>(
                          bind->value.get())
                    : nullptr;
            if (!ident ||
                !typeContainsFnDeep(bindingType)) {
                return false;
            }
            // Only a source carrying a self-store guard
            // needs the early adoption; an ordinary
            // closure/maker move keeps the established
            // adopt-after-consume order its plain-maker
            // transfer proof is built on.
            const auto sourceIt =
                varStates.find(ident->name);
            if (sourceIt == varStates.end()) {
                return false;
            }
            for (const BorrowToken& active :
                 sourceIt->second.activeBorrows) {
                if (active.selfGuard &&
                    active.carrierBindingKey ==
                        ident->backendBindingKey) {
                    return true;
                }
            }
            return false;
        }();
        if (adoptedIdentSource) {
            adoptClosureValue(bind->value.get(),
                              bind->backendBindingKey,
                              closureFrameDepth, bind->name);
        }
        if (bind->value) {
            const bool consumeInitializer = !bindingType.isView() && typeOfExpr(bind->value.get()).isOwned();
            if (consumeInitializer) {
                markSelfGuardedTransfer(
                    bind->value.get(),
                    adoptedIdentSource
                        ? bind->backendBindingKey
                        : std::string{});
                markPlainMakerTransfer(
                    bind->value.get(), bind->name,
                    scopeStack.empty()
                        ? 0
                        : scopeStack.size() - 1,
                    false);
            }
            {
                const Expr* savedBoundStore =
                    expectedBoundStoreCall;
                expectedBoundStoreCall = bind->value.get();
                checkExpr(bind->value.get(),
                          consumeInitializer);
                expectedBoundStoreCall = savedBoundStore;
            }
            if (!pathReachable) {
                return;
            }
        }
        if (bind->value && typeContainsFnDeep(bindingType) &&
            !adoptedIdentSource) {
            // The new binding is the closure carrier: captures of
            // a closure literal in the initializer, and of any
            // closure binding the initializer copies or returns,
            // guard their owners until this binding's last use.
            // A container binding (Maybe/Array/choice/shape
            // holding the closure) is a carrier the same way,
            // and it may not be declared outside a captured
            // owner's scope: the closure could be called after
            // the owner drops, the escape the MIR gate rejects
            // at build.
            adoptClosureValue(bind->value.get(),
                              bind->backendBindingKey, closureFrameDepth,
                              bind->name);
            if (!scopeStack.empty()) {
                checkClosureCarrierScope(
                    bind, bind->backendBindingKey,
                    scopeStack.size() - 1, bind->name);
            }
        } else if (bind->value && isBorrowCarrierType(bindingType)) {
            // A carrier result of a closure literal call
            // (`val u = (|| t)()`): the capture clone guards
            // the ultimate owner until this binding's last
            // use, exactly like the carrier token acquired
            // below. Without the tag the clone stayed lexical
            // and mutating the owner after `u`'s last use was
            // a false reject.
            tagPendingClosureCaptures(bind->backendBindingKey,
                                      closureFrameDepth);
        }

        if (bind->value) {
            recordClosurePairIndependent(bind->name,
                                         bind->value.get());
            recordClosureWritableSpan(bind->name,
                                      bind->value.get());
        }
        TrackedVar state;
        state.provenIndependentTuple =
            provenIndependentTuple;
        state.provenWritableSpan =
            bind->value &&
            exprProvenWritableSpan(bind->value.get());
        state.knownHarmlessPlaces =
            bind->value
                ? knownHarmlessPlacesOf(bind->value.get())
                : std::nullopt;
        state.type = bindingType;
        state.isMutableStorage = bind->isMutable;
        state.declaredUninitialized = !bind->value;
        state.storageState = bind->value ? StorageState::Initialized : StorageState::Uninitialized;
        state.backendBindingKey = bind->backendBindingKey;
        state.isStaticBorrow = bind->value && isStaticBorrowExpr(bind->value.get());
        if (typeCarriesBorrow(bindingType) && bind->value) {
            // The initializer moves a source Span binding, so a proven
            // mutable Span keeps its proof on the copy. A value
            // whose may-set is wider than one owner (a branch
            // merge of two owners, a copy of such a carrier) or
            // an external/closure call result with no proven
            // single source takes the multi-candidate path
            // below even when a conservative token resolves:
            // this binding guards every candidate owner.
            std::optional<BorrowToken> token;
            if (!carrierNeedsCandidateTokens(bind->value.get()) &&
                (token = resolveBorrowToken(bind->value.get(), bindingType, false, true))) {
                token->borrowId = nextBorrowId++;
                token->carrierBindingKey = bind->backendBindingKey;
                std::optional<std::pair<size_t, size_t>> targetPosition;
                if (!scopeStack.empty()) {
                    targetPosition = std::make_pair(scopeStack.size() - 1, scopeStack.back().bindings.size());
                }
                if (!targetPosition.has_value() || !borrowFitsBindingScope(*token, *targetPosition)) {
                    reportError(
                        bind,
                        "Borrowed view `" + bindingType.describe() + "` would still be in use after the value it refers to is gone. Hint: keep the view inside the block where its owner lives, or return a view only from a ref parameter.");
                } else if (acquireBorrowToken(*token, bind->value.get())) {
                    state.lexicalBorrow = token;
                }
            } else if (!scopeStack.empty()) {
                // Guard every candidate owner until this
                // binding's last use.
                const auto acquired =
                    acquireCarrierCandidateTokens(
                        bind->value.get(), bindingType,
                        bind->backendBindingKey, bind,
                        scopeStack.size() - 1, true);
                if (!acquired.empty()) {
                    state.lexicalBorrow = acquired.front();
                }
            }
        }

        const auto priorBinding = varStates.find(bind->name);
        if (priorBinding != varStates.end() && hasActiveBorrow(priorBinding->second)) {
            if (const auto* borrow = firstActiveBorrow(priorBinding->second)) {
                reportError(
                    bind,
                    "Cannot shadow `" + bind->name + "` while a view of `" + formatBorrowTarget(*borrow) +
                        "` is still live. Hint: use a different variable name or end the view's scope first.");
            }
        }

        defineTrackedVar(bind->name, state);
        stampAggregateEnvGuard(bind->name,
                               bind->backendBindingKey,
                               bindingType);
        applyPlainMakerTransfers(bind->name);
        applyBoundStoreTransfers(bind->value.get(),
                              bind->name);
        return;
    }

    if (auto* assign = dynamic_cast<AssignStmt*>(stmt)) {
        if (assign->op != "=") {
            checkExpr(assign->target.get(), false);
        } else if (auto* index = dynamic_cast<IndexExpr*>(assign->target.get())) {
            checkExpr(index->object.get(), false);
            checkExpr(index->index.get(), false);
        }
        if (auto* ident = dynamic_cast<IdentExpr*>(assign->target.get())) {
            const size_t closureFrameDepth =
                pendingClosureCaptureFrames.size();
            const ResolvedType assignedValueType = assign->value ? typeOfExpr(assign->value.get()) : makeUnknownType();
            const bool provenIndependentTuple =
                assign->value && assign->op == "=" &&
                assignedValueType.name == "Tuple" &&
                tupleValueProvenIndependent(
                    assign->value.get());
            auto it = varStates.find(ident->name);
            bool siblingRetargeted = false;
            if (it != varStates.end() && assign->value &&
                assign->op == "=") {
                const auto* rhsBorrowEarly =
                    dynamic_cast<const BorrowExpr*>(
                        assign->value.get());
                const bool writeThroughEarly =
                    semantic &&
                    semantic->isRefMutWriteThrough(
                        it->second.type,
                        assignedValueType,
                        rhsBorrowEarly &&
                            rhsBorrowEarly->isMutable);
                if (writeThroughEarly) {
                    // A guarded sibling stored through a
                    // slot carrier (`g = m` from
                    // `try_get_mut`/`get_mut`) into a
                    // known-harmless old element
                    // retargets its guard to the
                    // ultimate container before the
                    // move is checked, exactly as the
                    // element/field/Span assign forms.
                    // The plain-maker transfer below
                    // would retarget the same guard to
                    // the payload binding that dies at
                    // the end of the `pick`, so it runs
                    // only when this store did not
                    // qualify.
                    siblingRetargeted =
                        markAssignSiblingTransfer(assign);
                }
                if (!siblingRetargeted) {
                    const auto targetPosition =
                        findBindingPosition(
                            it->second.bindingIdentity);
                    markPlainMakerTransfer(
                        assign->value.get(), ident->name,
                        targetPosition.has_value()
                            ? targetPosition->first
                            : scopeStack.size(),
                        it->second.isParameter);
                }
            }
            if (it != varStates.end() && assign->value) {
                if (it->second.type->isUnknown() && !assignedValueType.isUnknown() && !assignedValueType.isOpaqueExternal()) {
                    it->second.type = assignedValueType;
                }
                // A write-through into borrowed storage moves
                // an owned right-hand side in, exactly like a
                // field store; only a carrier rebind/acquisition
                // leaves the value unconsumed.
                const auto* rhsBorrow =
                    dynamic_cast<const BorrowExpr*>(assign->value.get());
                const bool writeThroughValue = semantic &&
                    semantic->isRefMutWriteThrough(
                        it->second.type, assignedValueType,
                        rhsBorrow && rhsBorrow->isMutable);
                const bool consumeValue = assignedValueType.isOwned() &&
                    (!isBorrowCarrierType(it->second.type) ||
                     writeThroughValue);
                const Expr* savedBoundStore =
                    expectedBoundStoreCall;
                expectedBoundStoreCall = assign->value.get();
                checkExpr(assign->value.get(), consumeValue);
                expectedBoundStoreCall = savedBoundStore;
            } else if (assign->value) {
                checkExpr(assign->value.get(), assignedValueType.isOwned());
            }

            if (!pathReachable) {
                return;
            }

            // Checking the value can replace varStates wholesale
            // (an `if`/`pick` expression merges its branch states
            // by assignment), which invalidates the iterator
            // found above; re-find the target in the merged map
            // instead of reading through a dangling iterator
            // (`part = if flag { Some(5) } else { None }` crashed
            // the checker with bad_alloc).
            it = varStates.find(ident->name);
            if (it != varStates.end()) {
                auto& state = it->second;
                if (assign->op == "=" &&
                    isBorrowCarrierType(state.type) &&
                    state.type->viewKind == "ref mut") {
                    // The slot now holds the assigned
                    // value: its known-harmless proof
                    // ends unless that value is itself
                    // known harmless, so a second
                    // guarded assign through the same
                    // slot keeps the conflict.
                    eraseHarmlessCarrierAssignPlace(assign);
                }
                if (hasActiveBorrow(state)) {
                    if (const auto* borrow = firstActiveBorrow(state)) {
                        reportError(assign, ownerConflictMessage(ident->name, *borrow, "assign to"));
                    } else {
                        reportError(assign, "Cannot assign to `" + ident->name + "` while a view of it is still in use. Hint: end the view's scope before assigning, or assign through `ref mut` instead.");
                    }
                }

                // Assigning through a `ref mut` carrier writes
                // to the borrowed storage (the shared sema
                // isRefMutWriteThrough predicate: an owned/plain
                // replacement value, or a plain value copying
                // out of another borrow in the swap form), and
                // compound assignment never rebinds either. Both
                // keep the carrier's lexical borrow live:
                // releasing it here let a second `ref mut`, an
                // arena/pool `reset`, or any other exclusive use
                // alias the still-live carrier. Only a plain `=`
                // rebind of a carrier (a read-only `ref`, a
                // Span, a Result carrier) releases the old
                // borrow and acquires the new one.
                const auto* rhsBorrow =
                    dynamic_cast<const BorrowExpr*>(assign->value.get());
                const bool writeThroughRefMut = semantic &&
                    semantic->isRefMutWriteThrough(
                        state.type, assignedValueType,
                        rhsBorrow && rhsBorrow->isMutable);
                const bool writeThroughCarrier =
                    isBorrowCarrierType(state.type) &&
                    (assign->op != "=" || writeThroughRefMut);

                // Deferred `val` (ratified design decision, 2026-12-22): the plain
                // `=` assignment that initializes it is legal
                // exactly when the binding is still uninitialized
                // on every path reaching here. Already live (or
                // moved away) means this is a second assignment;
                // maybe-live means some path already assigned.
                // The same state machine rejects a second
                // assignment in a loop/scan body, because the
                // back edge joins the initialized state into the
                // next iteration's entry.
                if (assign->op == "=" && !writeThroughCarrier &&
                    !state.isMutableStorage && state.declaredUninitialized) {
                    if (state.storageState == StorageState::Initialized ||
                        state.storageState == StorageState::Moved) {
                        reportError(
                            assign,
                            "Cannot assign to `" + ident->name +
                                "` because it is already initialized. Hint: a `val` "
                                "declared without an initializer is assigned exactly "
                                "once; declare it with `var` if it must change, or "
                                "bind the new value with a new `val`.");
                    } else if (state.storageState != StorageState::Uninitialized) {
                        reportError(
                            assign,
                            "Cannot assign to `" + ident->name +
                                "` because it may already be initialized on some "
                                "path reaching this assignment. Hint: assign a "
                                "deferred `val` on every path exactly once, for "
                                "example in both branches of an `if`/`else`, or "
                                "declare it with `var` if it must change.");
                    }
                }
                // A deferred `ref mut` carrier is acquired by its
                // first assignment; retargeting a live one stays
                // rejected (sema cannot tell the two apart, the
                // dataflow state can).
                if (assign->op == "=" && !writeThroughCarrier &&
                    state.type->viewKind == "ref mut" &&
                    assignedValueType.viewKind == "ref mut" &&
                    state.storageState != StorageState::Uninitialized &&
                    (state.isMutableStorage || !state.declaredUninitialized)) {
                    ResolvedType peeledType = semantic
                        ? semantic->refMutPointeeType(state.type)
                              .value_or(
                                  ResolvedType(state.type))
                        : ResolvedType(state.type);
                    peeledType.viewKind.clear();
                    peeledType.viewScope.clear();
                    if (!rhsBorrow && semantic &&
                        !semantic->isPlainCopyType(peeledType)) {
                        // The swap form with an owned pointee:
                        // copying it out would move out of
                        // borrowed storage (the sema message).
                        reportError(
                            assign,
                            "Cannot copy owned `" + peeledType.describe() +
                                "` out of a borrow into '" + ident->name +
                                "': that would move out of borrowed storage. Hint: "
                                "move an owned value in with `" +
                                ident->name + " = value` instead.");
                    } else {
                        reportError(
                            assign,
                            "Cannot rebind `ref mut` view binding '" + ident->name +
                                "' to a different value. Hint: bind a new view with a new `val` in a narrower scope, or write through the existing view with `" +
                                ident->name + " = value`.");
                    }
                }
                // Writing through a carrier reads the carrier
                // itself, so a deferred carrier must be acquired
                // before any write-through.
                if (assign->op == "=" && writeThroughCarrier &&
                    state.storageState != StorageState::Initialized) {
                    reportError(
                        assign, unavailableValueMessage(state.storageState, ident->name));
                }
                if (writeThroughCarrier) {
                    checkWriteThroughCarrier(assign, state);
                    if (assign->op == "=" && semantic &&
                        state.type->viewKind == "ref mut" &&
                        semantic->refMutPointeeType(state.type)) {
                        ResolvedType peeledType =
                            *semantic->refMutPointeeType(state.type);
                        // Replacing the pointee drops the old
                        // owned value exactly once, at the
                        // owner's address, after the right-hand
                        // side has been evaluated (the MIR
                        // drops-before-statement slot), and the
                        // store-through reinitializes the slot.
                        // A plain pointee has nothing to drop; a
                        // compound assignment computes from the
                        // old value and never reaches here.
                        if (peeledType.isOwned() ||
                            peeledType.isGeneric ||
                            typeContainsFnDeep(peeledType)) {
                            recordDropBeforeStmt(
                                assign, ident->name, peeledType,
                                ident->backendBindingKey, false);
                        }
                        // Storing a value that holds a closure
                        // into borrowed storage is an escape
                        // like a field store: adopt the capture
                        // guard on the carrier and scope-check
                        // it there, so a borrow-capture closure
                        // cannot outlive its captures through
                        // the owner. (A direct borrow-capture
                        // literal is already rejected by sema;
                        // an aggregate payload is the route that
                        // would slip.)
                        if (typeContainsFnDeep(peeledType) &&
                            assign->value) {
                            adoptClosureValue(
                                assign->value.get(),
                                state.backendBindingKey,
                                closureFrameDepth, ident->name);
                            // The stored value lives in
                            // the ultimate container the
                            // carrier writes through
                            // (`slot = claimer` from
                            // `get_mut`), not in the
                            // carrier binding that dies
                            // with its branch: adopt the
                            // capture guard and claim
                            // summary there too, at the
                            // carrier's place, or
                            // mutating the captured owner
                            // / claiming beside a live
                            // handle after extraction
                            // read stale storage / panicked
                            // (integrasi43 audit).
                            recordClaimSummary(
                                state.backendBindingKey,
                                ident->name,
                                claimSummaryOf(
                                    assign->value.get()));
                            for (const auto& [ultimateKey,
                                              ultimateName,
                                              ultimatePath] :
                                 successorUltimatePlaces(
                                     ident)) {
                                if (ultimateKey ==
                                    state.backendBindingKey) {
                                    continue;
                                }
                                adoptClosureValue(
                                    assign->value.get(),
                                    ultimateKey,
                                    closureFrameDepth,
                                    ultimateName);
                                recordClaimSummary(
                                    ultimateKey, ultimateName,
                                    prefixedClaimSummary(
                                        claimSummaryOf(
                                            assign->value
                                                .get()),
                                        ultimatePath));
                            }
                            if (const auto targetPosition =
                                    findBindingPosition(
                                        state.bindingIdentity)) {
                                checkClosureCarrierScope(
                                    assign, state.backendBindingKey,
                                    targetPosition->first,
                                    ident->name, state.isParameter);
                            }
                        }
                    }
                } else if (isBorrowCarrierType(state.type) ||
                           typeContainsFnDeep(state.type)) {
                    releaseLexicalBorrow(state);
                    state.lexicalBorrow.reset();
                    if (!typeContainsFnDeep(state.type)) {
                        // A view carrier rebind kills every token
                        // the previous value acquired, including
                        // the multi-root tokens of a closure-call
                        // result; a closure carrier's adopt below
                        // clones before it kills, so `f = stash(f)`
                        // stays guarded.
                        releaseClosureCaptureTokens(
                            state.backendBindingKey);
                    }
                    if (typeContainsFnDeep(state.type)) {
                        // A closure value owns its environment:
                        // replacing it drops the old environment
                        // exactly once, like any owned rebind.
                        // (Borrow carriers own nothing to drop.)
                        if (shouldScheduleDrop(state) ||
                            shouldScheduleConditionalDrop(state)) {
                            recordDropBeforeStmt(
                                assign, ident->name, state.type,
                                ident->backendBindingKey,
                                shouldScheduleConditionalDrop(state));
                        }
                    }
                    if (typeContainsFnDeep(state.type) && assign->value) {
                        adoptClosureValue(assign->value.get(),
                                          state.backendBindingKey,
                                          closureFrameDepth, ident->name);
                        // The receiving binding may not sit in an
                        // outer scope than a captured owner, or
                        // the closure could be called after the
                        // owner drops (the MIR build rejection,
                        // pulled into `check`); a container
                        // wrapper does not launder the escape.
                        if (const auto targetPosition =
                                findBindingPosition(state.bindingIdentity)) {
                            checkClosureCarrierScope(
                                assign, state.backendBindingKey,
                                targetPosition->first, ident->name,
                                state.isParameter);
                        }
                    }
                    if (assign->value &&
                        isBorrowCarrierType(state.type)) {
                        // Carrier result of a closure literal
                        // call: tag its capture clone to this
                        // binding (after the old value's tokens
                        // were killed above, so the new clone
                        // is not killed with them).
                        tagPendingClosureCaptures(
                            state.backendBindingKey,
                            closureFrameDepth);
                    }
                    if (assign->value) {
                        std::optional<BorrowToken> token;
                        if (!carrierNeedsCandidateTokens(assign->value.get()) &&
                            (token = resolveBorrowToken(assign->value.get(), state.type))) {
                            token->borrowId = nextBorrowId++;
                            token->carrierBindingKey = state.backendBindingKey;
                            const auto targetPosition = findBindingPosition(state.bindingIdentity);
                            if (!targetPosition.has_value() || !borrowFitsBindingScope(*token, *targetPosition)) {
                                reportError(
                                    assign,
                                    "Borrowed view `" + state.type->describe() + "` would still be in use after the value it refers to is gone. Hint: keep the view inside the block where its owner lives, or return a view only from a ref parameter.");
                            } else if (acquireBorrowToken(*token, assign->value.get())) {
                                state.lexicalBorrow = token;
                            }
                        } else if (isBorrowCarrierType(state.type)) {
                            if (const auto targetPosition =
                                    findBindingPosition(
                                        state.bindingIdentity)) {
                                const auto acquired =
                                    acquireCarrierCandidateTokens(
                                        assign->value.get(), state.type,
                                        state.backendBindingKey, assign,
                                        targetPosition->first, true);
                                if (!acquired.empty()) {
                                    state.lexicalBorrow =
                                        acquired.front();
                                }
                            }
                        }
                    }
                } else {
                    if (shouldScheduleDrop(state) ||
                        shouldScheduleConditionalDrop(state)) {
                        recordDropBeforeStmt(
                            assign, ident->name, state.type, ident->backendBindingKey,
                            shouldScheduleConditionalDrop(state));
                    }
                    state.activeBorrows.clear();
                }
                if (assign->op == "=" &&
                    !writeThroughCarrier) {
                    state.provenIndependentTuple =
                        provenIndependentTuple;
                    state.provenWritableSpan =
                        assign->value &&
                        exprProvenWritableSpan(
                            assign->value.get());
                    state.knownHarmlessPlaces =
                        assign->value
                            ? knownHarmlessPlacesOf(
                                  assign->value.get())
                            : std::nullopt;
                    if (assign->value) {
                        recordClosurePairIndependent(
                            ident->name,
                            assign->value.get());
                        recordClosureWritableSpan(
                            ident->name,
                            assign->value.get());
                    }
                }
                applyPlainMakerTransfers(ident->name);
                applyBoundStoreTransfers(assign->value.get(),
                                      ident->name);
                state.storageState = StorageState::Initialized;
                if (!writeThroughCarrier) {
                    state.isStaticBorrow = isStaticBorrowExpr(assign->value.get());
                    // The slot now holds the assigned literal:
                    // its Fn category follows the value, not
                    // the declaration. Without this a slot
                    // declared with a move literal and rebound
                    // to a borrow literal stayed Owned, so a
                    // call-only use consumed it and the loop
                    // back edge reported possibly-moved instead
                    // of letting the escape gate judge the
                    // borrow literal (and the reverse rebind
                    // stayed View, so a stored move literal was
                    // never consumed).
                    if (assign->op == "=") {
                        copyFnCategories(state.type.mut(), assignedValueType);
                    }
                }
            }
            return;
        }

        const size_t closureFrameDepth = pendingClosureCaptureFrames.size();
        // Reserve the destination place across the value:
        // the store address (`bags[0].value = ...`, a field
        // of a `get_mut` temporary) is materialized before
        // the value exists, so mutating its owner in any
        // branch of the value (`bags.push(...)` reallocating
        // under the address, `pool.reset()` dropping the
        // payload the store then drops again) conflicts
        // exactly as the same mutation under a live carrier
        // does. A destination rooted at a carrier binding
        // (`cell.value = ...`, `view[0] = ...`) needs no
        // reservation: the carrier's own token already
        // guards the owner, and the last-use walker records
        // the target use after the value. The reservation
        // is two-phase (see BorrowToken::reservedPlace): a
        // shared transient read in the value and a disjoint
        // field mutation stay legal.
        std::optional<BorrowToken> placeGuard;
        // Compound assignment is two-phase by contract
        // (`growing[0] += grow(ref mut growing)` reloads
        // the element after the value), so only a plain
        // store reserves its destination place.
        if (assign->value && assign->op == "=") {
            if (const auto targetPath =
                    resolveBorrowPath(assign->target.get());
                targetPath.has_value() &&
                !targetPath->rootBindingIdentity.empty()) {
                const auto rootIt =
                    varStates.find(targetPath->rootName);
                if (rootIt != varStates.end() &&
                    rootIt->second.bindingIdentity ==
                        targetPath->rootBindingIdentity &&
                    !rootIt->second.type->isView() &&
                    !isBorrowCarrierType(rootIt->second.type)) {
                    BorrowToken guard = *targetPath;
                    guard.viewKind = "ref mut";
                    guard.reservedPlace = true;
                    guard.borrowId = nextBorrowId++;
                    guard.carrierBindingKey =
                        "$place-guard-" +
                        std::to_string(guard.borrowId);
                    guard.reborrowAncestorIds.clear();
                    // Pushed without the acquire conflict
                    // check: a view already live over the
                    // place is reported by the path-mutation
                    // check after the value, exactly as
                    // before; the reservation only adds the
                    // conflicts the value itself creates.
                    rootIt->second.activeBorrows.push_back(guard);
                    placeGuard = guard;
                }
            }
        }
        // A guarded sibling stored by assign into a
        // known-harmless place retargets its guard to
        // the container before the move is checked;
        // see markAssignSiblingTransfer. The place's
        // known-harmless proof ends with this store
        // either way: the new element is not the known
        // literal.
        markAssignSiblingTransfer(assign);
        // Self-store guards live before this store: a
        // whole-field replacement below drops the closures
        // they guard, so those guards end at the store
        // (the liveness proof cannot see a kill already
        // past when exit counts as a slot use, as it does
        // for a `ref mut` parameter root). Guards the
        // stored value itself adopts are new ids and stay.
        std::unordered_set<size_t> preStoreGuardIds;
        if (assign->op == "=") {
            for (const auto& [name, state] : varStates) {
                (void)name;
                for (const BorrowToken& active :
                     state.activeBorrows) {
                    if (active.selfGuard) {
                        preStoreGuardIds.insert(
                            active.borrowId);
                    }
                }
            }
        }
        if (assign->value) {
            checkExpr(assign->value.get(), typeOfExpr(assign->value.get()).isOwned());
        }
        {
            const Expr* root = assign->target.get();
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            root)) {
                    root = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<
                                   const IndexExpr*>(
                                   root)) {
                    root = index->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<
                                   const BorrowExpr*>(
                                   root)) {
                    root = borrow->target.get();
                } else {
                    break;
                }
            }
            if (const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root)) {
                // Only the assigned place (and places
                // overlapping it) lose their
                // known-harmless proof: a disjoint
                // field/element still holds its known
                // literal, so a second sibling assign
                // there stays exact. An unparseable
                // place drops the whole proof.
                std::vector<std::string> targetPath;
                bool pathKnown = true;
                {
                    std::vector<std::string> reversed;
                    const Expr* node = assign->target.get();
                    while (node && node != root) {
                        if (const auto* member =
                                dynamic_cast<
                                    const MemberExpr*>(
                                    node)) {
                            reversed.push_back(
                                member->member);
                            node = member->object.get();
                        } else if (const auto* index =
                                       dynamic_cast<
                                           const IndexExpr*>(
                                           node)) {
                            if (const auto* literal =
                                    dynamic_cast<
                                        const IntExpr*>(
                                        index->index
                                            .get())) {
                                reversed.push_back(
                                    "[" +
                                    literal->value +
                                    "]");
                            } else {
                                reversed.push_back("[]");
                            }
                            node = index->object.get();
                        } else if (const auto* borrow =
                                       dynamic_cast<
                                           const BorrowExpr*>(
                                           node)) {
                            node = borrow->target.get();
                        } else {
                            pathKnown = false;
                            break;
                        }
                    }
                    targetPath.assign(reversed.rbegin(),
                                      reversed.rend());
                }
                const auto eraseOverlapping =
                    [&](TrackedVar& state,
                        const std::string& prefix) {
                        if (!state.knownHarmlessPlaces
                                 .has_value()) {
                            return;
                        }
                        if (!pathKnown) {
                            state.knownHarmlessPlaces =
                                std::nullopt;
                            return;
                        }
                        std::vector<std::string> full;
                        for (size_t i = 0;
                             i < prefix.size();) {
                            if (prefix[i] == '.') {
                                ++i;
                                continue;
                            }
                            if (prefix.compare(i, 2,
                                               "[]") ==
                                0) {
                                full.push_back("[]");
                                i += 2;
                                continue;
                            }
                            size_t j = i;
                            while (j < prefix.size() &&
                                   prefix[j] != '.' &&
                                   prefix[j] != '[') {
                                ++j;
                            }
                            full.push_back(
                                prefix.substr(i, j - i));
                            i = j;
                        }
                        full.insert(full.end(),
                                    targetPath.begin(),
                                    targetPath.end());
                        auto& places =
                            state.knownHarmlessPlaces
                                .mut();
                        for (auto it = places.begin();
                             it != places.end();) {
                            const auto& place = *it;
                            const size_t shared =
                                std::min(place.size(),
                                         full.size());
                            bool overlap = true;
                            for (size_t i = 0;
                                 i < shared; ++i) {
                                // `[]` is the
                                // every-element place: it
                                // overlaps a literal-index
                                // assign and is ended by
                                // it, while a disjoint
                                // literal index survives.
                                const bool wildcard =
                                    (place[i] == "[]" ||
                                     full[i] == "[]") &&
                                    place[i].size() >= 2 &&
                                    full[i].size() >= 2 &&
                                    place[i].front() == '[' &&
                                    full[i].front() == '[';
                                if (place[i] != full[i] &&
                                    !wildcard) {
                                    overlap = false;
                                }
                            }
                            if (overlap) {
                                it = places.erase(it);
                            } else {
                                ++it;
                            }
                        }
                    };
                for (const auto& [key, name, placePath] :
                     successorUltimatePlaces(rootIdent)) {
                    (void)key;
                    const auto it = varStates.find(name);
                    if (it != varStates.end()) {
                        eraseOverlapping(it->second,
                                         placePath);
                    }
                }
                const auto it =
                    varStates.find(rootIdent->name);
                if (it != varStates.end()) {
                    eraseOverlapping(it->second, "");
                    // The assigned value's own known
                    // places land at the assigned place:
                    // `makers[0] = vec[move || false]`
                    // then `makers[0] = vec[m]` proves
                    // the second old value harmless
                    // exactly as the literal-initialized
                    // form does. Only an exact place
                    // (no every-element step) records:
                    // an unnamed index names no single
                    // element. Places are positive proof
                    // only, so recording them into a
                    // previously unknown set claims
                    // nothing about any other place.
                    if (assign->op == "=" && assign->value &&
                        pathKnown &&
                        std::find(targetPath.begin(),
                                  targetPath.end(),
                                  "[]") ==
                            targetPath.end() &&
                        !it->second.type->isView() &&
                        !isBorrowCarrierType(
                            it->second.type)) {
                        std::set<std::vector<std::string>>
                            valuePlaces;
                        if (const auto* valueIdent =
                                dynamic_cast<
                                    const IdentExpr*>(
                                    assign->value.get())) {
                            const auto valueIt =
                                varStates.find(
                                    valueIdent->name);
                            if (valueIt !=
                                    varStates.end() &&
                                valueIt->second
                                    .knownHarmlessPlaces
                                    .has_value()) {
                                valuePlaces =
                                    *valueIt->second
                                         .knownHarmlessPlaces;
                            }
                        } else if (const auto places =
                                       knownHarmlessPlacesOf(
                                           assign->value
                                               .get());
                                   places.has_value()) {
                            valuePlaces = *places;
                        }
                        if (!valuePlaces.empty()) {
                            if (!it->second
                                     .knownHarmlessPlaces
                                     .has_value()) {
                                it->second
                                    .knownHarmlessPlaces =
                                    std::set<std::vector<
                                        std::string>>{};
                            }
                            auto& places =
                                it->second
                                    .knownHarmlessPlaces
                                    .mut();
                            for (const auto& valuePlace :
                                 valuePlaces) {
                                std::vector<std::string>
                                    landed = targetPath;
                                landed.insert(
                                    landed.end(),
                                    valuePlace.begin(),
                                    valuePlace.end());
                                places.insert(
                                    std::move(landed));
                            }
                        }
                    }
                }
            }
        }
        if (placeGuard.has_value()) {
            const auto rootIt = varStates.find(placeGuard->rootName);
            if (rootIt != varStates.end()) {
                auto& borrows = rootIt->second.activeBorrows;
                borrows.eraseIf([&](const BorrowToken& active) {
                            return active.borrowId ==
                                placeGuard->borrowId;
                        });
            }
        }
        if (!pathReachable) {
            return;
        }
        if (assign->value &&
            typeContainsFnDeep(typeOfExpr(assign->value.get()))) {
            // Storing a value that holds a borrow-capture
            // closure into a field or element of an outer
            // binding is the same escape as assigning it to
            // that binding: adopt the capture guard on the
            // root carrier and scope-check it there. (A direct
            // closure store is already rejected by sema; a
            // container payload is the route that slipped.)
            const Expr* root = assign->target.get();
            std::string placePath;
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(root)) {
                    placePath = "." + member->member + placePath;
                    root = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(root)) {
                    placePath = "[]" + placePath;
                    root = index->object.get();
                } else {
                    break;
                }
            }
            if (const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(root)) {
                const auto rootIt = varStates.find(rootIdent->name);
                if (rootIt != varStates.end() &&
                    !rootIt->second.backendBindingKey.empty()) {
                    // A store through a `ref mut` alias
                    // (`r[0] = f`, `r.f = f`) guards the
                    // ultimate owned root(s), not the
                    // alias, exactly as the direct place
                    // store guards its root.
                    auto targets =
                        successorUltimatePlaces(rootIdent);
                    if (targets.empty()) {
                        targets.emplace_back(
                            rootIt->second.backendBindingKey,
                            rootIdent->name, std::string{});
                    }
                    for (const auto& [targetKey, targetName,
                                      targetPlace] :
                         targets) {
                        // The stored closure's claim summary
                        // travels to the place, so calling
                        // `holder.f()` stamps the root exactly
                        // as calling the maker result did.
                        // Through a carrier (`row[0] = f`
                        // from `get_mut`) the place is the
                        // carrier's place in the ultimate
                        // container plus the store path.
                        const std::string totalPath =
                            targetPlace + placePath;
                        recordClaimSummary(
                            targetKey + "|" + totalPath, {},
                            claimSummaryOf(assign->value.get()));
                        // The root binding's own summary
                        // carries the place claim too, so
                        // copying the holder onward keeps it.
                        recordClaimSummary(
                            targetKey, targetName,
                            prefixedClaimSummary(
                                claimSummaryOf(
                                    assign->value.get()),
                                totalPath));
                        const auto beforeIds =
                            carrierTokenIds(targetKey);
                        duplicateClosureCaptureTokens(
                            assign->value.get(), targetKey);
                        if (!dynamic_cast<IdentExpr*>(
                                assign->value.get())) {
                            acquireCarrierCandidateTokens(
                                assign->value.get(),
                                typeOfExpr(assign->value.get()),
                                targetKey, assign, 0, false);
                        }
                        tagPendingClosureCaptures(
                            targetKey, closureFrameDepth);
                        {
                            std::vector<std::string> slot;
                            bool slotKnown = true;
                            for (size_t i = 0;
                                 i < totalPath.size();) {
                                if (totalPath.compare(
                                        i, 2, "[]") == 0) {
                                    slot.push_back("[]");
                                    i += 2;
                                } else if (totalPath[i] ==
                                           '.') {
                                    size_t j = i + 1;
                                    while (
                                        j < totalPath.size() &&
                                        totalPath[j] != '.' &&
                                        totalPath[j] != '[') {
                                        ++j;
                                    }
                                    slot.push_back(
                                        totalPath.substr(
                                            i + 1,
                                            j - i - 1));
                                    i = j;
                                } else {
                                    slotKnown = false;
                                    break;
                                }
                            }
                            if (slotKnown) {
                                tagSelfGuardSlot(
                                    targetName, targetKey,
                                    slot, beforeIds);
                            }
                        }
                        const auto targetIt =
                            varStates.find(targetName);
                        if (targetIt != varStates.end()) {
                            if (const auto rootPosition =
                                    findBindingPosition(
                                        targetIt->second
                                            .bindingIdentity)) {
                                checkClosureCarrierScope(
                                    assign, targetKey,
                                    rootPosition->first,
                                    targetName,
                                    targetIt->second
                                        .isParameter);
                            }
                        }
                    }
                }
            }
        }

        if (assign->op == "=" &&
            !preStoreGuardIds.empty()) {
            // Whole-field replacement kill (see
            // preStoreGuardIds): erase pre-existing
            // self-store guards whose slot sits under the
            // replaced member-only path. An index target
            // replaces one element; sibling elements may
            // still hold the guarded closure, so it kills
            // nothing. A conditional replacement erases
            // only on its branch state; the join unions
            // the other branch's guard back.
            std::vector<std::string> path;
            const Expr* place = assign->target.get();
            while (const auto* member =
                       dynamic_cast<const MemberExpr*>(
                           place)) {
                path.insert(path.begin(), member->member);
                place = member->object.get();
            }
            if (const auto* root =
                    dynamic_cast<const IdentExpr*>(place);
                root && !path.empty()) {
                const auto rootIt =
                    varStates.find(root->name);
                if (rootIt != varStates.end()) {
                    rootIt->second.activeBorrows.eraseIf(
                        [&](const BorrowToken& active) {
                            if (!active.selfGuard ||
                                !preStoreGuardIds.count(
                                    active.borrowId) ||
                                !active.carrierAccessPath
                                     .has_value() ||
                                active.carrierAccessPath
                                        ->size() <
                                    path.size()) {
                                return false;
                            }
                            return std::equal(
                                path.begin(), path.end(),
                                active.carrierAccessPath
                                    ->begin());
                        });
                }
            }
        }

        // Path mutation conflicts with every active borrow of the target
        // except the exact carrier authorizing it: a `ref mut` view, or a
        // Span derived from one (its token kind is "ref mut" and its ancestor
        // borrows are suspended while it is the unique mutable view). A
        // Span from a shared `ref` authorizes nothing, so mutating through
        // it still conflicts with its own shared borrow.
        //
        // A store through a Span additionally needs proven mutable
        // provenance, not merely the absence of a conflicting borrow:
        // a plain `Span[T]` parameter may come from a shared borrow,
        // and copying it into a `var` moves the parameter binding, so
        // no active borrow remains to conflict with. Only a Span from
        // `ref mut`, a `ref mut Span`, or a copy of either may store.
        const auto checkPathMutation = [&](Expr* objectExpr, Expr* targetExpr) {
            const ResolvedType objectType = typeOfExpr(objectExpr);
            const auto objectPath = resolveBorrowPath(objectExpr);
            const auto targetPath = resolveBorrowPath(targetExpr);

            // The Span this store crosses, if any: the object itself
            // for `span[i] = ...`, or an inner object for a field
            // store through an element.
            Expr* spanExpr = nullptr;
            for (Expr* node = objectExpr; node;) {
                if (typeOfExpr(node).name == "Span") {
                    spanExpr = node;
                    break;
                }
                if (auto* indexNode = dynamic_cast<IndexExpr*>(node)) {
                    node = indexNode->object.get();
                } else if (auto* memberNode = dynamic_cast<MemberExpr*>(node)) {
                    node = memberNode->object.get();
                } else if (auto* borrowNode = dynamic_cast<BorrowExpr*>(node)) {
                    node = borrowNode->target.get();
                } else {
                    break;
                }
            }
            std::optional<BorrowToken> spanPath;
            bool spanProvenMutable = false;
            if (spanExpr) {
                const ResolvedType spanType = typeOfExpr(spanExpr);
                spanPath = resolveBorrowPath(spanExpr);
                spanProvenMutable =
                    (spanType.isView() && spanType.viewKind == "ref mut") ||
                    (spanPath.has_value() && spanPath->viewKind == "ref mut") ||
                    exprProvenWritableSpan(spanExpr);
                if (!spanProvenMutable &&
                    (dynamic_cast<CallExpr*>(spanExpr) ||
                     dynamic_cast<IdentExpr*>(spanExpr) ||
                     dynamic_cast<BorrowExpr*>(spanExpr))) {
                    if (const auto source = resolveSpanReborrowSource(spanExpr)) {
                        spanProvenMutable = source->viewKind == "ref mut";
                    }
                }
            }
            const auto reportUnprovenSpanStore = [&]() {
                if (spanExpr && !spanProvenMutable) {
                    reportError(
                        assign,
                        "Cannot mutate through this `Span` borrow because it is not proven to be the unique mutable view. Hint: create the Span from a `ref mut` owner, or take the parameter as `ref mut Span[T]`; a plain `Span[T]` parameter may come from a shared borrow.");
                }
            };

            if (!targetPath.has_value()) {
                reportUnprovenSpanStore();
                return;
            }
            const auto it = varStates.find(targetPath->rootName);
            if (it == varStates.end() || !isBorrowRootType(it->second.type)) {
                reportUnprovenSpanStore();
                return;
            }
            BorrowToken mutationTarget = *targetPath;
            mutationTarget.viewKind = "ref mut";

            const bool authorizedCarrier = spanProvenMutable ||
                (objectPath.has_value() && objectType.isView() &&
                 objectType.viewKind == "ref mut");
            std::vector<size_t> exemptBorrowIds;
            std::optional<BorrowToken> authorizingBorrow;
            if (authorizedCarrier) {
                const auto addExempt = [&](const std::optional<BorrowToken>& path) {
                    if (!path.has_value()) {
                        return;
                    }
                    if (path->borrowId != 0) {
                        exemptBorrowIds.push_back(path->borrowId);
                    }
                    exemptBorrowIds.insert(
                        exemptBorrowIds.end(),
                        path->reborrowAncestorIds.begin(),
                        path->reborrowAncestorIds.end());
                };
                addExempt(objectPath);
                addExempt(spanPath);
                for (const auto& active : it->second.activeBorrows) {
                    if (active.viewKind != "ref mut") {
                        continue;
                    }
                    if ((objectPath.has_value() && borrowPathIsPrefix(active, *objectPath)) ||
                        (spanPath.has_value() && borrowPathIsPrefix(active, *spanPath))) {
                        authorizingBorrow = active;
                        break;
                    }
                }
            }

            // Tokens tagged with the Span carrier itself are
            // its provenance set (the authorizing borrow and
            // the capture guards it adopted from its source
            // carrier, e.g. a writable `Span[fn]` adopting
            // `r: ref mut Vec[fn]`'s tokens): storing through
            // the proven mutable Span is exactly what they
            // authorize, and replacing an element ends the
            // old element closure whose guard they carry. A
            // guard tagged with any other binding (a closure
            // capturing the owner or the Span) still
            // conflicts below.
            // The same authorization covers a store
            // through a `ref mut` carrier that is not a
            // Span (`fs[0] = ...` through an alias to an
            // fn-carrying field, `row[0] = ...` through
            // a Map `get_mut` payload): its capture
            // guard names the whole owner, and writing
            // through the carrier is the use that guard
            // protects against other mutation.
            std::string spanCarrierKey;
            if (authorizedCarrier && (spanExpr || objectExpr)) {
                const Expr* root = spanExpr ? spanExpr : objectExpr;
                while (root) {
                    if (const auto* memberNode =
                            dynamic_cast<const MemberExpr*>(root)) {
                        root = memberNode->object.get();
                    } else if (const auto* indexNode =
                                   dynamic_cast<const IndexExpr*>(root)) {
                        root = indexNode->object.get();
                    } else {
                        break;
                    }
                }
                if (const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(root)) {
                    const auto rootIt = varStates.find(rootIdent->name);
                    if (rootIt != varStates.end()) {
                        spanCarrierKey =
                            rootIt->second.backendBindingKey;
                    }
                }
            }
            bool reported = false;
            bool authorizingSkipped = false;
            for (const auto& active : it->second.activeBorrows) {
                if (active.borrowId != 0 &&
                    std::find(exemptBorrowIds.begin(), exemptBorrowIds.end(), active.borrowId) !=
                        exemptBorrowIds.end()) {
                    continue;
                }
                // The assign store itself is exempt from
                // exactly the guard it retargeted to the
                // container (see
                // siblingStoreGuardExemptions); a later
                // change of the container still
                // conflicts.
                if (siblingStoreGuardExemptions.count(
                        {assign, active.borrowId})) {
                    continue;
                }
                // The guard clone adopting this store's
                // value created on the root after the
                // harmless place was marked (a second
                // sibling assign to a disjoint field):
                // it guards the element this store just
                // placed, so this store cannot stale it.
                // Pre-existing guards keep their exact
                // per-id exemption above; a guard from
                // any other store is pre-existing here
                // or was never marked harmless.
                if (active.storedElementGuard) {
                    const auto harmless =
                        harmlessAssignPreexistingGuards
                            .find(assign);
                    if (harmless !=
                            harmlessAssignPreexistingGuards
                                .end() &&
                        !harmless->second.count(
                            active.borrowId)) {
                        continue;
                    }
                }
                if (!spanCarrierKey.empty() &&
                    active.carrierBindingKey == spanCarrierKey &&
                    borrowPathIsPrefix(active, mutationTarget)) {
                    // A self-store guard tagged with the
                    // root itself (`self.fs.push(make(ref
                    // self.xs))`, carrier = the parameter
                    // root) is not the carrier authorizing
                    // this store: mutating the guarded
                    // sibling (`self.xs[0] = 99`, `self.xs
                    // = vec[99]`) stales the stored closure
                    // exactly as growing it does. Only a
                    // store into the guard's own slot (the
                    // whole-field replacement that kills
                    // it) is authorized (integrasi47
                    // audit).
                    const bool selfGuardSibling =
                        active.selfGuard &&
                        active.carrierAccessPath.has_value() &&
                        [&] {
                            const auto& slot =
                                *active.carrierAccessPath;
                            const auto& target =
                                mutationTarget.accessPath;
                            const size_t common = std::min(
                                slot.size(), target.size());
                            for (size_t i = 0; i < common;
                                 ++i) {
                                if (slot[i] != target[i]) {
                                    return true;
                                }
                            }
                            return false;
                        }();
                    if (!selfGuardSibling) {
                        continue;
                    }
                }
                // The source carrier's own capture guard
                // (`row` from Map `get_mut`, an fn-field
                // alias) names the whole owner and is
                // tagged with the source binding, whose
                // lexical token this store's Span/carrier
                // reborrows (its id is exempt above):
                // storing through the derived writable
                // view is the use that guard protects
                // against other mutation, exactly as the
                // clone tagged with the Span carrier is.
                if (authorizedCarrier &&
                    active.viewKind == "ref" &&
                    !active.carrierBindingKey.empty() &&
                    borrowPathIsPrefix(active, mutationTarget)) {
                    bool sourceFamily = false;
                    for (const auto& [name, state] : varStates) {
                        (void)name;
                        if (state.backendBindingKey ==
                                active.carrierBindingKey &&
                            state.lexicalBorrow.has_value() &&
                            std::find(exemptBorrowIds.begin(),
                                      exemptBorrowIds.end(),
                                      state.lexicalBorrow
                                          ->borrowId) !=
                                exemptBorrowIds.end()) {
                            sourceFamily = true;
                        }
                    }
                    if (sourceFamily) {
                        continue;
                    }
                }
                if (authorizingBorrow.has_value() && !authorizingSkipped &&
                    active == *authorizingBorrow) {
                    authorizingSkipped = true;
                    continue;
                }
                if (borrowTokensConflict(active, mutationTarget)) {
                    reportError(assign, pathConflictMessage(formatBorrowTarget(mutationTarget), active));
                    reported = true;
                    break;
                }
            }
            if (!reported) {
                reportUnprovenSpanStore();
            }
        };

        if (auto* member = dynamic_cast<MemberExpr*>(assign->target.get())) {
            if (assign->op == "=") {
                checkExpr(member->object.get(), false);
            }
            checkPathMutation(member->object.get(), assign->target.get());
        } else if (auto* index = dynamic_cast<IndexExpr*>(assign->target.get())) {
            checkPathMutation(index->object.get(), index);
        }
        return;
    }
    if (auto* returnStmt = dynamic_cast<ReturnStmt*>(stmt)) {
        if (returnStmt->value) {
            const size_t closureFrameDepth =
                pendingClosureCaptureFrames.size();
            markSelfGuardedTransfer(returnStmt->value.get());
            ++fnExtractionTransferDepth;
            checkExpr(returnStmt->value.get(), typeOfExpr(returnStmt->value.get()).isOwned());
            --fnExtractionTransferDepth;
            if (!pathReachable) {
                return;
            }
            checkReturnClosureEscape(
                returnStmt, returnStmt->value.get(), closureFrameDepth);
        }
        for (const auto& drop : collectUnwindDrops(std::nullopt)) {
            recordDropBeforeStmt(returnStmt, drop.name, drop.type, drop.bindingKey, drop.conditional);
        }
        pathReachable = false;
        return;
    }

    if (auto* exprStmt = dynamic_cast<ExprStmt*>(stmt)) {
        if (exprStmt->expr) {
            checkExpr(exprStmt->expr.get(), false);
        }
        return;
    }

    if (auto* ifStmt = dynamic_cast<IfStmt*>(stmt)) {
        checkExpr(ifStmt->condition.get(), false);

        const auto literalCondition =
            literalBoolCondition(ifStmt->condition.get());
        // Non-const: the fused pass below rewrites each
    // entry to its after-loop value and moves the map
    // into the after state, instead of building a
    // second map with a node allocation and a key copy
    // per binding per nesting level.
    auto baseline = varStates;
        const bool baselineReachable = pathReachable;
        pathReachable = baselineReachable;
        if (literalCondition == std::optional<bool>(false)) {
            ++deadBranchDepth;
        }
        enterScope(ifStmt->thenBlock.get(), ScopeKind::Normal);
        for (auto& stmtInBlock : ifStmt->thenBlock->statements) {
            checkStmt(stmtInBlock.get());
        }
        exitScope();
        if (literalCondition == std::optional<bool>(false)) {
            --deadBranchDepth;
        }
        const auto thenState = retainExistingStates(baseline, varStates);
        const bool thenReachable = pathReachable;

        std::unordered_map<std::string, TrackedVar> elseState = baseline;
        bool elseReachable = baselineReachable;
        if (ifStmt->elseBlock) {
            varStates = baseline;
            pathReachable = baselineReachable;
            if (literalCondition == std::optional<bool>(true)) {
                ++deadBranchDepth;
            }
            enterScope(ifStmt->elseBlock.get(), ScopeKind::Normal);
            for (auto& stmtInBlock : ifStmt->elseBlock->statements) {
                checkStmt(stmtInBlock.get());
            }
            exitScope();
            if (literalCondition == std::optional<bool>(true)) {
                --deadBranchDepth;
            }
            elseState = retainExistingStates(baseline, varStates);
            elseReachable = pathReachable;
        }

        // A literal condition decides which branch can run, so
        // only that branch's state flows past the `if`: with
        // `if true { x = 1 }`, `x` is definitely assigned after
        // it. Both branches are still checked above, so errors
        // inside the dead branch are not hidden; the dead-code
        // pass already warns that it can never run.
        const auto literal = literalBoolCondition(ifStmt->condition.get());
        const bool thenFlows = thenReachable && literal != std::optional<bool>(false);
        const bool elseFlows = elseReachable && literal != std::optional<bool>(true);
        if (thenFlows && elseFlows) {
            auto merged = baseline;
            for (auto& [name, state] : merged) {
                state = thenState.at(name);
                mergeTrackedState(state, elseState.at(name));
            }
            varStates = std::move(merged);
        } else if (thenFlows) {
            varStates = thenState;
        } else if (elseFlows) {
            varStates = elseState;
        } else {
            varStates = baseline;
        }
        pathReachable = thenFlows || elseFlows;
        return;
    }

    if (auto* loop = dynamic_cast<LoopStmt*>(stmt)) {
        const auto literal = loop->condition
            ? literalBoolCondition(loop->condition.get())
            : std::optional<bool>(true);
        const LoopEntry entry = !literal.has_value()
            ? LoopEntry::MaySkipBody
            : (*literal ? LoopEntry::StopOnlyExit : LoopEntry::NeverEnter);
        checkRepeatedBody([&]() {
            if (loop->condition) {
                checkExpr(loop->condition.get(), false);
            }
            if (entry == LoopEntry::NeverEnter) {
                ++deadBranchDepth;
            }
            enterScope(loop->body.get(), ScopeKind::LoopBoundary);
            for (auto& stmtInBlock : loop->body->statements) {
                checkStmt(stmtInBlock.get());
            }
            exitScope();
            if (entry == LoopEntry::NeverEnter) {
                --deadBranchDepth;
            }
        }, entry);
        return;
    }

    if (auto* scan = dynamic_cast<ScanStmt*>(stmt)) {
        const size_t scanClosureFrameDepth =
            pendingClosureCaptureFrames.size();
        checkExpr(scan->iterable.get(), false);

        const auto itemTypeIt = semantic->result().scanItemTypes.find(scan);
        const ResolvedType itemType = itemTypeIt != semantic->result().scanItemTypes.end()
            ? itemTypeIt->second
            : makeUnknownType();
        const auto indexTypeIt = semantic->result().scanIndexTypes.find(scan);
        const ResolvedType indexType = indexTypeIt != semantic->result().scanIndexTypes.end()
            ? indexTypeIt->second
            : makeUnknownType();

        // Scanning a Vec, Array, Span, Set, Map, or Queue hands
        // out a ref to each element/entry for the whole body
        // (Set/Queue item `ref T`, Map entry `ref (K, V)`), and
        // scanning a Str walks the
        // owner's byte buffer, so the owner behind the iterable is
        // borrowed (ref) until the scan ends: reassigning, moving,
        // or mutating it mid-scan (push/pop/replace, an index
        // store, replacing a String) would free or rewrite the
        // storage under the scan. The view kind does not matter:
        // an inline `ref names`, `ref holder.values`,
        // `numbers.span()`, or `text.as_str()` creates no lexical
        // borrow binding, so without this token nothing stops
        // mutation of the owner itself (sema only rejects mutation
        // *through* a shared view). A `ref mut` view is included
        // because mutation through the view itself is a reborrow
        // nested under the view's own borrow, so only this token
        // stops it. A Str over a literal or a temporary owner
        // resolves to no borrow path and needs no token: the
        // temporary lives for the whole scan.
        const ResolvedType iterableType = typeOfExpr(scan->iterable.get());
        std::optional<BorrowToken> scanBorrow;
        const bool scanBorrowsOwner =
            iterableType.name == "Vec" || iterableType.name == "Array" ||
            iterableType.name == "Span" || iterableType.name == "Str" ||
            iterableType.name == "Set" || iterableType.name == "Map" ||
            iterableType.name == "Queue";
        if (scanBorrowsOwner) {
            if (auto token = resolveBorrowPath(scan->iterable.get())) {
                // On a view binding resolveBorrowPath returns the
                // binding's lexical token. The scan borrow is nested
                // under it, so a read-only scan of the view does not
                // conflict with the view itself, but it is a distinct
                // borrow: keeping the lexical id would let a mutating
                // receiver reborrow exempt itself from the scan token.
                if (token->borrowId != 0 &&
                    std::find(token->reborrowAncestorIds.begin(),
                              token->reborrowAncestorIds.end(),
                              token->borrowId) == token->reborrowAncestorIds.end()) {
                    token->reborrowAncestorIds.push_back(token->borrowId);
                }
                token->viewKind = "ref";
                token->borrowId = nextBorrowId++;
                token->carrierBindingKey.clear();
                scanBorrow = token;
            }
        }
        // Release by exact borrow id, not token equality: an outer
        // scan of the same owner holds an equal token, and the
        // stop/skip edge states merged by checkRepeatedBody can
        // carry this token past the end of the scan.
        const auto releaseScanBorrow = [&]() {
            if (!scanBorrow.has_value()) {
                return;
            }
            const auto it = varStates.find(scanBorrow->rootName);
            if (it == varStates.end() ||
                it->second.bindingIdentity != scanBorrow->rootBindingIdentity) {
                return;
            }
            it->second.activeBorrows.eraseLastIf(
                [&](const BorrowToken& active) {
                    return active.borrowId == scanBorrow->borrowId;
                });
        };

        // A closure literal inside the iterable (a
        // `Vec[fn]` literal holding a capture, an immediate
        // call returning the iterable carrier) guards its
        // owner for the whole scan and no longer: tag its
        // capture clone with a synthetic scan key and
        // release it when the scan ends.
        const std::string scanCarrierKey =
            "$scan-iterable-" + std::to_string(nextBorrowId);
        tagPendingClosureCaptures(scanCarrierKey,
                                  scanClosureFrameDepth);
        checkRepeatedBody([&]() {
            if (scanBorrow.has_value()) {
                acquireBorrowToken(*scanBorrow, scan->iterable.get());
            }
            enterScope(scan->body.get(), ScopeKind::LoopBoundary);
            TrackedVar itemState{itemType, false, StorageState::Initialized, {}, std::nullopt};
            itemState.backendBindingKey = scan->itemBindingKey;
            defineTrackedVar(scan->itemName, itemState);
            if (typeContainsFnDeep(itemType)) {
                // The item's claim summary is the iterable's
                // element summary (a Map entry's value sits
                // at `.1`): calling the item twice while
                // both claims live is CAT0202, as calling a
                // directly bound maker twice is.
                FnClaimSummary itemSummary = claimSummaryAtPath(
                    claimSummaryOf(scan->iterable.get()), "[]");
                if (iterableType.name == "Map") {
                    itemSummary =
                        prefixedClaimSummary(itemSummary, ".1");
                }
                recordClaimSummary(scan->itemBindingKey,
                                   scan->itemName,
                                   itemSummary);
                // The item holds a closure (or a container of
                // one) copied out of the iterable: clone the
                // iterable carrier's capture guard onto the
                // item binding, like a pick payload, so storing
                // or assigning the item onward clones the guard
                // again instead of laundering it, and the
                // iterable's own guard may release at its last
                // use (the scan) once the item clone ends.
                duplicateClosureCaptureTokens(
                    scan->iterable.get(), scan->itemBindingKey);
            }
            if (!scan->indexName.empty()) {
                TrackedVar indexState{indexType, false, StorageState::Initialized, {}, std::nullopt};
                indexState.backendBindingKey = scan->indexBindingKey;
                defineTrackedVar(scan->indexName, indexState);
            }
            for (auto& stmtInBlock : scan->body->statements) {
                checkStmt(stmtInBlock.get());
            }
            exitScope();
            releaseScanBorrow();
        }, iterableType.name == "Array" ||
                   scanIterableLiteralMustEnter(scan->iterable.get())
               ? LoopEntry::BodyEdgesExit
               : LoopEntry::MaySkipBody);
        // The merged stop/skip edges may still carry the scan token;
        // the item ref is gone once the scan ends either way.
        releaseScanBorrow();
        releaseClosureCaptureTokens(scanCarrierKey);
        if (typeContainsFnDeep(itemType)) {
            // Stop/skip edge states merged past the scan can
            // still carry the item clone; the item binding is
            // gone here. A value stored onward from the item
            // cloned the guard under its own key, so this
            // release cannot unguard it.
            releaseClosureCaptureTokens(scan->itemBindingKey);
        }
        return;
    }

    if (auto* scoped = dynamic_cast<ScopeStmt*>(stmt)) {
        enterScope(scoped->body.get(), ScopeKind::Normal);
        for (auto& stmtInBlock : scoped->body->statements) {
            checkStmt(stmtInBlock.get());
        }
        exitScope();
        return;
    }

    if (auto* pick = dynamic_cast<PickStmt*>(stmt)) {
        const size_t pickClosureFrameDepth =
            pendingClosureCaptureFrames.size();
        const auto savedPickStoredGuards =
            pendingPickStoredGuards;
        pendingPickStoredGuards.clear();
        checkExpr(pick->value.get(), false);

        const ResolvedType pickedType = typeOfExpr(pick->value.get());
        if (pickedType.name == "Tuple" && std::any_of(pick->branches.begin(), pick->branches.end(), [](const PickBranch& branch) {
                return static_cast<bool>(branch.tuplePattern);
            })) {
            consumePatternSource(pick->value.get());
        }
        const ChoiceInfo* choiceInfo = pickedType.isUnknown() ? nullptr : semantic->lookupChoiceForType(pickedType);
        // Pre-pick scrutinee state, restored at the start of
        // every branch whose variant carries no owned payload:
        // that branch never moved the holder, so only the
        // consuming branches decide whether it is moved or
        // written back at the join.
        std::optional<std::pair<std::string, TrackedVar>>
            prePickScrutinee;
        if (choiceInfo) {
            std::unordered_set<std::string> visiting;
            const bool hasOwnedPayload = pickTypeContainsOwned(pickedType, visiting);
            if (hasOwnedPayload && !pickedType.isView()) {
                // A borrowed scrutinee binds owned payloads as
                // read-only `ref payload` views (sema assigns the
                // binding type, registerPickPatternBindings
                // mirrors it, and the guard borrows below keep
                // the owner unmutated while a binding is live),
                // so nothing moves out and nothing is dropped
                // twice. Only an owned scrutinee is consumed.
                if (!dynamic_cast<IdentExpr*>(pick->value.get())) {
                    reportError(
                        pick->value.get(),
                        "Cannot pick an owned choice payload from a temporary or projected value. Hint: move the choice into a local variable first.");
                } else {
                    if (auto* ident =
                            dynamic_cast<IdentExpr*>(pick->value.get())) {
                        const auto it = varStates.find(ident->name);
                        if (it != varStates.end() &&
                            !it->second.isClosureCapture &&
                            isDefinitelyInitialized(
                                it->second.storageState)) {
                            prePickScrutinee =
                                std::make_pair(ident->name, it->second);
                        }
                    }
                    consumePatternSource(pick->value.get());
                }
            }
        }
        // A picked borrow carrier (try_get's Result[ref T,
        // ArenaError]) keeps its owners borrowed for the whole
        // pick: the branch binding is that borrow. A named
        // carrier binding already holds its tagged tokens; a
        // temporary (a merge of two owners, an unproven call
        // with two borrow inputs) acquires one token per
        // candidate here, tagged with a synthetic scrutinee
        // key so the branch payload binding clones the whole
        // set and mutating any candidate inside a branch
        // conflicts at `check`.
        std::vector<BorrowToken> pickBorrows;
        std::optional<BorrowToken> carrierBorrow;
        std::string scrutineeCarrierKey;
        if (isBorrowCarrierType(pickedType)) {
            if (auto* ident = dynamic_cast<IdentExpr*>(pick->value.get())) {
                const auto it = varStates.find(ident->name);
                if (it != varStates.end()) {
                    if (it->second.lexicalBorrow.has_value()) {
                        carrierBorrow =
                            *it->second.lexicalBorrow;
                    }
                    if (!carrierBorrow.has_value() &&
                        it->second.isParameter) {
                        // A parameter carrier has no lexical
                        // token; name it as the payload's
                        // provenance root so a closure
                        // capturing the payload carries the
                        // parameter's implicit provenance.
                        BorrowToken token;
                        token.rootName = ident->name;
                        token.viewKind = "ref";
                        token.rootBindingIdentity =
                            it->second.bindingIdentity;
                        token.carrierBindingKey =
                            ident->backendBindingKey;
                        carrierBorrow = token;
                    }
                }
                scrutineeCarrierKey = ident->backendBindingKey;
                if (pickBindsBorrowedPayload(pick->branches, pickedType)) {
                    // The payload binding borrows the owner's
                    // slot: guard the owner for the whole pick so
                    // mutating it -- including writing through a
                    // `ref mut` scrutinee itself -- conflicts
                    // while the binding is live. A non-ident
                    // scrutinee acquires the same guard through
                    // the carrier-candidate path below.
                    std::vector<BorrowToken> guards =
                        acquirePickGuardBorrows(
                            pick->value.get(), scrutineeCarrierKey,
                            carrierBorrow);
                    pickBorrows.insert(
                        pickBorrows.end(), guards.begin(), guards.end());
                }
            } else {
                scrutineeCarrierKey = "$pick-scrutinee-" +
                    std::to_string(nextBorrowId);
                // A proven single-candidate scrutinee keeps
                // the legacy resolved token exactly, including
                // a mutable Span proof (`try_span` on a
                // `ref mut` receiver) the candidate set does
                // not carry. A wider may-set or an unproven
                // call acquires every candidate.
                if (!carrierNeedsCandidateTokens(pick->value.get())) {
                    if (auto token = resolveBorrowToken(
                            pick->value.get(), pickedType)) {
                        token->borrowId = nextBorrowId++;
                        token->carrierBindingKey =
                            scrutineeCarrierKey;
                        if (acquireBorrowToken(
                                *token, pick->value.get())) {
                            pickBorrows.push_back(*token);
                        }
                    }
                } else {
                    pickBorrows = acquireCarrierCandidateTokens(
                        pick->value.get(), pickedType,
                        scrutineeCarrierKey, pick->value.get(),
                        scopeStack.empty() ? 0
                                           : scopeStack.size() - 1,
                        false);
                    if (pickBorrows.empty() &&
                        !borrowCandidateSet(pick->value.get())
                             .has_value()) {
                        if (auto token = resolveBorrowToken(
                                pick->value.get(), pickedType)) {
                            token->borrowId = nextBorrowId++;
                            token->carrierBindingKey =
                                scrutineeCarrierKey;
                            if (acquireBorrowToken(
                                    *token, pick->value.get())) {
                                pickBorrows.push_back(*token);
                            }
                        }
                    }
                }
                if (!pickBorrows.empty()) {
                    carrierBorrow = pickBorrows.front();
                }
            }
        }
        // A closure literal inside a temporary scrutinee
        // (an immediate call returning `Maybe[Str]`, a
        // `Maybe[fn]` literal) guards its owner for the
        // whole pick: tag its capture clone with the
        // scrutinee key so the payload binding clones the
        // whole guard set, and release the scrutinee's own
        // clone when the pick ends. A named scrutinee's
        // tokens belong to that binding and release at its
        // last use instead.
        const bool syntheticScrutinee =
            !scrutineeCarrierKey.empty() &&
            scrutineeCarrierKey.rfind("$pick-scrutinee-", 0) == 0;
        if (syntheticScrutinee) {
            tagPendingClosureCaptures(scrutineeCarrierKey,
                                      pickClosureFrameDepth);
        } else if (scrutineeCarrierKey.empty() &&
                   typeContainsFnDeep(pickedType)) {
            // A named Fn-deep scrutinee (`Maybe[fn]`) is not a
            // borrow carrier type, so the carrier branch above
            // never named its key: the payload binding cloned
            // a synthetic key with no tokens, and the
            // scrutinee's capture guard released at the pick
            // while the payload closure was still callable
            // (mutating its captured owner inside the branch
            // or after storing the payload outward passed).
            // Name the scrutinee binding itself so the
            // payload clones its guard; only a temporary
            // scrutinee takes the synthetic key.
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(pick->value.get())) {
                scrutineeCarrierKey = ident->backendBindingKey;
            } else {
                scrutineeCarrierKey = "$pick-scrutinee-" +
                    std::to_string(nextBorrowId);
                tagPendingClosureCaptures(scrutineeCarrierKey,
                                          pickClosureFrameDepth);
            }
        }
        // Non-const: the fused pass below rewrites each
    // entry to its after-loop value and moves the map
    // into the after state, instead of building a
    // second map with a node allocation and a key copy
    // per binding per nesting level.
    auto baseline = varStates;
        const bool baselineReachable = pathReachable;

        const std::function<bool(const PickPattern*, bool)> hasNestedPattern =
            [&](const PickPattern* pattern, bool topLevel) -> bool {
            if (!pattern) {
                return false;
            }
            if (!topLevel && pattern->kind == PickPatternKind::Variant) {
                return true;
            }
            for (const auto& element : pattern->elements) {
                if (pattern->kind == PickPatternKind::Variant &&
                    element->kind == PickPatternKind::Tuple) {
                    return true;
                }
                if (hasNestedPattern(element.get(), false)) {
                    return true;
                }
            }
            return false;
        };
        std::unordered_set<std::string> ownedVisiting;
        const bool pickUsesDecisionTree = std::any_of(
            pick->branches.begin(), pick->branches.end(), [&](const PickBranch& branch) {
                return hasNestedPattern(branch.pattern.get(), true) ||
                    (branch.pattern && branch.pattern->kind == PickPatternKind::Wildcard &&
                     !pickedType.isView() &&
                     pickTypeContainsOwned(pickedType, ownedVisiting));
            });
        std::optional<std::unordered_map<std::string, TrackedVar>> mergedState;
        for (size_t branchIndex = 0; branchIndex < pick->branches.size(); ++branchIndex) {
            const auto& branch = pick->branches[branchIndex];
            varStates = baseline;
            if (prePickScrutinee.has_value() &&
                !pickBranchConsumesScrutinee(
                    pick->branches, branchIndex, pickedType)) {
                varStates[prePickScrutinee->first] =
                    prePickScrutinee->second;
            }
            pathReachable = baselineReachable;
            enterScope(branch.body.get(), ScopeKind::Normal);


            if (branch.pattern &&
                !(branch.pattern->kind == PickPatternKind::Binding && branch.tag == "_")) {
                // A rewritten binding branch defines its name through
                // the inserted `val` in the body instead. Nested
                // patterns lower through the decision tree, which
                // drops discarded payload temporaries itself.
                const FnClaimSummary scrutineeSummary =
                    claimSummaryOf(pick->value.get());
                registerPickPatternBindings(
                    branch.pattern.get(), pickedType, 0,
                    !pickUsesDecisionTree,
                    carrierBorrow.has_value() ? &*carrierBorrow : nullptr,
                    scrutineeCarrierKey, pickedType.isView(),
                    &scrutineeSummary, {},
                    exprProvenWritableSpan(pick->value.get()));
            }

            for (auto& stmtInBlock : branch.body->statements) {
                checkStmt(stmtInBlock.get());
            }
            exitScope();

            const auto branchState = retainExistingStates(baseline, varStates);
            const bool branchReachable = pathReachable;
            if (!branchReachable) {
                continue;
            }
            if (!mergedState.has_value()) {
                mergedState = branchState;
            } else {
                for (auto& [name, state] : *mergedState) {
                    mergeTrackedState(state, branchState.at(name));
                }
            }
        }

        pathReachable = mergedState.has_value() || (pick->branches.empty() && baselineReachable);
        varStates = mergedState.has_value() ? std::move(*mergedState) : baseline;
        for (const BorrowToken& token : pickBorrows) {
            releaseBorrowTokenById(token);
        }
        if (!scrutineeCarrierKey.empty() &&
            scrutineeCarrierKey.rfind("$pick-scrutinee-", 0) == 0) {
            releaseClosureCaptureTokens(scrutineeCarrierKey);
        }
        pendingPickStoredGuards = savedPickStoredGuards;
        return;
    }

    if (auto* tryStmt = dynamic_cast<TryStmt*>(stmt)) {
        {
            const ResolvedType borrowedOutcome = typeOfExpr(tryStmt->expr.get());
            if (borrowedOutcome.isView() && borrowedOutcome.name == "Result" &&
                borrowedOutcome.params.size() == 2 &&
                (borrowedOutcome.params[0].isOwned() || borrowedOutcome.params[1].isOwned())) {
                reportError(
                    tryStmt->expr.get(),
                    "Cannot `try` an owned payload out of a borrowed `" + borrowedOutcome.describe() +
                        "` value because unwrapping would move data the owner still holds and both would be destroyed. Hint: `try` the owning value directly instead of a `ref` view, or handle the value where its owner lives.");
            }
        }
        const size_t tryClosureFrameDepth =
            pendingClosureCaptureFrames.size();
        checkExpr(tryStmt->expr.get(), true);
        if (!pathReachable) {
            return;
        }

        const ResolvedType outcomeType = typeOfExpr(tryStmt->expr.get());
        ResolvedType okType = makeUnknownType();
        ResolvedType failType = makeUnknownType();
        if (outcomeType.name == "Result" && outcomeType.params.size() == 2) {
            okType = outcomeType.params[0];
            failType = outcomeType.params[1];
        }

        if (semantic != nullptr) {
            const auto typeIt = semantic->result().tryBindingTypes.find(tryStmt);
            if (typeIt != semantic->result().tryBindingTypes.end()) {
                okType = typeIt->second;
            }
        }

        if (tryStmt->failBlock) {
            // Non-const: the fused pass below rewrites each
    // entry to its after-loop value and moves the map
    // into the after state, instead of building a
    // second map with a node allocation and a key copy
    // per binding per nesting level.
    auto baseline = varStates;
            const bool baselineReachable = pathReachable;
            pathReachable = baselineReachable;
            enterScope(tryStmt->failBlock.get(), ScopeKind::Normal);
            defineTrackedVar(
                tryStmt->failName,
                TrackedVar{failType, false, StorageState::Initialized, {}, std::nullopt, tryStmt->failBindingKey});
            for (auto& stmtInBlock : tryStmt->failBlock->statements) {
                checkStmt(stmtInBlock.get());
            }
            exitScope();
            varStates = baseline;
            pathReachable = baselineReachable;
        }

        if (tryStmt->autoPropagate) {
            // The implicit Fail return exits the entire function. Collect after
            // consuming the Result, but before introducing its Ok-only binding.
            // These actions belong to the failure edge, not the success path.
            for (const auto& drop : collectUnwindDrops(std::nullopt)) {
                recordDropBeforeStmt(tryStmt, drop.name, drop.type, drop.bindingKey, drop.conditional);
            }
        }

        TrackedVar tryState{okType, false, StorageState::Initialized, {}, std::nullopt, tryStmt->backendBindingKey};
        tryState.provenWritableSpan =
            exprProvenWritableSpan(tryStmt->expr.get());
        if (typeContainsFnDeep(okType)) {
            adoptClosureValue(tryStmt->expr.get(),
                              tryStmt->backendBindingKey,
                              tryClosureFrameDepth, tryStmt->name);
            // The binding is the Ok payload: its summary
            // is the Result summary at the payload path.
            recordClaimSummary(
                tryStmt->backendBindingKey, tryStmt->name,
                claimSummaryAtPath(
                    claimSummaryOf(tryStmt->expr.get()),
                    "[]"));
        } else if (isBorrowCarrierType(okType)) {
            // Carrier payload of a closure literal call: its
            // capture clone guards the owner until this
            // binding's last use.
            tagPendingClosureCaptures(tryStmt->backendBindingKey,
                                      tryClosureFrameDepth);
        }
        if (isBorrowCarrierType(okType)) {
            // `val node = try arena.try_get(id)`: the Ok payload is a
            // borrow of the arena and stays live with this binding.
            // A carrier whose may-set names several owners (a
            // merge of two `Ok(ref ...)` branches, an unproven
            // call, a copy of such a carrier) guards every
            // candidate under this binding's key.
            if (carrierNeedsCandidateTokens(tryStmt->expr.get())) {
                const auto acquired =
                    acquireCarrierCandidateTokens(
                        tryStmt->expr.get(), outcomeType,
                        tryStmt->backendBindingKey, tryStmt,
                        scopeStack.empty()
                            ? 0
                            : scopeStack.size() - 1,
                        true);
                if (!acquired.empty()) {
                    tryState.lexicalBorrow = acquired.front();
                }
            } else if (auto* ident = dynamic_cast<IdentExpr*>(tryStmt->expr.get())) {
                const auto it = varStates.find(ident->name);
                if (it != varStates.end() && it->second.lexicalBorrow.has_value()) {
                    tryState.lexicalBorrow = it->second.lexicalBorrow;
                } else if (it != varStates.end() &&
                           it->second.isParameter) {
                    BorrowToken token;
                    token.rootName = ident->name;
                    token.viewKind = "ref";
                    token.rootBindingIdentity =
                        it->second.bindingIdentity;
                    token.carrierBindingKey =
                        tryStmt->backendBindingKey;
                    tryState.lexicalBorrow = token;
                }
            } else if (auto token = resolveBorrowToken(tryStmt->expr.get(), outcomeType)) {
                token->borrowId = nextBorrowId++;
                token->carrierBindingKey = tryStmt->backendBindingKey;
                if (acquireBorrowToken(*token, tryStmt->expr.get())) {
                    tryState.lexicalBorrow = token;
                }
            }
        }
        defineTrackedVar(tryStmt->name, tryState);
        return;
    }

    if (auto* raw = dynamic_cast<RawStmt*>(stmt)) {
        enterScope(raw->body.get(), ScopeKind::Normal);
        for (auto& stmtInBlock : raw->body->statements) {
            checkStmt(stmtInBlock.get());
        }
        exitScope();
        return;
    }

    if (auto* stop = dynamic_cast<StopStmt*>(stmt)) {
        if (!loopEdgeStack.empty()) {
            loopEdgeStack.back().stopStates.push_back(varStates);
        }
        for (const auto& drop : collectUnwindDrops(ScopeKind::LoopBoundary)) {
            recordDropBeforeStmt(stop, drop.name, drop.type, drop.bindingKey, drop.conditional);
        }
        pathReachable = false;
        return;
    }

    if (auto* skip = dynamic_cast<SkipStmt*>(stmt)) {
        if (!loopEdgeStack.empty()) {
            loopEdgeStack.back().skipStates.push_back(varStates);
        }
        for (const auto& drop : collectUnwindDrops(ScopeKind::LoopBoundary)) {
            recordDropBeforeStmt(skip, drop.name, drop.type, drop.bindingKey, drop.conditional);
        }
        pathReachable = false;
        return;
    }
}

} // namespace claw::frontend
