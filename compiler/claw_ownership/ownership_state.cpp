#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <unordered_set>

namespace claw::frontend {

using namespace ownership_detail;

ResolvedType OwnershipChecker::typeOfExpr(const Expr* expr) const {
    const ResolvedType* type = semantic->lookupExprType(expr);
    if (!type) {
        return makeUnknownType();
    }
    // An instantiation recheck (claim/provenance pair)
    // decides the body at the concrete type bindings it
    // was seeded with: a generic spelling in the body
    // (`T`, `Vec[T]`) reads as the instantiated type, so
    // the recheck takes exactly the paths the plain
    // spelling takes in the definition check. The
    // definition check itself carries no bindings and
    // stays generic for every instantiation
    // (integrasi46 audit).
    if (claimTypeBindings.empty()) {
        return *type;
    }
    return substituteType(*type, claimTypeBindings);
}

namespace {

// May-borrow lattice, same as sema: a slot that may hold a
// borrow capture on some path is View, else may-owned is
// Owned, else Plain.
TypeCategory joinCategory(TypeCategory left, TypeCategory right) {
    if (left == TypeCategory::View || right == TypeCategory::View) {
        return TypeCategory::View;
    }
    if (left == TypeCategory::Owned || right == TypeCategory::Owned) {
        return TypeCategory::Owned;
    }
    if (left == TypeCategory::Plain || right == TypeCategory::Plain) {
        return TypeCategory::Plain;
    }
    return left;
}

void joinFnCategoryTree(ResolvedType& target,
                        const ResolvedType& source) {
    if (target.name != source.name ||
        target.params.size() != source.params.size()) {
        return;
    }
    if (target.name == "Fn") {
        target.category = joinCategory(target.category, source.category);
    }
    for (size_t i = 0; i < target.params.size(); ++i) {
        joinFnCategoryTree(target.params[i], source.params[i]);
    }
}

} // namespace

void OwnershipChecker::copyFnCategories(ResolvedType& target,
                                        const ResolvedType& source) const {
    if (!target.viewKind.empty() || target.name != source.name ||
        target.params.size() != source.params.size() ||
        !typeContainsFnDeep(target)) {
        return;
    }
    if (target.name == "Fn") {
        target.category = source.category;
    }
    for (size_t i = 0; i < target.params.size(); ++i) {
        copyFnCategories(target.params[i], source.params[i]);
    }
}

bool OwnershipChecker::isTrackedOwned(const ResolvedType& type) const {
    return type.isOwned();
}

bool OwnershipChecker::shouldScheduleDrop(const TrackedVar& state) const {
    return isTrackedOwned(state.type) && state.storageState == StorageState::Initialized;
}

bool OwnershipChecker::shouldScheduleConditionalDrop(const TrackedVar& state) const {
    // A value is present on some paths and absent (never
    // assigned, or already moved) on others. Dropping
    // unconditionally would drop uninitialized/moved storage;
    // dropping never would leak on the paths that assigned.
    // The hidden drop flag decides at runtime (ratified design decision,
    // 2026-12-22); reads still need no runtime check because
    // definite assignment proves them statically.
    return isTrackedOwned(state.type) &&
        (state.storageState == StorageState::MaybeUninitialized ||
         state.storageState == StorageState::MaybeMoved ||
         state.storageState == StorageState::MaybeUnavailable);
}

void OwnershipChecker::mergeTrackedState(TrackedVar& target, const TrackedVar& source) const {
    // Cached on the shared type: the identity test and
    // the category join below ask it for every binding
    // at every nesting level.
    const auto targetContainsFn = [&]() {
        if (const auto cached =
                target.type.cachedContainsFn()) {
            return *cached;
        }
        const bool result =
            ownership_detail::typeContainsFn(target.type);
        target.type.setCachedContainsFn(result);
        return result;
    };
    // Identity join: every merged field already equals
    // the target's (the common case at carrier-per-level
    // nesting, where a join merges hundreds of bindings
    // the body never touched). The lexical reset rule
    // below is the one non-identity case with equal
    // fields: a maybe-unavailable slot loses its lexical
    // borrow at the join.
    if (target.storageState == source.storageState &&
        target.isStaticBorrow == source.isStaticBorrow &&
        (!target.provenIndependentTuple ||
         source.provenIndependentTuple) &&
        (!target.provenWritableSpan ||
         source.provenWritableSpan) &&
        (!target.provenAtMostOneElement ||
         source.provenAtMostOneElement) &&
        target.provenExactElementCounts ==
            source.provenExactElementCounts &&
        (target.provenAtMostOnePlaces ==
             source.provenAtMostOnePlaces ||
         !target.provenAtMostOnePlaces.has_value() ||
         target.provenAtMostOnePlaces->empty()) &&
        target.knownHarmlessPlaces ==
            source.knownHarmlessPlaces &&
        (!source.isClosureCapture || target.isClosureCapture) &&
        (!source.declaredUninitialized ||
         target.declaredUninitialized) &&
        target.activeBorrows.sharesWith(source.activeBorrows) &&
        target.lexicalBorrow == source.lexicalBorrow &&
        (target.type.sharesWith(source.type) ||
         !targetContainsFn()) &&
        (target.storageState == StorageState::Initialized ||
         !target.lexicalBorrow.has_value())) {
        return;
    }
    // The merged slot may hold either branch's literal: join
    // the Fn category tree so a borrow literal on one path
    // keeps the slot View (not consumed by a call argument)
    // and a move literal on one path keeps it Owned.
    if (targetContainsFn()) {
        joinFnCategoryTree(target.type.mut(), source.type);
    }
    target.storageState = mergeStorageState(target.storageState, source.storageState);
    target.isStaticBorrow = target.isStaticBorrow && source.isStaticBorrow;
    target.provenIndependentTuple =
        target.provenIndependentTuple &&
        source.provenIndependentTuple;
    target.provenWritableSpan =
        target.provenWritableSpan &&
        source.provenWritableSpan;
    target.provenAtMostOneElement =
        target.provenAtMostOneElement &&
        source.provenAtMostOneElement;
    {
        // Branch joins keep a place's exact count
        // only where every path agrees on it.
        std::map<std::vector<std::string>, size_t>
            joined;
        for (const auto& [path, count] :
             *target.provenExactElementCounts) {
            const auto found =
                source.provenExactElementCounts
                    ->find(path);
            if (found !=
                    source.provenExactElementCounts
                        ->end() &&
                found->second == count) {
                joined[path] = count;
            }
        }
        target.provenExactElementCounts =
            std::move(joined);
    }
    {
        std::set<std::vector<std::string>> joined;
        if (target.provenAtMostOnePlaces.has_value() &&
            source.provenAtMostOnePlaces.has_value()) {
            for (const auto& place :
                 *target.provenAtMostOnePlaces) {
                if (source.provenAtMostOnePlaces->count(
                        place)) {
                    joined.insert(place);
                }
            }
        }
        target.provenAtMostOnePlaces = std::move(joined);
        target.provenAtMostOneElement =
            target.provenAtMostOnePlaces->count(
                std::vector<std::string>{}) != 0;
    }
    if (target.knownHarmlessPlaces.has_value() &&
        source.knownHarmlessPlaces.has_value()) {
        std::set<std::vector<std::string>> joined;
        for (const auto& place :
             *target.knownHarmlessPlaces) {
            if (source.knownHarmlessPlaces->count(place)) {
                joined.insert(place);
            }
        }
        target.knownHarmlessPlaces = std::move(joined);
    } else {
        target.knownHarmlessPlaces = std::nullopt;
    }
    // If either branch still holds the closure capture, a later move
    // may move the capture, so the merged binding stays a capture.
    target.isClosureCapture = target.isClosureCapture || source.isClosureCapture;
    target.declaredUninitialized =
        target.declaredUninitialized || source.declaredUninitialized;
    // Token equality ignores borrowId/carrierBindingKey so
    // the same borrow snapshot on both paths joins as one,
    // but two distinct borrows of the same root acquired
    // on different paths (a carrier's own token on one
    // path, the clone a move-capture closure adopted on
    // the other) are separate may-guards: dropping either
    // loses the carrier identity last-use release and
    // rebind kill key on, so the surviving token either
    // never releases (false reject after the closure is
    // rebound) or releases while the closure is still
    // live. Keep both when their ids differ; a transient
    // token (id 0) still joins by equality.
    //
    // The presence test is indexed once the lists are
    // large: an owner borrowed by one carrier per nesting
    // level holds O(depth) tokens, and the linear scan per
    // source token made every loop/scan join quadratic in
    // that count (cubic over the nesting). The index keys
    // on the same identity the scan compared -- token
    // equality fields plus borrowId, with a second
    // identity-only set for transient (id 0) joins -- so
    // the merged list is exactly the scan's result.
    struct TokenKey {
        const BorrowToken* token;
        bool withId;
        bool operator==(const TokenKey& other) const {
            return *token == *other.token &&
                (!withId || token->borrowId == other.token->borrowId);
        }
    };
    struct TokenKeyHash {
        size_t operator()(const TokenKey& key) const {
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
            if (key.withId) {
                mix(token.borrowId);
            }
            return hash;
        }
    };
    // The same list object on both sides (a snapshot the
    // body never touched, the common carrier-per-level
    // case) unions to itself: skip the index build and
    // the per-token presence tests entirely.
    if (!target.activeBorrows.sharesWith(
            source.activeBorrows)) {
        // Only source tokens whose treap node the target
        // does not share can be missing from the target:
        // a shared-subtree token is literally present.
        // At carrier-per-level nesting that is the one
        // rebind token, so the presence index below is
        // built only when the candidate set is large
        // (branch joins whose lists share little), not
        // at every nesting level.
        std::vector<const BorrowToken*> candidates;
        source.activeBorrows.tokensNotSharedWith(
            target.activeBorrows, candidates);
        const bool indexed =
            target.activeBorrows.size() * candidates.size() >
                4096;
        std::unordered_set<TokenKey, TokenKeyHash> presentById;
        std::unordered_set<TokenKey, TokenKeyHash>
            presentByIdentity;
        if (indexed) {
            presentById.reserve(
                target.activeBorrows.size() * 2);
            presentByIdentity.reserve(
                target.activeBorrows.size() * 2);
            target.activeBorrows.forEachToken(
                [&](const BorrowToken& existing) {
                    presentById.insert(
                        TokenKey{&existing, true});
                    presentByIdentity.insert(
                        TokenKey{&existing, false});
                });
        }
        // Collect the missing tokens first, then append:
        // the index holds pointers into both lists, and
        // appending to the persistent target list
        // path-copies its nodes, so no indexed pointer may
        // be read across an append. Pointers into the
        // source stay valid (it is not mutated), and
        // inserting each missing token into the index
        // deduplicates repeats within the source exactly
        // as appending-as-you-go did.
        std::vector<const BorrowToken*> missing;
        for (const BorrowToken* candidate : candidates) {
            const BorrowToken& borrow = *candidate;
            bool present = false;
            if (indexed) {
                present = borrow.borrowId == 0
                    ? presentByIdentity.count(
                          TokenKey{&borrow, false}) != 0
                    : presentById.count(
                          TokenKey{&borrow, true}) != 0;
            } else {
                const auto matches =
                    [&](const BorrowToken& existing) {
                        return existing == borrow &&
                            (borrow.borrowId == 0 ||
                             existing.borrowId ==
                                 borrow.borrowId);
                    };
                present =
                    target.activeBorrows.anyToken(matches) ||
                    std::any_of(
                        missing.begin(), missing.end(),
                        [&](const BorrowToken* existing) {
                            return matches(*existing);
                        });
            }
            if (!present) {
                missing.push_back(&borrow);
                if (indexed) {
                    presentById.insert(
                        TokenKey{&borrow, true});
                    presentByIdentity.insert(
                        TokenKey{&borrow, false});
                }
            }
        }
        for (const BorrowToken* borrow : missing) {
            target.activeBorrows.push_back(*borrow);
        }
    }
    if (target.storageState != StorageState::Initialized || target.lexicalBorrow != source.lexicalBorrow) {
        target.lexicalBorrow.reset();
    }
}

std::unordered_map<std::string, TrackedVar> OwnershipChecker::retainExistingStates(
    const std::unordered_map<std::string, TrackedVar>& baseline,
    const std::unordered_map<std::string, TrackedVar>& current) const {
    // One copy per retained binding: copying the baseline
    // map and then overwriting every entry with the
    // current state copied each TrackedVar (and an
    // owner's whole active-borrow list) twice per join,
    // at every nesting level of a carrier-per-level scan.
    std::unordered_map<std::string, TrackedVar> retained;
    retained.reserve(baseline.size() * 2);
    for (const auto& [name, state] : baseline) {
        const auto it = current.find(name);
        retained.emplace(name,
                         it != current.end() ? it->second : state);
    }
    return retained;
}

} // namespace claw::frontend
