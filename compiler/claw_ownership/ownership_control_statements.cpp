#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <iterator>
#include <unordered_set>

namespace claw::frontend {

using namespace ownership_detail;
void OwnershipChecker::checkControlStmt(Stmt* stmt) {
if (auto* returnStmt = dynamic_cast<ReturnStmt*>(stmt)) {
    if (returnStmt->value) {
        const size_t closureFrameDepth =
            pendingClosureCaptureFrames.size();
        markSelfGuardedTransfer(returnStmt->value.get());
        // A bound-result store in the return value
        // keeps its handed-back element with the
        // caller (integrasi57 residual): register it
        // exactly as a keeping bind does, against the
        // return sentinel, for the check and the
        // escape check.
        const auto returnBoundCalls =
            registerReturnBoundStores(
                returnStmt->value.get());
        ++fnExtractionTransferDepth;
        checkExpr(returnStmt->value.get(), typeOfExpr(returnStmt->value.get()).isOwned());
        --fnExtractionTransferDepth;
        if (!pathReachable) {
            unregisterReturnBoundStores(returnBoundCalls);
            return;
        }
        checkReturnClosureEscape(
            returnStmt, returnStmt->value.get(), closureFrameDepth);
        unregisterReturnBoundStores(returnBoundCalls);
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
    const auto baselineExecuted =
        snapshotRepeatedExecuted();
    pathReachable = baselineReachable;
    if (literalCondition == std::optional<bool>(false)) {
        ++deadBranchDepth;
    }
    const bool thenGuarded =
        onceGuardBlocks.count(ifStmt->thenBlock.get()) != 0;
    if (thenGuarded) {
        onceGuardStack.push_back(OnceGuardContext{
            nextRepeatedClaimFrameId - 1,
            closureBodyDepth});
    }
    enterScope(ifStmt->thenBlock.get(), ScopeKind::Normal);
    for (auto& stmtInBlock : ifStmt->thenBlock->statements) {
        checkStmt(stmtInBlock.get());
    }
    exitScope();
    if (thenGuarded) {
        onceGuardStack.pop_back();
    }
    if (literalCondition == std::optional<bool>(false)) {
        --deadBranchDepth;
    }
    const auto thenState = retainExistingStates(baseline, varStates);
    const bool thenReachable = pathReachable;
    const auto thenExecuted = snapshotRepeatedExecuted();
    restoreRepeatedExecuted(baselineExecuted);

    std::unordered_map<std::string, TrackedVar> elseState = baseline;
    bool elseReachable = baselineReachable;
    auto elseExecuted = baselineExecuted;
    if (ifStmt->elseBlock) {
        varStates = baseline;
        pathReachable = baselineReachable;
        if (literalCondition == std::optional<bool>(true)) {
            ++deadBranchDepth;
        }
        // An else-branch once-guard (`if done { } else
        // { claim; done = true }`, integrasi53 audit)
        // covers its block exactly as a then-branch
        // guard does.
        const bool elseGuarded =
            onceGuardBlocks.count(ifStmt->elseBlock.get()) != 0;
        if (elseGuarded) {
            onceGuardStack.push_back(OnceGuardContext{
                nextRepeatedClaimFrameId - 1,
                closureBodyDepth});
        }
        enterScope(ifStmt->elseBlock.get(), ScopeKind::Normal);
        for (auto& stmtInBlock : ifStmt->elseBlock->statements) {
            checkStmt(stmtInBlock.get());
        }
        exitScope();
        if (elseGuarded) {
            onceGuardStack.pop_back();
        }
        if (literalCondition == std::optional<bool>(true)) {
            --deadBranchDepth;
        }
        elseState = retainExistingStates(baseline, varStates);
        elseReachable = pathReachable;
        elseExecuted = snapshotRepeatedExecuted();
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
    {
        std::vector<RepeatedExecutedSnapshot> flowing;
        if (thenFlows) {
            flowing.push_back(thenExecuted);
        }
        if (elseFlows) {
            flowing.push_back(elseExecuted);
        }
        if (flowing.empty()) {
            flowing.push_back(baselineExecuted);
        }
        mergeRepeatedExecuted(flowing);
    }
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
    }, entry,
    entry != LoopEntry::NeverEnter &&
        !onceGuardLoopBodies.contains(
            loop->body.get()));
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
            // A place rooted at a carrier binding
            // (`scan h over g.fs` where `g` is an
            // Arena/Pool `try_get_mut` payload, or
            // `scan h over g` over a Vec payload):
            // the scan is the carrier's own shared
            // reborrow, so it nests under the
            // carrier's whole borrow family exactly
            // as a receiver/Span reborrow does (the
            // guard clone tagged with the payload
            // binding's key is `ref mut`-kind, so
            // the scan conflicted with its own
            // carrier while the direct, Map-carrier,
            // and span forms were exact). A
            // stored-element guard is tagged with
            // the sibling carrier, never a family
            // key, so it is not suspended: the scan
            // token itself (a distinct shared
            // borrow) still stops mutation of the
            // iterable inside the body, and
            // extracting the guarded sibling there
            // still conflicts with its guard.
            {
                const Expr* root = scan->iterable.get();
                const IdentExpr* rootIdent = nullptr;
                while (root && !rootIdent) {
                    if (const auto* ident =
                            dynamic_cast<const IdentExpr*>(
                                root)) {
                        rootIdent = ident;
                    } else if (const auto* member =
                                   dynamic_cast<
                                       const MemberExpr*>(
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
                        root = nullptr;
                    }
                }
                const auto rootIt =
                    rootIdent
                        ? varStates.find(rootIdent->name)
                        : varStates.end();
                if (rootIdent &&
                    rootIt != varStates.end() &&
                    (rootIt->second.type->isView() ||
                     isBorrowCarrierType(
                         rootIt->second.type))) {
                    std::vector<std::string> familyKeys;
                    if (!rootIdent->backendBindingKey
                             .empty()) {
                        familyKeys.push_back(
                            rootIdent->backendBindingKey);
                    }
                    if (!rootIt->second.backendBindingKey
                             .empty()) {
                        familyKeys.push_back(
                            rootIt->second
                                .backendBindingKey.str());
                    }
                    if (rootIt->second.lexicalBorrow
                            .has_value() &&
                        !rootIt->second.lexicalBorrow
                             ->carrierBindingKey.empty()) {
                        familyKeys.push_back(
                            rootIt->second.lexicalBorrow
                                ->carrierBindingKey);
                    }
                    for (const auto& [ownerName,
                                      ownerState] :
                         varStates) {
                        (void)ownerName;
                        for (const BorrowToken& active :
                             ownerState.activeBorrows) {
                            if (std::find(
                                    familyKeys.begin(),
                                    familyKeys.end(),
                                    active
                                        .carrierBindingKey) !=
                                    familyKeys.end() &&
                                !active.storedElementGuard &&
                                active.borrowId != 0 &&
                                std::find(
                                    token
                                        ->reborrowAncestorIds
                                        .begin(),
                                    token
                                        ->reborrowAncestorIds
                                        .end(),
                                    active.borrowId) ==
                                    token
                                        ->reborrowAncestorIds
                                        .end()) {
                                token->reborrowAncestorIds
                                    .push_back(
                                        active.borrowId);
                            }
                        }
                    }
                }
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
        {
            // The item's proven places are the
            // iterable's element places shifted out:
            // scanning a field of a one-element scan
            // item whose field is proven one-element
            // enters at most once.
            std::set<std::vector<std::string>>
                itemPlaces;
            for (const auto& place :
                 provenAtMostOnePlacesOf(
                     scan->iterable.get())) {
                if (!place.empty() &&
                    place.front() == "[]") {
                    itemPlaces.insert(
                        std::vector<std::string>(
                            place.begin() + 1,
                            place.end()));
                }
            }
            itemState.provenAtMostOnePlaces =
                std::move(itemPlaces);
            itemState.provenAtMostOneElement =
                itemState.provenAtMostOnePlaces->count(
                    std::vector<std::string>{}) != 0;
        }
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
           : LoopEntry::MaySkipBody,
       !provenAtMostOneElement(scan->iterable.get()));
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
    // A temporary owned-payload scrutinee is rejected
    // below with the tutor diagnostic alone
    // (`pick bags.pop()`, integrasi61 residual):
    // register its bound stores/extractions against
    // a sentinel keeping place so the extraction
    // itself does not also report the guard
    // conflict. Following the tutor (bind first)
    // still reports that conflict exactly once.
    std::vector<const Expr*> pickBoundCalls;
    {
        const ResolvedType scrutineeType =
            typeOfExpr(pick->value.get());
        std::unordered_set<std::string> visiting;
        if (!dynamic_cast<IdentExpr*>(
                 pick->value.get()) &&
            !scrutineeType.isUnknown() &&
            !scrutineeType.isView() &&
            semantic->lookupChoiceForType(
                scrutineeType) &&
            pickTypeContainsOwned(scrutineeType,
                                  visiting)) {
            pickBoundCalls =
                registerBoundStoreTargets(
                    pick->value.get(), "\x1fpick");
        }
    }
    checkExpr(pick->value.get(), false);
    if (!pickBoundCalls.empty()) {
        unregisterBoundStoreTargets(pickBoundCalls,
                                    "\x1fpick");
        pendingBoundStoreTransfers.erase(
            std::remove_if(
                pendingBoundStoreTransfers.begin(),
                pendingBoundStoreTransfers.end(),
                [&](const BoundStoreTransfer&
                        transfer) {
                    return std::find(
                               pickBoundCalls.begin(),
                               pickBoundCalls.end(),
                               transfer.call) !=
                        pickBoundCalls.end();
                }),
            pendingBoundStoreTransfers.end());
    }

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
    const auto baselineExecuted =
        snapshotRepeatedExecuted();
    std::vector<RepeatedExecutedSnapshot> flowingExecuted;
    for (size_t branchIndex = 0; branchIndex < pick->branches.size(); ++branchIndex) {
        const auto& branch = pick->branches[branchIndex];
        varStates = baseline;
        restoreRepeatedExecuted(baselineExecuted);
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
        flowingExecuted.push_back(
            snapshotRepeatedExecuted());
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
    if (flowingExecuted.empty()) {
        flowingExecuted.push_back(baselineExecuted);
    }
    mergeRepeatedExecuted(flowingExecuted);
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
        const auto baselineExecuted =
            snapshotRepeatedExecuted();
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
        restoreRepeatedExecuted(baselineExecuted);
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
    recordRepeatedSkip();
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
