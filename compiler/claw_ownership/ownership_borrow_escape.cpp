#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

bool OwnershipChecker::typeContainsFnDeep(
    const SharedResolvedType& type) const {
    if (const auto cached = type.cachedFnDeep()) {
        return *cached;
    }
    const bool result =
        typeContainsFnDeep(static_cast<const ResolvedType&>(
            type));
    type.setCachedFnDeep(result);
    return result;
}

bool OwnershipChecker::typeContainsFnDeep(const ResolvedType& type) const {
    // Shallowest depth each distinct type was explored at. The
    // visited check must run before the parameter walk: a nested
    // generic (`Wrap[Wrap[...]]`, `Pair[Pair[...]]`) reaches the
    // same subterm through both its type argument and the
    // substituted field, so checking after the parameters
    // re-walked the whole subtree per level (2^depth). A revisit
    // at a greater or equal depth has no more expansion budget
    // than the first exploration, so it contributes nothing; a
    // shallower revisit re-explores with its larger budget.
    std::unordered_map<std::string, int> visiting;
    // Growing generic recursion (`choice C[T] { node(Vec[C[Vec[T]]]) }`)
    // unfolds to a new instantiation at every level, so the visited
    // set alone never closes it. Bound nominal expansion depth like
    // the payload validators do; an `fn` fixed in the definition is
    // seen in the first expansions, and one arriving through a type
    // argument is seen by the parameter walk above the bound.
    const std::function<bool(const ResolvedType&, int)> contains =
        [&](const ResolvedType& candidate, int depth) -> bool {
        if (candidate.name == "Fn") {
            return true;
        }
        const std::string key = candidate.describeQualified();
        const auto seen = visiting.find(key);
        if (seen != visiting.end() && seen->second <= depth) {
            return false;
        }
        visiting[key] = depth;
        for (const ResolvedType& param : candidate.params) {
            if (contains(param, depth)) {
                return true;
            }
        }
        if (depth >= 128 || !semantic) {
            return false;
        }
        if (const ShapeInfo* shape = semantic->lookupShapeForType(candidate)) {
            const auto bindings =
                buildTypeBindings(shape->typeParams, candidate.params);
            for (const auto& [fieldName, fieldType] : shape->fields) {
                (void)fieldName;
                if (contains(substituteType(fieldType, bindings), depth + 1)) {
                    return true;
                }
            }
        }
        if (const ChoiceInfo* choice =
                semantic->lookupChoiceForType(candidate)) {
            const auto bindings =
                buildTypeBindings(choice->typeParams, candidate.params);
            for (const auto& [tag, variant] : choice->variants) {
                (void)tag;
                for (const ResolvedType& payload : variant.payloadTypes) {
                    if (contains(substituteType(payload, bindings), depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    };
    return contains(type, 0);
}

bool OwnershipChecker::typeMayCarryClaim(
    const ResolvedType& type) const {
    if (type.isGeneric || typeContainsFnDeep(type)) {
        return true;
    }
    for (const ResolvedType& param : type.params) {
        if (typeMayCarryClaim(param)) {
            return true;
        }
    }
    return false;
}

bool OwnershipChecker::tokenRootIsParameterOrStatic(
    const BorrowToken& token) const {
    // A capture taken from a binding derived from a parameter
    // (a pick payload `cell` of `Maybe[ref String]`, a local
    // carrier of a parameter view) carries the parameter's
    // implicit provenance: follow the root binding's own
    // borrow tokens to their roots.
    std::unordered_set<std::string> visited;
    std::vector<BorrowToken> work{token};
    while (!work.empty()) {
        const BorrowToken current = work.back();
        work.pop_back();
        if (current.rootBindingIdentity.rfind("static:", 0) ==
            0) {
            return true;
        }
        if (!visited.insert(current.rootBindingIdentity)
                 .second) {
            continue;
        }
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.bindingIdentity !=
                current.rootBindingIdentity) {
                continue;
            }
            if (state.isParameter) {
                return true;
            }
            if (state.lexicalBorrow.has_value()) {
                work.push_back(*state.lexicalBorrow);
            }
            for (const BorrowToken& active :
                 state.activeBorrows) {
                if (active.rootBindingIdentity !=
                    current.rootBindingIdentity) {
                    work.push_back(active);
                }
            }
        }
    }
    return false;
}

std::string OwnershipChecker::ownerConflictMessage(
    std::string_view ownerName, const BorrowToken& token,
    std::string_view action) const {
    const auto guardsClosure = [&](const BorrowToken& t) {
        if (t.carrierBindingKey.empty() ||
            t.rootBindingIdentity.rfind("envguard:", 0) == 0 ||
            t.rootBindingIdentity.rfind("aggregate:", 0) == 0) {
            return false;
        }
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                    t.carrierBindingKey &&
                typeContainsFnDeep(state.type) &&
                state.type->name != "Span" &&
                state.type->name != "Str" &&
                state.type->viewKind.empty()) {
                return true;
            }
        }
        return false;
    };
    bool closureGuard = guardsClosure(token);
    if (!closureGuard) {
        const auto ownerIt = varStates.find(
            std::string(ownerName));
        if (ownerIt != varStates.end()) {
            for (const BorrowToken& active :
                 ownerIt->second.activeBorrows) {
                closureGuard =
                    closureGuard || guardsClosure(active);
            }
        }
    }
    if (closureGuard) {
        return "Cannot change `" + std::string(ownerName) +
            "` while a closure that borrows it is still "
            "alive. Hint: finish using the closure first, "
            "or capture the owning value itself instead of "
            "a view of it.";
    }
    return ownerMutationConflictMessage(ownerName, token,
                                        action);
}

std::string OwnershipChecker::pathConflictMessage(
    std::string_view target, const BorrowToken& token) const {
    if (!token.carrierBindingKey.empty() &&
        token.rootBindingIdentity.rfind("envguard:", 0) != 0 &&
        token.rootBindingIdentity.rfind("aggregate:", 0) != 0) {
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                    token.carrierBindingKey &&
                typeContainsFnDeep(state.type) &&
                state.type->name != "Span" &&
                state.type->name != "Str" &&
                state.type->viewKind.empty()) {
                return "Cannot change `" +
                    std::string(target) +
                    "` while a closure that borrows it is "
                    "still alive. Hint: finish using the "
                    "closure first, or capture the owning "
                    "value itself instead of a view of it.";
            }
        }
    }
    return pathMutationConflictMessage(target, token);
}

void OwnershipChecker::checkClosureCarrierScope(
    const AstNode* node, const std::string& carrierKey,
    size_t targetDepth, const std::string& targetName,
    bool targetEscapesFrame) {
    if (carrierKey.empty()) {
        return;
    }
    std::unordered_set<std::string> reportedOwners;
    const auto reportIfEscapes = [&](const BorrowToken& active,
                                     size_t ownerDepth) {
        if (tokenRootIsParameterOrStatic(active)) {
            // Implicit provenance from a parameter source:
            // the caller guards the owner while the target
            // lives, wherever in this frame it is stored.
            return;
        }
        if (targetEscapesFrame &&
            [&] {
                for (const auto& [name, state] :
                     varStates) {
                    (void)name;
                    for (const BorrowToken& other :
                         state.activeBorrows) {
                        if (other.storedElementGuard &&
                            other.rootName == targetName) {
                            return true;
                        }
                    }
                }
                return false;
            }()) {
            // A proven sibling transfer into a parameter
            // container (`makers.push(m)` while `f` may
            // borrow `m`): the guard retargeted to the
            // container and the store-effect summary
            // forwards it to the caller, who freezes the
            // source while the container lives. The
            // element's environment travels with the
            // container, so this is not an escape past a
            // dying owner (integrasi47 audit: keying
            // `ref mut` parameters made this store adopt
            // and scope-check a guard it previously
            // skipped).
            return;
        }
        const bool frameEscape = targetEscapesFrame;
        // The capture binding can be nested deeper than the
        // token's owner root (a pick pattern binding a stored
        // Map/Pool value): the capture dies with that binding
        // even when the owner and the target container share
        // the outer scope, so measure the deeper of the two.
        size_t effectiveDepth = ownerDepth;
        std::string effectiveName = active.rootName;
        if (!active.captureSourceBindingIdentity.empty()) {
            if (const auto sourcePosition = findBindingPosition(
                    active.captureSourceBindingIdentity);
                sourcePosition.has_value() &&
                sourcePosition->first > effectiveDepth) {
                effectiveDepth = sourcePosition->first;
                effectiveName = active.captureSourceName;
            }
        }
        if (active.carrierBindingKey != carrierKey ||
            (!frameEscape && effectiveDepth <= targetDepth) ||
            !reportedOwners.insert(effectiveName).second) {
            return;
        }
        if (deferCarrierScopeEscape && !frameEscape &&
            (findBindingPosition(
                 active.rootBindingIdentity)
                 .has_value() ||
             findBindingPosition(
                 active.captureSourceBindingIdentity)
                 .has_value())) {
            // A keeping store later in this branch may
            // still retarget the guard to an outer
            // container (`carrier = m()` then
            // `olds.push(Bag { fs: vec[m] })`); record
            // the depth-only escape and let the owner
            // frame's exit judge it (integrasi57
            // residual). See the member comment.
            for (const auto& pending :
                 deferredCarrierScopeEscapes) {
                if (pending.carrierKey == carrierKey &&
                    pending.ownerIdentity ==
                        active.rootBindingIdentity &&
                    pending.node == node) {
                    return;
                }
            }
            deferredCarrierScopeEscapes.push_back(
                {node, carrierKey, targetName,
                 targetDepth, effectiveName,
                 active.rootBindingIdentity,
                 effectiveDepth, active.borrowId,
                 loopDepth, active.moveCarrierCapture});
            return;
        }
        reportedEscapeOwnerIdentities.insert(
            active.rootBindingIdentity);
        if (active.moveCarrierCapture) {
            reportError(
                node,
                "This closure escapes its owner: it holds a view "
                "of `" +
                    effectiveName +
                    "` (a `move` capture copies the view, not the "
                    "owner), so `" +
                    targetName + "` may still be called after `" +
                    effectiveName +
                    "` is gone. Hint: keep the closure inside the "
                    "block where `" +
                    effectiveName +
                    "` lives, or capture the owning value itself "
                    "with `move` instead of a view of it.");
            return;
        }
        reportError(
            node,
            "This borrow-capture closure escapes its owner: `" +
                targetName + "` may still be called after `" +
                effectiveName +
                "` is gone. Hint: keep the closure inside the "
                "block where `" +
                effectiveName +
                "` lives, or capture the owning value with "
                "`move` instead of a view of it.");
    };
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            const auto ownerPosition =
                findBindingPosition(active.rootBindingIdentity);
            if (ownerPosition.has_value()) {
                reportIfEscapes(active, ownerPosition->first);
            }
        }
    }
    // Owners already out of scope (branch-local captures whose
    // container flowed out of the branch) keep their recorded
    // depth.
    for (const auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        reportIfEscapes(orphan, ownerDepth);
    }
}

// Resolve the carrier-assign escapes deferred at
// `frameDepth` (see deferCarrierScopeEscape): the
// owner's frame is exiting, so a keeping store in
// the branch has had its chance to retarget the
// guard to an outer container. Exact when every
// surviving guard token for the carrier roots at a
// binding no deeper than the carrier itself (the
// outer keeping place, a parameter, or a static),
// when the guard is gone (the carrier was rebound
// or released inside the branch), or when the
// carrier is never used after this block before a
// kill. A guard rooted in an intermediate frame
// re-defers to that frame's exit. Anything else is
// the escape the assign site would have reported,
// reported once per (carrier, owner name) however
// many branches prove it, and suppressed when an
// escape site already named this owner.
void OwnershipChecker::resolveDeferredCarrierScopeEscapes(
    size_t frameDepth, const BlockStmt* block) {
    if (deferredCarrierScopeEscapes.empty()) {
        return;
    }
    std::vector<DeferredCarrierScopeEscape> remaining;
    for (auto pending : deferredCarrierScopeEscapes) {
        if (pending.ownerDepth != frameDepth) {
            remaining.push_back(std::move(pending));
            continue;
        }
        // Surviving guard tokens for this carrier: the
        // recorded token, or a retargeted clone naming
        // it as an ancestor (the keeping store's guard
        // on the outer container, the plain-maker
        // wrap's guard on the outer binding).
        std::vector<BorrowToken> surviving;
        for (const auto& [name, state] : varStates) {
            (void)name;
            for (const BorrowToken& active :
                 state.activeBorrows) {
                if (active.carrierBindingKey !=
                    pending.carrierKey) {
                    continue;
                }
                if (active.borrowId == pending.borrowId ||
                    std::find(
                        active.reborrowAncestorIds.begin(),
                        active.reborrowAncestorIds.end(),
                        pending.borrowId) !=
                        active.reborrowAncestorIds.end()) {
                    surviving.push_back(active);
                }
            }
        }
        bool exact = surviving.empty();
        std::optional<size_t> intermediateDepth;
        if (!exact) {
            exact = true;
            for (const BorrowToken& token : surviving) {
                if (tokenRootIsParameterOrStatic(token)) {
                    continue;
                }
                const auto rootPosition =
                    findBindingPosition(
                        token.rootBindingIdentity);
                if (!rootPosition.has_value()) {
                    // A synthetic root (envguard /
                    // aggregate) travels with its
                    // carrier binding, not with a
                    // dropping owner.
                    continue;
                }
                if (rootPosition->first <=
                    pending.targetDepth) {
                    continue;
                }
                exact = false;
                if (rootPosition->first < frameDepth &&
                    (!intermediateDepth.has_value() ||
                     rootPosition->first >
                         *intermediateDepth)) {
                    intermediateDepth =
                        rootPosition->first;
                }
            }
        }
        if (exact) {
            continue;
        }
        if (intermediateDepth.has_value() &&
            [&] {
                for (const BorrowToken& token :
                     surviving) {
                    const auto rootPosition =
                        findBindingPosition(
                            token.rootBindingIdentity);
                    if (rootPosition.has_value() &&
                        rootPosition->first >=
                            frameDepth) {
                        return false;
                    }
                }
                return true;
            }()) {
            // Every surviving guard roots in a frame
            // that outlives this one but not the
            // carrier: judge again when that frame
            // exits, where the used-after proof below
            // decides.
            pending.ownerDepth = *intermediateDepth;
            remaining.push_back(std::move(pending));
            continue;
        }
        if (reportedEscapeOwnerIdentities.count(
                pending.ownerIdentity)) {
            continue;
        }
        // The carrier is never read after this block
        // before a kill of the exact binding: the
        // dangling value is dropped or rebound
        // uncalled, exactly the exitScope
        // stored-element guard proof.
        // Inside a loop the textual used-after proof
        // cannot see the next iteration reading the
        // carrier before any rebind, so a guard still
        // rooted in the exiting frame reports there
        // exactly as the assign site did; only the
        // retargeted-to-outer-container form above is
        // exact in a loop.
        bool usedAfter = pending.loopDepth > 0;
        std::optional<size_t> blockEnd;
        if (block) {
            if (const auto* context =
                    carrierContexts.find(block)) {
                blockEnd = context->endSequence;
            }
        }
        if (blockEnd.has_value() &&
            pending.loopDepth == 0) {
            usedAfter = false;
            const auto eventsIt =
                carrierEventsByName.find(
                    pending.targetName);
            if (eventsIt != carrierEventsByName.end()) {
                bool killed = false;
                for (const auto& event :
                     eventsIt->second) {
                    if (event.sequence < *blockEnd ||
                        event.bindingKey !=
                            pending.carrierKey) {
                        continue;
                    }
                    if (event.kind ==
                        CarrierEventKind::Kill) {
                        killed = true;
                    } else if (!killed) {
                        usedAfter = true;
                        break;
                    }
                }
            }
        }
        if (!usedAfter) {
            continue;
        }
        const std::string reportKey =
            pending.carrierKey + "\x1f" +
            pending.ownerName;
        if (!reportedDeferredEscapeKeys.insert(reportKey)
                 .second) {
            continue;
        }
        reportedEscapeOwnerIdentities.insert(
            pending.ownerIdentity);
        reportedDeferredCarrierKeys.insert(
            pending.carrierKey);
        if (pending.moveCarrierCapture) {
            reportError(
                pending.node,
                "This closure escapes its owner: it holds a view "
                "of `" +
                    pending.ownerName +
                    "` (a `move` capture copies the view, not the "
                    "owner), so `" +
                    pending.targetName +
                    "` may still be called after `" +
                    pending.ownerName +
                    "` is gone. Hint: keep the closure inside the "
                    "block where `" +
                    pending.ownerName +
                    "` lives, or capture the owning value itself "
                    "with `move` instead of a view of it.");
        } else {
            reportError(
                pending.node,
                "This borrow-capture closure escapes its owner: `" +
                    pending.targetName +
                    "` may still be called after `" +
                    pending.ownerName +
                    "` is gone. Hint: keep the closure inside the "
                    "block where `" +
                    pending.ownerName +
                    "` lives, or capture the owning value with "
                    "`move` instead of a view of it.");
        }
    }
    deferredCarrierScopeEscapes = std::move(remaining);
}

std::vector<const Expr*>
OwnershipChecker::registerReturnBoundStores(Expr* value) {
    // The sentinel target names no binding, so
    // applyBoundStoreTransfers never clones the
    // guard onto a keeping place in this frame; the
    // pending clone is discarded by
    // unregisterReturnBoundStores once the return
    // value is checked.
    std::vector<const Expr*> calls =
        registerBoundStoreTargets(value, "\x1freturn");
    for (const Expr* call : calls) {
        returnBoundStoreCalls.insert(call);
    }
    return calls;
}

void OwnershipChecker::unregisterReturnBoundStores(
    const std::vector<const Expr*>& calls) {
    unregisterBoundStoreTargets(calls, "\x1freturn");
    for (const Expr* call : calls) {
        returnBoundStoreCalls.erase(call);
    }
    pendingBoundStoreTransfers.erase(
        std::remove_if(
            pendingBoundStoreTransfers.begin(),
            pendingBoundStoreTransfers.end(),
            [&](const BoundStoreTransfer& transfer) {
                return std::find(calls.begin(),
                                 calls.end(),
                                 transfer.call) !=
                    calls.end();
            }),
        pendingBoundStoreTransfers.end());
}

void OwnershipChecker::checkReturnClosureEscape(
    const AstNode* node, const Expr* value, size_t frameDepth) {
    if (!value || !typeContainsFnDeep(typeOfExpr(value))) {
        return;
    }
    std::unordered_set<size_t> pendingIds;
    for (size_t frame = frameDepth;
         frame < pendingClosureCaptureFrames.size(); ++frame) {
        for (const size_t borrowId : pendingClosureCaptureFrames[frame].borrowIds) {
            pendingIds.insert(borrowId);
        }
    }
    // Carriers the returned value mentions (a plain copy, a
    // container binding, a call handing its argument back):
    // their tagged capture tokens travel with the value. A
    // closure literal's body mentions are captures of the new
    // closure, not the value being returned, so the scan does
    // not descend into one.
    std::unordered_set<std::string> carrierKeys;
    const std::function<void(const Expr*)> collect =
        [&](const Expr* current) {
            if (!current || dynamic_cast<const ClosureExpr*>(current)) {
                return;
            }
            if (const auto* ident = dynamic_cast<const IdentExpr*>(current)) {
                if (!ident->backendBindingKey.empty() &&
                    typeContainsFnDeep(typeOfExpr(current))) {
                    carrierKeys.insert(ident->backendBindingKey);
                }
                return;
            }
            if (const auto* call = dynamic_cast<const CallExpr*>(current)) {
                // A bound-result store in the return
                // value (`return bags.replace(0, Bag {
                // fs: vec[m] })`, integrasi57
                // residual): the receiver container
                // stays in this frame and only the
                // handed-back element travels, so the
                // receiver mention is not a carrier
                // the returned value holds -- its
                // envguard/adopted tokens guard the
                // container here, not the caller. The
                // stored argument still collects: a
                // carrier stored into the dying
                // container beside a returned sibling
                // keeps its escape. An extraction in
                // the return value (`return bags.pop()`,
                // `return table.remove(ref key)`,
                // integrasi59 residual) is the same
                // shape with no stored argument: the
                // container stays in this frame and
                // only the extracted element travels,
                // so its receiver mention is not a
                // carrier the returned value holds
                // either. A carrier that also travels
                // in the returned value, or one stashed
                // into a parameter container before the
                // extraction, still collects through
                // its own mention or its pending token
                // and keeps the escape.
                const auto method =
                    resolveMethodSignature(
                        call->callee.get());
                const bool extraction =
                    method.has_value() &&
                    method->isBuiltin &&
                    ((method->name == "pop" &&
                      (method->receiverType.name ==
                           "Vec" ||
                       method->receiverType.name ==
                           "Queue")) ||
                     (method->name == "remove" &&
                      method->receiverType.name ==
                          "Map"));
                if (!returnBoundStoreCalls.count(call) &&
                    !extraction) {
                    collect(call->callee.get());
                }
                // A proven helper bound-result store
                // or extraction in the return value
                // (`return stash_try(bag, ref mut
                // bags)`, `return take_pop(ref mut
                // bags)`, integrasi60 residual) is
                // the direct bound form with the
                // container named by its target
                // argument instead of the callee:
                // that argument stays in this frame
                // and only the handed-back element
                // travels, so it does not collect.
                // Every other argument still does.
                std::unordered_set<size_t>
                    provenTargets;
                if (const auto proven =
                        ownershipResult
                            .provenHelperStores.find(
                                call);
                    proven != ownershipResult
                                  .provenHelperStores
                                  .end()) {
                    const bool methodCall =
                        method.has_value();
                    for (const ProvenHelperStore&
                             store : proven->second) {
                        const size_t argIndex =
                            methodCall &&
                                    store.targetInput > 0
                                ? store.targetInput - 1
                                : store.targetInput;
                        if (!methodCall ||
                            store.targetInput > 0) {
                            provenTargets.insert(
                                argIndex);
                        }
                    }
                }
                for (size_t i = 0;
                     i < call->args.size(); ++i) {
                    if (!provenTargets.count(i)) {
                        collect(call->args[i].get());
                    }
                }
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(current)) {
                collect(member->object.get());
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(current)) {
                collect(index->object.get());
                collect(index->index.get());
            } else if (const auto* tuple =
                           dynamic_cast<const TupleExpr*>(current)) {
                for (const auto& element : tuple->elements) {
                    collect(element.get());
                }
            } else if (const auto* array =
                           dynamic_cast<const ArrayExpr*>(current)) {
                for (const auto& element : array->elements) {
                    collect(element.get());
                }
            } else if (const auto* shape =
                           dynamic_cast<const ShapeInitExpr*>(current)) {
                for (const auto& field : shape->fields) {
                    collect(field.value.get());
                }
            } else if (const auto* binary =
                           dynamic_cast<const BinaryExpr*>(current)) {
                collect(binary->left.get());
                collect(binary->right.get());
            } else if (const auto* unary =
                           dynamic_cast<const UnaryExpr*>(current)) {
                collect(unary->operand.get());
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(current)) {
                collect(borrow->target.get());
            } else if (const auto* ifExpr =
                           dynamic_cast<const IfExpr*>(current)) {
                collect(ifExpr->condition.get());
                for (const BlockStmt* block :
                     {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                    if (!block) {
                        continue;
                    }
                    for (const auto& statement : block->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(
                                    statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(current)) {
                collect(pick->value.get());
                for (const PickBranch& branch : pick->branches) {
                    if (!branch.body) {
                        continue;
                    }
                    for (const auto& statement : branch.body->statements) {
                        if (const auto* exprStmt =
                                dynamic_cast<const ExprStmt*>(
                                    statement.get())) {
                            collect(exprStmt->expr.get());
                        }
                    }
                }
            }
        };
    collect(value);
    // A maker/result aggregate returned together: the
    // derived guard roots at the maker element (or at
    // the aggregate binding itself), and that owner
    // travels with the returned value, so it does not
    // escape its owner. A guard rooting at any other
    // local (the captured text the maker views) still
    // escapes exactly as before.
    std::unordered_set<std::string> returnedRootIdentities;
    for (const std::string& key : carrierKeys) {
        returnedRootIdentities.insert("aggregate:" + key);
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey == key) {
                returnedRootIdentities.insert(
                    state.bindingIdentity);
            }
        }
    }
    for (const BorrowToken& token :
         pendingAggregateTransferTokens) {
        returnedRootIdentities.insert(
            token.rootBindingIdentity);
    }
    for (const auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        for (const BorrowToken& active : ownerState.activeBorrows) {
            if (!pendingIds.count(active.borrowId) &&
                !carrierKeys.count(active.carrierBindingKey)) {
                continue;
            }
            if (returnedRootIdentities.count(
                    active.rootBindingIdentity)) {
                continue;
            }
            if (tokenRootIsParameterOrStatic(active)) {
                continue;
            }
            reportedEscapeOwnerIdentities.insert(
                active.rootBindingIdentity);
            if (active.moveCarrierCapture) {
                reportError(
                    node,
                    "This closure escapes its owner: it holds a view "
                    "of `" +
                        active.rootName +
                        "` (a `move` capture copies the view, not "
                        "the owner), so it cannot be returned where "
                        "it may be called after `" +
                        active.rootName +
                        "` is gone. Hint: capture the owning value "
                        "itself with `move`, or keep the closure in "
                        "the function that owns `" +
                        active.rootName + "`.");
                return;
            }
            reportError(
                node,
                "This borrow-capture closure escapes its owner: it "
                "cannot be returned where it may be called after `" +
                    active.rootName +
                    "` is gone. Hint: write `move |...| ...` to take "
                    "ownership of the captures, or keep the closure "
                    "in the function that owns `" +
                    active.rootName + "`.");
            return;
        }
    }
    for (const auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        (void)ownerDepth;
        if (!pendingIds.count(orphan.borrowId) &&
            !carrierKeys.count(orphan.carrierBindingKey)) {
            continue;
        }
        if (returnedRootIdentities.count(
                orphan.rootBindingIdentity)) {
            continue;
        }
        if (tokenRootIsParameterOrStatic(orphan)) {
            continue;
        }
        reportedEscapeOwnerIdentities.insert(
            orphan.rootBindingIdentity);
        if (orphan.moveCarrierCapture) {
            reportError(
                node,
                "This closure escapes its owner: it holds a view "
                "of `" +
                    orphan.rootName +
                    "` (a `move` capture copies the view, not the "
                    "owner), so it cannot be returned where it may "
                    "be called after `" +
                    orphan.rootName +
                    "` is gone. Hint: capture the owning value "
                    "itself with `move`, or keep the closure in "
                    "the function that owns `" +
                    orphan.rootName + "`.");
            return;
        }
        reportError(
            node,
            "This borrow-capture closure escapes its owner: it "
            "cannot be returned where it may be called after `" +
                orphan.rootName +
                "` is gone. Hint: write `move |...| ...` to take "
                "ownership of the captures, or keep the closure "
                "in the function that owns `" +
                orphan.rootName + "`.");
        return;
    }
}

bool OwnershipChecker::callResultSourceUnproven(Expr* source) const {
    auto* call = dynamic_cast<CallExpr*>(source);
    if (!call || !isBorrowCarrierType(typeOfExpr(call))) {
        return false;
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    // Exact when the callee summary is body-proven (the
    // whole may-set, however wide, even across a module
    // boundary), a builtin receiver/argument source, or a
    // static return. A conservative summary (contract
    // bound, unproven export) and a closure/foreign result
    // keep every candidate owner borrowed.
    return !callSourceInputExprs(call, signature, methodSignature)
                .has_value();
}

} // namespace claw::frontend
