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
                collect(call->callee.get());
                for (const auto& arg : call->args) {
                    collect(arg.get());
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
