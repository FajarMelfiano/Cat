// Alias and closure-return-source tracking for the
// last-use walker (see ownership_liveness.cpp).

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

namespace ownership_detail {


// The alias targets a binding value may point at.
// Known shapes: a borrow of a tracked owned place, a
// copy or reborrow of a known alias, an `if`/`pick`
// merge of those, a writable-Span derivation
// (`r.span()`, `pool.get_mut(id).span()`) and the
// other builtin place derivations (`get_mut` /
// `try_get_mut` / `get` / `try_get`) over a known
// receiver, a call whose proven view-return may-set
// names exactly the argument places the result may
// alias, and a call through a closure literal whose
// return sources were recorded at its binding. A
// parameter/static place, an unproven call, or any
// other shape is unknown and stays escaping: the
// checker tags the stored closure's guard on the
// same ultimate roots (successorUltimateRoots), so
// tracked here must imply a clone guard there.
LastUseWalker::AliasInfo LastUseWalker::aliasInfoOfPlace(const Expr* node) const {
    AliasInfo info;
    if (!node) {
        info.unknown = true;
        return info;
    }
    if (isOwnedPlace(node)) {
        const IdentExpr* root = placeRootIdent(node);
        info.rootKeys.insert(root->backendBindingKey);
        return info;
    }
    if (const IdentExpr* root = placeRootIdent(node)) {
        const auto found = aliasByName.find(root->name);
        if (found != aliasByName.end()) {
            return found->second;
        }
        info.unknown = true;
        return info;
    }
    // A place rooted at a call (`pool.get_mut(id).fs`):
    // the call result's own alias targets.
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(node)) {
        return aliasInfoOfValue(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(node)) {
        return aliasInfoOfValue(index->object.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(node)) {
        return aliasInfoOfValue(borrow->target.get());
    }
    return aliasInfoOfValue(node);
}


LastUseWalker::AliasInfo LastUseWalker::aliasInfoOfValue(const Expr* node) const {
    AliasInfo info;
    if (!node) {
        info.unknown = true;
        return info;
    }
    if (dynamic_cast<const BorrowExpr*>(node) ||
        dynamic_cast<const MemberExpr*>(node) ||
        dynamic_cast<const IndexExpr*>(node)) {
        return aliasInfoOfPlace(node);
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(node)) {
        const ResolvedType* type =
            semantic ? semantic->lookupExprType(node)
                     : nullptr;
        if (type && (type->isView() ||
                     ownership_detail::
                         isBorrowCarrierType(*type))) {
            const auto found = aliasByName.find(ident->name);
            if (found != aliasByName.end()) {
                return found->second;
            }
            info.unknown = true;
            return info;
        }
        if (!ident->backendBindingKey.empty()) {
            info.rootKeys.insert(ident->backendBindingKey);
            return info;
        }
        info.unknown = true;
        return info;
    }
    const auto tailOf = [](const BlockStmt* block)
        -> const Expr* {
        if (!block || block->statements.empty()) {
            return nullptr;
        }
        const Stmt* last =
            block->statements.back().get();
        if (const auto* tail =
                dynamic_cast<const ExprStmt*>(last)) {
            return tail->expr.get();
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(last)) {
            return ret->value.get();
        }
        return nullptr;
    };
    const auto merge = [&](const Expr* tail) {
        const AliasInfo branch = aliasInfoOfValue(tail);
        info.rootKeys.insert(branch.rootKeys.begin(),
                             branch.rootKeys.end());
        info.unknown = info.unknown || branch.unknown;
    };
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(node)) {
        merge(tailOf(ifExpr->thenBlock.get()));
        merge(tailOf(ifExpr->elseBlock.get()));
        return info;
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(node)) {
        if (pick->branches.empty()) {
            info.unknown = true;
            return info;
        }
        for (const PickBranch& branch : pick->branches) {
            merge(tailOf(branch.body.get()));
        }
        return info;
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(node)) {
        if (!semantic) {
            info.unknown = true;
            return info;
        }
        const auto methodSignature =
            semantic->lookupMethodSignature(
                call->callee.get());
        const FunctionSignature* signature = nullptr;
        std::vector<const Expr*> inputs;
        if (methodSignature.has_value()) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            if (!member) {
                info.unknown = true;
                return info;
            }
            if (methodSignature->isBuiltin &&
                (methodSignature->name == "span" ||
                 methodSignature->name == "try_span" ||
                 methodSignature->name == "get_mut" ||
                 methodSignature->name ==
                     "try_get_mut")) {
                // The derived view aliases the
                // receiver place itself. A Span
                // derivation is a tracked successor
                // only from a proven `ref mut`
                // receiver: a shared Span's store is
                // rejected by the mutable-proof check,
                // and handing it to a `ref mut Span`
                // helper must stay escaping because
                // the checker tags no ultimate-root
                // clone for a shared token.
                if (methodSignature->name == "span" ||
                    methodSignature->name ==
                        "try_span") {
                    const ResolvedType* receiverType =
                        semantic->lookupExprType(
                            member->object.get());
                    if (!receiverType ||
                        receiverType->viewKind !=
                            "ref mut") {
                        info.unknown = true;
                        return info;
                    }
                }
                return aliasInfoOfPlace(
                    member->object.get());
            }
            signature = &methodSignature->function;
            inputs.push_back(member->object.get());
        } else {
            signature = semantic->lookupCallableSignature(
                call->callee.get());
        }
        for (const auto& arg : call->args) {
            inputs.push_back(arg.get());
        }
        // A plain `Span` (or `Maybe[Span]`) returned
        // from a call is a tracked successor only
        // with a body proof that every return path
        // derives it from a unique mutable source
        // (the exported signature flag, the local
        // declaration precompute, or a recorded
        // closure literal); without that proof it may
        // be a shared view and stays escaping, exactly
        // as a plain Span parameter does. A shared
        // `ref` result likewise cannot be a store
        // successor. `ref mut` / `Maybe[ref mut]` /
        // `Result[ref mut, _]` results alias a
        // successor place the checker can tag.
        const ResolvedType* resultType =
            semantic->lookupExprType(node);
        const bool plainSpanResult =
            resultType &&
            ((resultType->name == "Span" &&
              !resultType->isView()) ||
             ((resultType->name == "Maybe" ||
               resultType->name == "Result") &&
              !resultType->params.empty() &&
              resultType->params.front().name ==
                  "Span" &&
              !resultType->params.front().isView()));
        bool provenWritableSpan = false;
        if (plainSpanResult && signature &&
            (signature->viewReturnProvenWritableSpan ||
             (writableSpanIdentities &&
              writableSpanIdentities->count(
                  signature->identity)))) {
            provenWritableSpan = true;
        }
        if (plainSpanResult && !provenWritableSpan) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    closureReturnSourcesByName.find(
                        calleeIdent->name);
                provenWritableSpan =
                    found !=
                        closureReturnSourcesByName
                            .end() &&
                    found->second.writableSpanKnown &&
                    found->second.writableSpan;
            }
        }
        const bool successorResult =
            resultType &&
            (resultType->viewKind == "ref mut" ||
             provenWritableSpan ||
             ((resultType->name == "Maybe" ||
               resultType->name == "Result") &&
              !resultType->params.empty() &&
              resultType->params.front().viewKind ==
                  "ref mut"));
        if (!successorResult) {
            info.unknown = true;
            return info;
        }
        if (signature &&
            !signature->externalInfo.has_value() &&
            signature->viewReturnSourceProven &&
            signature->hasViewReturnSourceSummary() &&
            !signature->viewReturnSources().empty()) {
            for (const size_t source :
                 signature->viewReturnSources()) {
                if (source >= inputs.size()) {
                    info.unknown = true;
                    continue;
                }
                merge(inputs[source]);
            }
            return info;
        }
        if (const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get())) {
            const auto found =
                closureReturnSourcesByName.find(
                    calleeIdent->name);
            if (found !=
                    closureReturnSourcesByName.end() &&
                !found->second.unknown &&
                !found->second.sources.empty()) {
                for (const size_t source :
                     found->second.sources) {
                    if (source >= call->args.size()) {
                        info.unknown = true;
                        continue;
                    }
                    merge(call->args[source].get());
                }
                return info;
            }
        }
        info.unknown = true;
        return info;
    }
    info.unknown = true;
    return info;
}


// The parameter indices a closure literal's result may
// alias, or unknown when any return path is unproven.
LastUseWalker::ClosureReturnSources LastUseWalker::closureReturnSourcesOf(
    const ClosureExpr* closure) const {
    ClosureReturnSources result;
    if (!closure) {
        result.unknown = true;
        return result;
    }
    std::vector<std::string> params;
    for (const ClosureParam& param : closure->params) {
        params.push_back(param.name);
    }
    const std::function<void(const Expr*)> classify =
        [&](const Expr* node) {
            if (!node || result.unknown) {
                if (!node) {
                    result.unknown = true;
                }
                return;
            }
            const IdentExpr* root = placeRootIdent(node);
            if (root &&
                (dynamic_cast<const IdentExpr*>(node) ||
                 dynamic_cast<const BorrowExpr*>(node) ||
                 dynamic_cast<const MemberExpr*>(node) ||
                 dynamic_cast<const IndexExpr*>(node))) {
                const auto found = std::find(
                    params.begin(), params.end(),
                    root->name);
                if (found == params.end()) {
                    result.unknown = true;
                    return;
                }
                result.sources.insert(
                    static_cast<size_t>(
                        found - params.begin()));
                return;
            }
            if (const auto* ifExpr =
                    dynamic_cast<const IfExpr*>(node)) {
                const auto tailOf =
                    [](const BlockStmt* block)
                    -> const Expr* {
                    if (!block ||
                        block->statements.size() != 1) {
                        return nullptr;
                    }
                    const auto* tail =
                        dynamic_cast<const ExprStmt*>(
                            block->statements.back()
                                .get());
                    return tail ? tail->expr.get()
                                : nullptr;
                };
                classify(tailOf(ifExpr->thenBlock.get()));
                classify(tailOf(ifExpr->elseBlock.get()));
                return;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                if (!semantic) {
                    result.unknown = true;
                    return;
                }
                const auto methodSignature =
                    semantic->lookupMethodSignature(
                        call->callee.get());
                if (methodSignature.has_value()) {
                    const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get());
                    if (member &&
                        methodSignature->isBuiltin &&
                        (methodSignature->name ==
                             "span" ||
                         methodSignature->name ==
                             "try_span" ||
                         methodSignature->name ==
                             "get" ||
                         methodSignature->name ==
                             "get_mut" ||
                         methodSignature->name ==
                             "try_get" ||
                         methodSignature->name ==
                             "try_get_mut")) {
                        classify(member->object.get());
                        return;
                    }
                }
                const FunctionSignature* signature =
                    methodSignature.has_value()
                        ? &methodSignature->function
                        : semantic
                              ->lookupCallableSignature(
                                  call->callee.get());
                std::vector<const Expr*> inputs;
                if (methodSignature.has_value()) {
                    const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get());
                    if (!member) {
                        result.unknown = true;
                        return;
                    }
                    inputs.push_back(
                        member->object.get());
                }
                for (const auto& arg : call->args) {
                    inputs.push_back(arg.get());
                }
                if (signature &&
                    !signature->externalInfo
                         .has_value() &&
                    signature
                        ->viewReturnSourceProven &&
                    signature
                        ->hasViewReturnSourceSummary() &&
                    !signature->viewReturnSources()
                         .empty()) {
                    for (const size_t source :
                         signature
                             ->viewReturnSources()) {
                        if (source >= inputs.size()) {
                            result.unknown = true;
                            return;
                        }
                        classify(inputs[source]);
                    }
                    return;
                }
                // `Some(x)` / `Ok(x)` payload wrap.
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    if ((calleeIdent->name == "Some" ||
                         calleeIdent->name == "Ok") &&
                        call->args.size() == 1) {
                        classify(call->args[0].get());
                        return;
                    }
                }
                result.unknown = true;
                return;
            }
            result.unknown = true;
        };
    // Only a single-tail body proves the alias: a
    // body with other statements could also store
    // through the parameter place into a captured
    // container before returning it, and that escape
    // has no summary here.
    if (closure->bodyExpr) {
        classify(closure->bodyExpr.get());
    } else if (closure->bodyBlock &&
               closure->bodyBlock->statements.size() ==
                   1) {
        const Stmt* only =
            closure->bodyBlock->statements.front().get();
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(only)) {
            classify(ret->value.get());
        } else if (const auto* tail =
                       dynamic_cast<const ExprStmt*>(
                           only)) {
            classify(tail->expr.get());
        } else {
            result.unknown = true;
        }
    } else {
        result.unknown = true;
    }
    if (result.sources.empty()) {
        result.unknown = true;
    }
    // Writable proof for a plain-Span result: the
    // same single-tail body, classified for a unique
    // mutable derivation. A body with other
    // statements stays unproven here exactly as its
    // alias sources do.
    const std::function<bool(const Expr*)>
        classifyWritable = [&](const Expr* node) -> bool {
        if (!node || !semantic) {
            return false;
        }
        const ResolvedType* type =
            semantic->lookupExprType(node);
        if (!type ||
            !((type->name == "Span" &&
               !type->isView()) ||
              ((type->name == "Maybe" ||
                type->name == "Result") &&
               !type->params.empty() &&
               type->params.front().name == "Span" &&
               !type->params.front().isView()))) {
            return false;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if ((calleeIdent->name == "Some" ||
                     calleeIdent->name == "Ok") &&
                    call->args.size() == 1) {
                    return classifyWritable(
                        call->args[0].get());
                }
                const auto found =
                    closureReturnSourcesByName.find(
                        calleeIdent->name);
                if (found !=
                    closureReturnSourcesByName.end()) {
                    return found->second
                               .writableSpanKnown &&
                        found->second.writableSpan;
                }
            }
            const auto methodSignature =
                semantic->lookupMethodSignature(
                    call->callee.get());
            if (methodSignature.has_value() &&
                methodSignature->isBuiltin &&
                (methodSignature->name == "span" ||
                 methodSignature->name ==
                     "try_span")) {
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                if (!member) {
                    return false;
                }
                const ResolvedType* receiverType =
                    semantic->lookupExprType(
                        member->object.get());
                if (receiverType &&
                    receiverType->viewKind ==
                        "ref mut") {
                    return true;
                }
                if (const IdentExpr* root =
                        placeRootIdent(
                            member->object.get())) {
                    for (const ClosureParam& param :
                         closure->params) {
                        if (param.name == root->name &&
                            param.type &&
                            param.type->viewKind ==
                                "ref mut") {
                            return true;
                        }
                    }
                }
                return classifyWritable(
                    member->object.get());
            }
            const FunctionSignature* signature =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : semantic->lookupCallableSignature(
                          call->callee.get());
            return signature &&
                (signature
                     ->viewReturnProvenWritableSpan ||
                 (writableSpanIdentities &&
                  writableSpanIdentities->count(
                      signature->identity)));
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            const auto tailOf =
                [](const BlockStmt* block)
                -> const Expr* {
                if (!block ||
                    block->statements.size() != 1) {
                    return nullptr;
                }
                const auto* tail =
                    dynamic_cast<const ExprStmt*>(
                        block->statements.back().get());
                return tail ? tail->expr.get()
                            : nullptr;
            };
            return classifyWritable(
                       tailOf(ifExpr->thenBlock.get())) &&
                classifyWritable(
                    tailOf(ifExpr->elseBlock.get()));
        }
        return false;
    };
    const Expr* tail = nullptr;
    if (closure->bodyExpr) {
        tail = closure->bodyExpr.get();
    } else if (closure->bodyBlock &&
               closure->bodyBlock->statements.size() ==
                   1) {
        const Stmt* only =
            closure->bodyBlock->statements.front().get();
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(only)) {
            tail = ret->value.get();
        } else if (const auto* exprStmt =
                       dynamic_cast<const ExprStmt*>(
                           only)) {
            tail = exprStmt->expr.get();
        }
    }
    result.writableSpanKnown = true;
    result.writableSpan =
        tail && classifyWritable(tail);
    return result;
}


void LastUseWalker::recordClosureReturnSources(const std::string& name,
                                const Expr* value) {
    if (name.empty() || name == "_") {
        return;
    }
    const ResolvedType* valueType =
        semantic && value
            ? semantic->lookupExprType(value)
            : nullptr;
    if (!valueType || valueType->name != "Fn") {
        return;
    }
    ClosureReturnSources incoming;
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(value)) {
        incoming = closureReturnSourcesOf(closure);
    } else if (const auto* ident =
                   dynamic_cast<const IdentExpr*>(value)) {
        const auto found =
            closureReturnSourcesByName.find(ident->name);
        if (found != closureReturnSourcesByName.end()) {
            incoming = found->second;
        } else {
            incoming.unknown = true;
        }
    } else {
        incoming.unknown = true;
    }
    ClosureReturnSources& slot =
        closureReturnSourcesByName[name];
    slot.sources.insert(incoming.sources.begin(),
                        incoming.sources.end());
    slot.unknown = slot.unknown || incoming.unknown;
    if (!slot.writableSpanKnown) {
        slot.writableSpanKnown =
            incoming.writableSpanKnown;
        slot.writableSpan = incoming.writableSpan;
    } else {
        slot.writableSpan = slot.writableSpan &&
            incoming.writableSpanKnown &&
            incoming.writableSpan;
    }
}


void LastUseWalker::recordAlias(const std::string& name,
                 const AliasInfo& info) {
    AliasInfo& slot = aliasByName[name];
    slot.rootKeys.insert(info.rootKeys.begin(),
                         info.rootKeys.end());
    slot.unknown = slot.unknown || info.unknown;
}


void LastUseWalker::recordUnknownAlias(const std::string& name) {
    if (!name.empty() && name != "_") {
        aliasByName[name].unknown = true;
    }
}

} // namespace ownership_detail

} // namespace claw::frontend
