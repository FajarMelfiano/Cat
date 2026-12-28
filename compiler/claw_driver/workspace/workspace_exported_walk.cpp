#include "claw_driver/workspace/workspace_borrow_provenance_internal.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <limits>
#include <set>
#include <unordered_set>
#include <utility>

namespace claw::workspace {

using namespace claw::frontend;

namespace workspace_detail {


bool ExportedSummaryWalk::plainSpanLike(const ResolvedType& type) {
    if (type.name == "Span" && !type.isView()) {
        return true;
    }
    return (type.name == "Maybe" ||
            type.name == "Result") &&
        !type.params.empty() &&
        type.params.front().name == "Span" &&
        !type.params.front().isView();
}

bool ExportedSummaryWalk::fnDeepPattern(const ResolvedType& type) {
    if (type.name == "Fn") {
        return true;
    }
    for (const ResolvedType& param : type.params) {
        if (fnDeepPattern(param)) {
            return true;
        }
    }
    return false;
}

const IdentExpr* ExportedSummaryWalk::rootIdent(const Expr* node) {
    const Expr* root = node;
    while (root) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(root)) {
            root = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           root)) {
            root = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           root)) {
            root = borrow->target.get();
        } else {
            break;
        }
    }
    return dynamic_cast<const IdentExpr*>(root);
}

const Expr* ExportedSummaryWalk::tailOf(const BlockStmt* block) {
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
}

std::vector<ExportedSummaryWalk::Candidate> ExportedSummaryWalk::candidatesOf(
    const CallExpr* call) const {
    std::vector<Candidate> out;
    if (const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(
                call->callee.get())) {
        const auto siblings =
            context.functions.find(calleeIdent->name);
        if (siblings != context.functions.end()) {
            for (const BorrowSibling& sibling :
                 siblings->second) {
                Candidate candidate;
                candidate.fn = sibling.fn;
                candidate.receiverPattern =
                    sibling.receiverPattern;
                candidate.paramPatterns =
                    sibling.paramPatterns;
                candidate.returnPattern =
                    sibling.returnPattern;
                candidate.identity = sibling.identity;
                candidate.bounds = sibling.bounds;
                out.push_back(std::move(candidate));
            }
            return out;
        }
        const auto imported =
            context.importedFunctions.find(
                calleeIdent->name);
        if (imported !=
            context.importedFunctions.end()) {
            Candidate candidate;
            candidate.isImported = true;
            candidate.returnPattern =
                imported->second.returnType;
            candidate.identity =
                imported->second.identity;
            candidate.importedWritable =
                imported->second
                    .viewReturnProvenWritableSpan;
            candidate.importedIndependent =
                imported->second
                    .tupleReturnProvenIndependent;
            out.push_back(std::move(candidate));
        }
        return out;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get())) {
        const IdentExpr* root =
            rootIdent(member->object.get());
        if (!root) {
            return out;
        }
        const auto input = inputs.find(root->name);
        if (input == inputs.end() ||
            input->second.isGeneric) {
            return out;
        }
        const std::string key =
            input->second.name + "." + member->member;
        const auto siblings = context.methods.find(key);
        if (siblings != context.methods.end()) {
            for (const BorrowSibling& sibling :
                 siblings->second) {
                Candidate candidate;
                candidate.fn = sibling.fn;
                candidate.receiverPattern =
                    sibling.receiverPattern;
                candidate.paramPatterns =
                    sibling.paramPatterns;
                candidate.returnPattern =
                    sibling.returnPattern;
                candidate.identity = sibling.identity;
                candidate.bounds = sibling.bounds;
                out.push_back(std::move(candidate));
            }
            return out;
        }
        for (const FunctionSignature& imported :
             context.importedMethods) {
            if (imported.receiverType.has_value() &&
                imported.receiverType->name ==
                    input->second.name &&
                imported.identity.size() >
                    member->member.size() &&
                imported.identity.compare(
                    imported.identity.size() -
                        member->member.size(),
                    member->member.size(), member->member) ==
                    0) {
                Candidate candidate;
                candidate.isImported = true;
                candidate.returnPattern =
                    imported.returnType;
                candidate.identity = imported.identity;
                candidate.importedWritable =
                    imported
                        .viewReturnProvenWritableSpan;
                candidate.importedIndependent =
                    imported
                        .tupleReturnProvenIndependent;
                out.push_back(std::move(candidate));
            }
        }
    }
    return out;
}


ExportedSummaryWalk ExportedSummaryWalk::forCandidate(
    const Candidate& candidate) const {
    ExportedSummaryWalk next{context};
    next.returnPattern = candidate.returnPattern;
    next.visited = visited;
    next.bounds = candidate.bounds;
    if (candidate.fn) {
        size_t paramIndex = 0;
        for (const FnParam& param :
             candidate.fn->params) {
            if (param.isSelf) {
                if (candidate.receiverPattern
                        .has_value()) {
                    next.inputs[param.name] =
                        *candidate.receiverPattern;
                }
            } else if (paramIndex <
                       candidate.paramPatterns.size()) {
                next.inputs[param.name] =
                    candidate
                        .paramPatterns[paramIndex++];
            }
        }
    }
    return next;
}


bool ExportedSummaryWalk::provenWritableSpan(const FnDecl* fn) {
    if (!fn || !fn->body ||
        !plainSpanLike(returnPattern)) {
        return false;
    }
    using Env = std::unordered_map<std::string, bool>;
    Env env;
    for (const auto& [name, pattern] : inputs) {
        (void)pattern;
        env[name] = false;
    }
    const std::function<bool(const Expr*)> classify =
        [&](const Expr* node) -> bool {
        if (!node) {
            return false;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            const auto found = env.find(ident->name);
            if (found != env.end() && found->second) {
                return true;
            }
            const auto input = inputs.find(ident->name);
            return input != inputs.end() &&
                input->second.name == "Span" &&
                input->second.viewKind == "ref mut";
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if ((calleeIdent->name == "Some" ||
                     calleeIdent->name == "Ok") &&
                    call->args.size() == 1) {
                    return classify(
                        call->args[0].get());
                }
            }
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                if (member->member == "span" ||
                    member->member == "try_span") {
                    const Expr* receiver =
                        member->object.get();
                    if (classify(receiver)) {
                        return true;
                    }
                    const IdentExpr* root =
                        rootIdent(receiver);
                    if (!root) {
                        return false;
                    }
                    const auto input =
                        inputs.find(root->name);
                    if (input != inputs.end() &&
                        input->second.viewKind ==
                            "ref mut") {
                        return true;
                    }
                    const auto found =
                        env.find(root->name);
                    return found != env.end() &&
                        found->second;
                }
            }
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                // Generic dispatch to a contract
                // method spelled `-> ref mut Span[T]`
                // (2026-12-27, option A) is proven
                // writable by the spelling; a plain
                // contract dispatch proves nothing
                // and falls through to the candidate
                // walk, which finds no body.
                const IdentExpr* root =
                    rootIdent(member->object.get());
                const auto input = root
                    ? inputs.find(root->name)
                    : inputs.end();
                if (input != inputs.end() &&
                    input->second.isGeneric) {
                    for (const BoundInfo& bound : bounds) {
                        if (bound.param !=
                            input->second.name) {
                            continue;
                        }
                        const auto contractIt =
                            context.contracts.find(
                                bound.contract);
                        if (contractIt ==
                            context.contracts.end()) {
                            continue;
                        }
                        const auto methodIt =
                            contractIt->second.methods.find(
                                member->member);
                        if (methodIt !=
                                contractIt->second.methods
                                    .end() &&
                            methodIt->second
                                .contractRefMutSpanReturn) {
                            return true;
                        }
                    }
                }
            }
            const std::vector<Candidate> candidates =
                candidatesOf(call);
            if (candidates.empty()) {
                return false;
            }
            for (const Candidate& candidate :
                 candidates) {
                if (candidate.isImported) {
                    if (!candidate.importedWritable) {
                        return false;
                    }
                    continue;
                }
                if (!candidate.fn ||
                    visited.count(candidate.identity)) {
                    return false;
                }
                ExportedSummaryWalk next =
                    forCandidate(candidate);
                next.visited.insert(candidate.identity);
                if (!next.provenWritableSpan(
                        candidate.fn)) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            return classify(
                       tailOf(ifExpr->thenBlock.get())) &&
                classify(
                    tailOf(ifExpr->elseBlock.get()));
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                return false;
            }
            const bool scrutineeWritable =
                classify(pick->value.get());
            for (const PickBranch& branch :
                 pick->branches) {
                Env saved = env;
                for (const std::string& name :
                     branch.bindings) {
                    env[name] = scrutineeWritable;
                }
                const bool proven =
                    classify(tailOf(branch.body.get()));
                env = saved;
                if (!proven) {
                    return false;
                }
            }
            return true;
        }
        return false;
    };
    return walkBody<Env>(
        fn, nullptr, fn->body.get(), env,
        [&](Env& state, const std::string& name,
            const Expr* value) {
            if (!name.empty() && name != "_") {
                state[name] = value && classify(value);
            }
        },
        [](Env& state, const std::string& name) {
            state[name] = false;
        },
        [&](Env& state,
            const std::vector<std::string>& names,
            const Expr* scrutinee) {
            const bool writable =
                scrutinee && classify(scrutinee);
            for (const std::string& name : names) {
                state[name] = writable;
            }
        },
        [](Env& state, const Env& branch) {
            for (const auto& [name, value] : branch) {
                const auto found = state.find(name);
                state[name] =
                    found != state.end() &&
                    found->second && value;
            }
        },
        classify);
}
} // namespace workspace_detail

} // namespace claw::workspace
