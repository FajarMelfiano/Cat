#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

namespace {

// A plain Span value, possibly wrapped in the
// Maybe/Result a `try_span` derivation returns. A
// `ref mut Span` view already carries its proof in the
// type and is not this summary's subject.
bool isPlainSpanLikeType(const ResolvedType& type) {
    if (type.name == "Span" && !type.isView()) {
        return true;
    }
    return (type.name == "Maybe" ||
            type.name == "Result") &&
        !type.params.empty() &&
        type.params.front().name == "Span" &&
        !type.params.front().isView();
}

} // namespace

bool OwnershipChecker::spanReturnBodyProvenWritable(
    const std::vector<
        std::pair<std::string, std::string>>& params,
    const Expr* bodyExpr, const BlockStmt* bodyBlock,
    std::set<std::string>& visited) const {
    (void)visited;
    std::unordered_map<std::string, bool> writable;
    std::unordered_map<std::string, std::string>
        paramViewKinds;
    for (const auto& [param, viewKind] : params) {
        writable[param] = false;
        paramViewKinds[param] = viewKind;
    }
    bool sawReturn = false;
    bool allReturnsProven = true;

    // The proof walk, the value classifier, and the
    // expression scan are mutually recursive: a branch
    // expression anywhere (statement, binding value,
    // call argument, return value) may contain an
    // explicit `return` or an assignment that changes
    // what a later return yields, and every such path
    // must be classified, not only the tail shape.
    // (Integrasi41 audit: statement `if`/`pick` parse as
    // expression statements, so a walk that only
    // recursed into IfStmt/PickStmt never saw a shared
    // return or a shared assignment inside them, and a
    // contract implementation could promise a writable
    // Span while returning a shared derivation.)
    std::function<bool(const Expr*)> classify;
    std::function<void(const BlockStmt*, bool,
                       std::set<std::string>*)>
        walk;
    std::function<void(const Expr*)> scanExpr;

    struct Snapshot {
        std::unordered_map<std::string, bool> writable;
    };
    const auto snapshot = [&]() {
        return Snapshot{writable};
    };
    const auto restore = [&](const Snapshot& saved) {
        writable = saved.writable;
    };
    const auto mergeInto = [&](const Snapshot& branch) {
        for (const auto& [name, value] : branch.writable) {
            const auto found = writable.find(name);
            writable[name] =
                found != writable.end() && found->second &&
                value;
        }
    };
    // Merge exhaustive alternatives (both `if`
    // branches, every `pick` branch): a name is proven
    // afterwards exactly when every alternative leaves
    // it proven, even when it was unproven before and
    // each branch assigns a proven derivation.
    const auto mergeAlternatives =
        [&](const Snapshot& base,
            const std::vector<Snapshot>& branches) {
            std::set<std::string> names;
            for (const auto& [name, value] : base.writable) {
                (void)value;
                names.insert(name);
            }
            for (const Snapshot& branch : branches) {
                for (const auto& [name, value] :
                     branch.writable) {
                    (void)value;
                    names.insert(name);
                }
            }
            writable.clear();
            for (const std::string& name : names) {
                bool proven = !branches.empty();
                for (const Snapshot& branch : branches) {
                    const auto found =
                        branch.writable.find(name);
                    proven = proven &&
                        found != branch.writable.end() &&
                        found->second;
                }
                writable[name] = proven;
            }
        };
    // A binding declared inside a nested block shadows
    // any outer binding of the same name only for that
    // block: restore the outer proof state for every
    // name the block bound, while assignments to outer
    // bindings keep their (merged) effect.
    const auto restoreBound =
        [&](const Snapshot& base,
            const std::set<std::string>& bound) {
            for (const std::string& name : bound) {
                const auto found = base.writable.find(name);
                if (found == base.writable.end()) {
                    writable.erase(name);
                } else {
                    writable[name] = found->second;
                }
            }
        };

    classify = [&](const Expr* node) -> bool {
        if (!node) {
            return false;
        }
        // No plain-Span type gate here: a return value in
        // a branch carries type Never in sema's records,
        // and the derivation shape below is the proof.
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            const auto found = writable.find(ident->name);
            if (found != writable.end() && found->second) {
                return true;
            }
            // A `ref mut Span` parameter copied into the
            // plain return keeps its unique mutable
            // proof; a plain Span parameter does not.
            const ResolvedType type = typeOfExpr(node);
            return type.isView() &&
                type.viewKind == "ref mut";
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                if ((calleeIdent->name == "Some" ||
                     calleeIdent->name == "Ok") &&
                    call->args.size() == 1) {
                    return classify(call->args[0].get());
                }
            }
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            if (methodSignature.has_value() &&
                methodSignature->isBuiltin &&
                (methodSignature->name == "span" ||
                 methodSignature->name == "try_span")) {
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                if (!member) {
                    return false;
                }
                const Expr* receiver =
                    member->object.get();
                // The derivation is writable exactly when
                // the receiver is the unique mutable view
                // of its owner: a `ref mut` place, a
                // proven writable Span (sub-span), or a
                // binding holding one. A shared `ref` or
                // an owned container's own Span is the
                // shared view and stays read-only.
                if (typeOfExpr(receiver).viewKind ==
                    "ref mut") {
                    return true;
                }
                const Expr* root = receiver;
                while (root) {
                    if (const auto* memberNode =
                            dynamic_cast<const MemberExpr*>(
                                root)) {
                        root = memberNode->object.get();
                    } else if (const auto* indexNode =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       root)) {
                        root = indexNode->object.get();
                    } else if (const auto* borrowNode =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       root)) {
                        root = borrowNode->target.get();
                    } else {
                        break;
                    }
                }
                if (const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(
                            root)) {
                    const auto kind =
                        paramViewKinds.find(rootIdent->name);
                    if (kind != paramViewKinds.end() &&
                        kind->second == "ref mut") {
                        return true;
                    }
                }
                return classify(receiver);
            }
            return callReturnsProvenWritableSpan(call);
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
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            // A branch may `return` before its tail; the
            // walk records every explicit return, and
            // the tail value is classified separately.
            bool proven = true;
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                restore(base);
                walk(branch, false, &bound);
                proven = proven &&
                    classify(tailOf(branch));
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return proven;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                return false;
            }
            // A payload binding of a proven writable
            // Maybe[Span] scrutinee holds that Span.
            const bool scrutineeWritable =
                classify(pick->value.get());
            bool proven = true;
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const PickBranch& branch : pick->branches) {
                restore(base);
                bound.insert(branch.bindings.begin(),
                             branch.bindings.end());
                for (const std::string& name :
                     branch.bindings) {
                    writable[name] = scrutineeWritable;
                }
                walk(branch.body.get(), false, &bound);
                proven = proven &&
                    classify(tailOf(branch.body.get()));
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return proven;
        }
        return false;
    };

    const auto recordBinding =
        [&](const std::string& name, const Expr* value) {
            if (name.empty() || name == "_") {
                return;
            }
            writable[name] =
                value && classify(value);
        };

    walk = [&](const BlockStmt* block, bool tailIsReturn,
               std::set<std::string>* boundOut) {
        if (!block) {
            return;
        }
        const auto noteBound = [&](const std::string& name) {
            if (boundOut && !name.empty() && name != "_") {
                boundOut->insert(name);
            }
        };
        // Walk one conditional branch and merge its
        // assignment effects back (a name stays proven
        // only when it was proven before and the branch
        // keeps it proven), restoring shadowed names.
        const auto walkBranch =
            [&](const BlockStmt* branch, bool branchTail) {
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(branch, branchTail, &bound);
                const Snapshot after = snapshot();
                restore(base);
                mergeInto(after);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        // Exhaustive alternatives: merge with
        // mergeAlternatives so a both-branch proven
        // assignment proves the name afterwards.
        const auto walkAlternatives =
            [&](const BlockStmt* thenBlock,
                const BlockStmt* elseBlock, bool branchTail) {
                const Snapshot base = snapshot();
                std::vector<Snapshot> branches;
                std::set<std::string> bound;
                for (const BlockStmt* branch :
                     {thenBlock, elseBlock}) {
                    restore(base);
                    walk(branch, branchTail, &bound);
                    branches.push_back(snapshot());
                }
                restore(base);
                mergeAlternatives(base, branches);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        const auto walkPickAlternatives =
            [&](const std::vector<PickBranch>& pickBranches,
                bool scrutineeWritable, bool branchTail) {
                const Snapshot base = snapshot();
                std::vector<Snapshot> branches;
                std::set<std::string> bound;
                for (const PickBranch& branch :
                     pickBranches) {
                    restore(base);
                    bound.insert(branch.bindings.begin(),
                                 branch.bindings.end());
                    for (const std::string& name :
                         branch.bindings) {
                        writable[name] = scrutineeWritable;
                    }
                    walk(branch.body.get(), branchTail,
                         &bound);
                    branches.push_back(snapshot());
                }
                restore(base);
                if (!branches.empty()) {
                    mergeAlternatives(base, branches);
                }
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            };
        for (size_t i = 0; i < block->statements.size();
             ++i) {
            const Stmt* statement =
                block->statements[i].get();
            const bool last =
                i + 1 == block->statements.size();
            if (const auto* binding =
                    dynamic_cast<const BindingStmt*>(
                        statement)) {
                scanExpr(binding->value.get());
                if (binding->tuplePattern) {
                    const std::function<void(
                        const PickPattern*)>
                        markUnknown =
                            [&](const PickPattern* pattern) {
                                if (!pattern) {
                                    return;
                                }
                                if (pattern->kind ==
                                    PickPatternKind::
                                        Binding) {
                                    writable[pattern->name] =
                                        false;
                                    noteBound(pattern->name);
                                }
                                for (const auto& element :
                                     pattern->elements) {
                                    markUnknown(
                                        element.get());
                                }
                            };
                    markUnknown(
                        binding->tuplePattern.get());
                } else {
                    noteBound(binding->name);
                    recordBinding(binding->name,
                                  binding->value.get());
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               statement)) {
                scanExpr(assign->value.get());
                if (const auto* target =
                        dynamic_cast<const IdentExpr*>(
                            assign->target.get())) {
                    recordBinding(target->name,
                                  assign->value.get());
                }
            } else if (const auto* tryStmt =
                           dynamic_cast<const TryStmt*>(
                               statement)) {
                scanExpr(tryStmt->expr.get());
                noteBound(tryStmt->name);
                writable[tryStmt->name] =
                    tryStmt->expr &&
                    classify(tryStmt->expr.get());
                walkBranch(tryStmt->failBlock.get(), false);
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               statement)) {
                scanExpr(ret->value.get());
                sawReturn = true;
                allReturnsProven = allReturnsProven &&
                    classify(ret->value.get());
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(
                               statement)) {
                // Statement `if`/`pick` arrive here as
                // branch expressions: their explicit
                // returns and assignments are proof
                // paths exactly like IfStmt/PickStmt.
                if (const auto* ifExpr =
                        dynamic_cast<const IfExpr*>(
                            exprStmt->expr.get())) {
                    scanExpr(ifExpr->condition.get());
                    walkAlternatives(ifExpr->thenBlock.get(),
                                     ifExpr->elseBlock.get(),
                                     last && tailIsReturn);
                } else if (const auto* pickExpr =
                               dynamic_cast<const PickExpr*>(
                                   exprStmt->expr.get())) {
                    scanExpr(pickExpr->value.get());
                    const bool scrutineeWritable =
                        pickExpr->value &&
                        classify(pickExpr->value.get());
                    walkPickAlternatives(
                        pickExpr->branches,
                        scrutineeWritable,
                        last && tailIsReturn);
                } else {
                    scanExpr(exprStmt->expr.get());
                    if (last && tailIsReturn) {
                        sawReturn = true;
                        allReturnsProven =
                            allReturnsProven &&
                            classify(exprStmt->expr.get());
                    }
                }
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(
                               statement)) {
                scanExpr(ifStmt->condition.get());
                walkAlternatives(ifStmt->thenBlock.get(),
                                 ifStmt->elseBlock.get(),
                                 last && tailIsReturn);
            } else if (const auto* pickStmt =
                           dynamic_cast<const PickStmt*>(
                               statement)) {
                scanExpr(pickStmt->value.get());
                const bool scrutineeWritable =
                    pickStmt->value &&
                    classify(pickStmt->value.get());
                walkPickAlternatives(pickStmt->branches,
                                     scrutineeWritable,
                                     last && tailIsReturn);
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(
                               statement)) {
                scanExpr(loop->condition.get());
                walkBranch(loop->body.get(), false);
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(
                               statement)) {
                scanExpr(scan->iterable.get());
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                bound.insert(scan->itemName);
                if (!scan->indexName.empty()) {
                    bound.insert(scan->indexName);
                }
                writable[scan->itemName] = false;
                if (!scan->indexName.empty()) {
                    writable[scan->indexName] = false;
                }
                walk(scan->body.get(), false, &bound);
                const Snapshot after = snapshot();
                restore(base);
                mergeInto(after);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* scoped =
                           dynamic_cast<const ScopeStmt*>(
                               statement)) {
                // Assignments to outer bindings persist;
                // bindings declared in the scope shadow
                // only inside it.
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(scoped->body.get(),
                     last && tailIsReturn, &bound);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* blockStmt =
                           dynamic_cast<const BlockStmt*>(
                               statement)) {
                const Snapshot base = snapshot();
                std::set<std::string> bound;
                walk(blockStmt, last && tailIsReturn,
                     &bound);
                restoreBound(base, bound);
                if (boundOut) {
                    boundOut->insert(bound.begin(),
                                     bound.end());
                }
            } else if (const auto* raw =
                           dynamic_cast<const RawStmt*>(
                               statement)) {
                walkBranch(raw->body.get(), false);
            }
        }
    };
    // Scan an expression for branch blocks that may
    // `return` or assign before the expression yields
    // its value (a return inside a call argument or a
    // condition is still a return path of this
    // function). Closure bodies are a later call, not
    // this function's return paths, and are not scanned.
    scanExpr = [&](const Expr* node) {
        if (!node) {
            return;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            scanExpr(ifExpr->condition.get());
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(),
                  ifExpr->elseBlock.get()}) {
                restore(base);
                walk(branch, false, &bound);
                branches.push_back(snapshot());
            }
            restore(base);
            mergeAlternatives(base, branches);
            restoreBound(base, bound);
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            scanExpr(pick->value.get());
            const Snapshot base = snapshot();
            std::vector<Snapshot> branches;
            std::set<std::string> bound;
            for (const PickBranch& branch : pick->branches) {
                restore(base);
                bound.insert(branch.bindings.begin(),
                             branch.bindings.end());
                for (const std::string& name :
                     branch.bindings) {
                    writable[name] = false;
                }
                walk(branch.body.get(), false, &bound);
                branches.push_back(snapshot());
            }
            restore(base);
            if (!branches.empty()) {
                mergeAlternatives(base, branches);
            }
            restoreBound(base, bound);
            return;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            scanExpr(call->callee.get());
            for (const auto& arg : call->args) {
                scanExpr(arg.get());
            }
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(node)) {
            scanExpr(binary->left.get());
            scanExpr(binary->right.get());
            return;
        }
        if (const auto* unary =
                dynamic_cast<const UnaryExpr*>(node)) {
            scanExpr(unary->operand.get());
            return;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(node)) {
            scanExpr(member->object.get());
            return;
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(node)) {
            scanExpr(index->object.get());
            scanExpr(index->index.get());
            return;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(node)) {
            scanExpr(borrow->target.get());
            return;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) {
                scanExpr(element.get());
            }
            return;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(node)) {
            for (const auto& element : array->elements) {
                scanExpr(element.get());
            }
            return;
        }
        if (const auto* shapeInit =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shapeInit->fields) {
                scanExpr(field.value.get());
            }
            return;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(node)) {
            for (const auto& part : fstring->parts) {
                scanExpr(part.expr.get());
            }
            return;
        }
    };
    if (bodyExpr) {
        scanExpr(bodyExpr);
        sawReturn = true;
        allReturnsProven = classify(bodyExpr) &&
            allReturnsProven;
    }
    walk(bodyBlock, true, nullptr);
    return sawReturn && allReturnsProven;
}

bool OwnershipChecker::callReturnsProvenWritableSpan(
    const CallExpr* call) const {
    if (!call) {
        return false;
    }
    // No result-type gate: a forwarding return in a
    // branch carries type Never; the callee signature's
    // declared return type is checked below instead.
    if (const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(
                call->callee.get())) {
        const auto found =
            closureWritableSpanByName.find(
                calleeIdent->name);
        if (found != closureWritableSpanByName.end()) {
            return found->second;
        }
    }
    if (const auto* literal =
            dynamic_cast<const ClosureExpr*>(
                call->callee.get())) {
        std::vector<std::pair<std::string, std::string>>
            params;
        for (const ClosureParam& param : literal->params) {
            params.push_back(
                {param.name,
                 param.type ? param.type->viewKind
                            : std::string{}});
        }
        for (const ClosureCapture& capture :
             literal->captures) {
            const auto found =
                varStates.find(capture.name);
            params.push_back(
                {capture.name,
                 capture.isMutable ||
                         (found != varStates.end() &&
                          found->second.type
                                  ->viewKind ==
                              "ref mut")
                     ? std::string{"ref mut"}
                     : std::string{}});
        }
        std::set<std::string> visited;
        return spanReturnBodyProvenWritable(
            params, literal->bodyExpr.get(),
            literal->bodyBlock.get(), visited);
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    std::optional<MethodSignature> methodSignature;
    if (!signature) {
        methodSignature =
            resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value()) {
            signature = &methodSignature->function;
        }
    }
    if (!signature ||
        !isPlainSpanLikeType(signature->returnType)) {
        return false;
    }
    if (signature->viewReturnProvenWritableSpan) {
        // An imported declaration's exported body proof,
        // or a contract dispatch spelled
        // `-> ref mut Span[T]` (2026-12-27, option A):
        // the generic-bound signature has no defining
        // identity or body here, and the spelling is
        // exactly the proof every implementation is
        // checked against. A plain contract dispatch
        // keeps the flag false and stays read-only.
        return true;
    }
    if (signature->identity.empty()) {
        return false;
    }
    if (signature->externalInfo.has_value()) {
        return false;
    }
    if (writableSpanIdentities.count(
            signature->identity)) {
        return true;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end() ||
        !declIt->second->body) {
        return false;
    }
    if (!writableSpanAnalysisStack
             .insert(signature->identity)
             .second) {
        return false;
    }
    std::vector<std::pair<std::string, std::string>>
        params;
    for (const FnParam& param : declIt->second->params) {
        params.push_back(
            {param.name,
             param.type ? param.type->viewKind
                        : std::string{}});
    }
    std::set<std::string> visited;
    const bool proven = spanReturnBodyProvenWritable(
        params, nullptr, declIt->second->body.get(),
        visited);
    writableSpanAnalysisStack.erase(signature->identity);
    return proven;
}

void OwnershipChecker::computeWritableSpanIdentities() {
    writableSpanIdentities.clear();
    std::vector<std::string> candidates;
    for (const auto& [identity, decl] :
         fnDeclsByIdentity) {
        if (!decl || !decl->body) {
            continue;
        }
        const FunctionSignature* signature =
            semantic
                ? semantic->lookupFunctionSignature(decl)
                : nullptr;
        if (!signature ||
            !isPlainSpanLikeType(signature->returnType)) {
            continue;
        }
        candidates.push_back(identity);
        writableSpanIdentities.insert(identity);
    }
    // Greatest fixpoint: start optimistic so recursive
    // forwarding (`return view_of(fs, depth - 1)`)
    // proves by induction on the base case, then drop
    // every candidate whose body derivation fails
    // until stable. A candidate that only ever recurses
    // never produces a Span, so keeping it is harmless;
    // a shared-source base case removes itself and then
    // everything forwarding to it.
    bool changed = true;
    while (changed) {
        changed = false;
        for (const std::string& identity : candidates) {
            if (!writableSpanIdentities.count(identity)) {
                continue;
            }
            const FnDecl* decl =
                fnDeclsByIdentity.at(identity);
            std::vector<std::pair<std::string, std::string>>
                params;
            for (const FnParam& param : decl->params) {
                params.push_back(
                    {param.name,
                     param.type ? param.type->viewKind
                                : std::string{}});
            }
            std::set<std::string> visited;
            writableSpanAnalysisStack.insert(identity);
            const bool proven =
                spanReturnBodyProvenWritable(
                    params, nullptr, decl->body.get(),
                    visited);
            writableSpanAnalysisStack.erase(identity);
            if (!proven) {
                writableSpanIdentities.erase(identity);
                changed = true;
            }
        }
    }
    // Contract obligation (2026-12-27, option A): an
    // implementation of a method spelled
    // `-> ref mut Span[T]` must prove the derivation
    // on every return path -- a shared source, a plain
    // Span parameter, a local owner, or one mixed
    // branch is not the unique `ref mut` derivation
    // the contract promises its callers, so the
    // implementation is rejected here instead of
    // silently downgrading dispatch to read-only.
    for (const std::string& identity : candidates) {
        if (writableSpanIdentities.count(identity)) {
            continue;
        }
        const FnDecl* decl = fnDeclsByIdentity.at(identity);
        const FunctionSignature* signature =
            semantic ? semantic->lookupFunctionSignature(decl)
                     : nullptr;
        if (!signature || !signature->contractRefMutSpanReturn) {
            continue;
        }
        reportError(
            spanOr(decl->nameSpan, decl->span),
            "Implementation of contract '" +
                signature->contractName + "' method '" +
                decl->name +
                "' does not prove the `ref mut Span` "
                "derivation the contract promises: every "
                "return path must derive the Span from a "
                "unique `ref mut` source, and a shared "
                "source, a plain `Span` parameter, a "
                "local owner, or one mixed branch does "
                "not. Hint: take the receiver (or the "
                "source parameter) as `ref mut` and "
                "return its `span()` / `span(a, b)` "
                "derivation (or the `Some` of "
                "`try_span(a, b)`) on every "
                "path -- forwarding a proven writable "
                "Span is fine -- or change the contract "
                "method to return the plain `Span[T]`, "
                "which callers may only read.",
            "CAT0109");
    }
}

void OwnershipChecker::recordClosureWritableSpan(
    const std::string& name, const Expr* value) {
    if (name.empty() || name == "_" || !value ||
        typeOfExpr(value).name != "Fn") {
        return;
    }
    bool proven = false;
    if (const auto* literal =
            dynamic_cast<const ClosureExpr*>(value)) {
        std::vector<std::pair<std::string, std::string>>
            params;
        for (const ClosureParam& param : literal->params) {
            params.push_back(
                {param.name,
                 param.type ? param.type->viewKind
                            : std::string{}});
        }
        // A capture of a `ref mut` place (`mk`
        // capturing the `ref mut` owner and
        // returning its `try_span` wrapper,
        // integrasi63 residual) is the unique
        // mutable source inside the body exactly
        // as a `ref mut` parameter is: the
        // capture guard token keeps every other
        // view of the owner out while a wrapper
        // from this closure lives, and a second
        // call while the first wrapper lives
        // conflicts with that guard. A capture
        // of a shared or owned place proves
        // nothing.
        for (const ClosureCapture& capture :
             literal->captures) {
            const auto found =
                varStates.find(capture.name);
            params.push_back(
                {capture.name,
                 capture.isMutable ||
                         (found != varStates.end() &&
                          found->second.type
                                  ->viewKind ==
                              "ref mut")
                     ? std::string{"ref mut"}
                     : std::string{}});
        }
        std::set<std::string> visited;
        proven = spanReturnBodyProvenWritable(
            params, literal->bodyExpr.get(),
            literal->bodyBlock.get(), visited);
    } else if (const auto* ident =
                   dynamic_cast<const IdentExpr*>(value)) {
        const auto found =
            closureWritableSpanByName.find(ident->name);
        proven = found != closureWritableSpanByName.end() &&
            found->second;
    }
    const auto existing =
        closureWritableSpanByName.find(name);
    closureWritableSpanByName[name] =
        existing == closureWritableSpanByName.end()
            ? proven
            : (existing->second && proven);
}

bool OwnershipChecker::exprProvenWritableSpan(
    const Expr* expr) const {
    if (!expr ||
        (!isPlainSpanLikeType(typeOfExpr(expr)) &&
         typeOfExpr(expr).name != "Never")) {
        return false;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        const auto found = varStates.find(ident->name);
        if (found != varStates.end() &&
            found->second.provenWritableSpan) {
            return true;
        }
        const ResolvedType type = typeOfExpr(expr);
        return type.isView() &&
            type.viewKind == "ref mut";
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        if (const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get())) {
            if ((calleeIdent->name == "Some" ||
                 calleeIdent->name == "Ok") &&
                call->args.size() == 1) {
                return exprProvenWritableSpan(
                    call->args[0].get());
            }
        }
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        if (methodSignature.has_value() &&
            methodSignature->isBuiltin &&
            (methodSignature->name == "span" ||
             methodSignature->name == "try_span")) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            if (!member) {
                return false;
            }
            const Expr* receiver = member->object.get();
            return typeOfExpr(receiver).viewKind ==
                    "ref mut" ||
                exprProvenWritableSpan(receiver);
        }
        return callReturnsProvenWritableSpan(call);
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
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(expr)) {
        return exprProvenWritableSpan(
                   tailOf(ifExpr->thenBlock.get())) &&
            exprProvenWritableSpan(
                tailOf(ifExpr->elseBlock.get()));
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(expr)) {
        if (pick->branches.empty()) {
            return false;
        }
        for (const PickBranch& branch : pick->branches) {
            if (!exprProvenWritableSpan(
                    tailOf(branch.body.get()))) {
                return false;
            }
        }
        return true;
    }
    return false;
}

} // namespace claw::frontend
