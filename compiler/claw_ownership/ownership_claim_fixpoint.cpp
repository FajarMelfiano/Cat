#include "claw_ownership/ownership_claim_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstdint>

namespace claw::frontend {

using namespace ownership_detail;

// Least fixpoint over the module's declarations: each
// summary starts proven-empty and only grows (roots and
// dependencies union, unknown poisons), so recursion
// through a maker converges to the claims some base
// return reaches.
void OwnershipChecker::computeFnClaimSummaries(ModuleDecl* module) {
    fnClaimSummaries.clear();
    fnClaimEventSummaries.clear();
    fnStoreClaimSummaries.clear();
    fnDeclsByIdentity.clear();
    fnMayClaim.clear();
    fnClaimRoots.clear();
    fnClaimRootsUnknown.clear();
    if (!module || !semantic) {
        return;
    }
    std::vector<FnDecl*> decls;
    for (auto& decl : module->declarations) {
        if (auto* fn = dynamic_cast<FnDecl*>(decl.get())) {
            decls.push_back(fn);
        } else if (auto* impl =
                       dynamic_cast<ImplementsDecl*>(decl.get())) {
            for (auto& method : impl->methods) {
                decls.push_back(method.get());
            }
        }
    }
    for (FnDecl* fn : decls) {
        const FunctionSignature* signature =
            semantic->lookupFunctionSignature(fn);
        if (signature && !signature->identity.empty()) {
            fnDeclsByIdentity[signature->identity] = fn;
            fnClaimSummaries[signature->identity] = Summary{};
            fnClaimEventSummaries[signature->identity] =
                Summary{};
            fnStoreClaimSummaries[signature->identity] = {};
        }
    }
    // Summaries and concrete claim roots feed each
    // other: a maker returning a scalar claimer names
    // its root only once the claimer's roots are
    // known, and the roots scan reads closure-call
    // summaries. Both only grow, so two rounds of the
    // pair of fixpoints settle the mutual dependency
    // for the shapes a body can spell.
    for (int round = 0; round < 2; ++round) {
    for (int pass = 0; pass < 32; ++pass) {
        bool changed = false;
        for (FnDecl* fn : decls) {
            const FunctionSignature* signature =
                semantic->lookupFunctionSignature(fn);
            if (!signature || signature->identity.empty() ||
                !fn->body) {
                continue;
            }
            ClaimEnv env;
            size_t inputIndex = 0;
            for (const FnParam& param : fn->params) {
                Summary symbolic;
                Summary::ClaimDep seed;
                seed.input = inputIndex;
                seed.identityPlaceholder = true;
                seed.placeholderId = "fn-param:" +
                    signature->identity + ":" + param.name;
                symbolic.paramDeps[""][0].insert(
                    std::move(seed));
                env.values[param.name] = symbolic;
                env.views[param.name] = std::nullopt;
                ++inputIndex;
            }
            std::vector<Summary> returns;
            claimEnvBlock(fn->body.get(), env, returns, 0);
            Summary merged;
            for (const Summary& part : returns) {
                unionClaimSummary(merged, part);
            }
            Summary& stored = fnClaimSummaries[signature->identity];
            changed = unionClaimSummary(stored, merged) ||
                      changed;
            // Claim event summary: every call event in
            // the body, symbolic in the inputs. Nested
            // closure bodies are not walked (their claim
            // happens when they are called, named by
            // their own summary), except an immediately
            // called literal.
            {
                Summary events;
                std::function<void(const BlockStmt*)>
                    collectBlock;
                const std::function<void(const Expr*)>
                    collectExpr = [&](const Expr* expr) {
                    if (!expr || events.unknown) {
                        return;
                    }
                    if (const auto* call =
                            dynamic_cast<const CallExpr*>(
                                expr)) {
                        const Summary event =
                            claimEventSummaryIn(call, env, 1);
                        const auto method =
                            resolveMethodSignature(
                                call->callee.get());
                        if (!event.unknown ||
                            !(method.has_value() &&
                              method->isBuiltin)) {
                            unionClaimSummary(events, event);
                        }
                        if (!dynamic_cast<
                                const ClosureExpr*>(
                                call->callee.get())) {
                            collectExpr(call->callee.get());
                        }
                        for (const auto& arg : call->args) {
                            collectExpr(arg.get());
                        }
                        return;
                    }
                    if (dynamic_cast<const ClosureExpr*>(
                            expr)) {
                        return;
                    }
                    // Implicit invocations (operator
                    // method, f-string Show, Set/Map
                    // literal Hash/Equal) are claim
                    // events of this body exactly as
                    // explicit calls are (integrasi44
                    // audit); subexpressions collect
                    // separately below.
                    unionClaimSummary(
                        events,
                        implicitClaimEventSummaryIn(
                            expr, env, 1));
                    if (const auto* binary =
                            dynamic_cast<const BinaryExpr*>(
                                expr)) {
                        collectExpr(binary->left.get());
                        collectExpr(binary->right.get());
                    } else if (const auto* unary =
                                   dynamic_cast<
                                       const UnaryExpr*>(
                                       expr)) {
                        collectExpr(unary->operand.get());
                    } else if (const auto* member =
                                   dynamic_cast<
                                       const MemberExpr*>(
                                       expr)) {
                        collectExpr(member->object.get());
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       expr)) {
                        collectExpr(index->object.get());
                        collectExpr(index->index.get());
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       expr)) {
                        collectExpr(borrow->target.get());
                    } else if (const auto* tuple =
                                   dynamic_cast<
                                       const TupleExpr*>(
                                       expr)) {
                        for (const auto& element :
                             tuple->elements) {
                            collectExpr(element.get());
                        }
                    } else if (const auto* array =
                                   dynamic_cast<
                                       const ArrayExpr*>(
                                       expr)) {
                        for (const auto& element :
                             array->elements) {
                            collectExpr(element.get());
                        }
                    } else if (const auto* shape =
                                   dynamic_cast<
                                       const ShapeInitExpr*>(
                                       expr)) {
                        for (const auto& field :
                             shape->fields) {
                            collectExpr(field.value.get());
                        }
                    } else if (const auto* fstring =
                                   dynamic_cast<
                                       const FStringExpr*>(
                                       expr)) {
                        for (const auto& part :
                             fstring->parts) {
                            collectExpr(part.expr.get());
                        }
                    } else if (const auto* ifExpr =
                                   dynamic_cast<
                                       const IfExpr*>(expr)) {
                        collectExpr(ifExpr->condition.get());
                        collectBlock(ifExpr->thenBlock.get());
                        collectBlock(ifExpr->elseBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<
                                       const PickExpr*>(expr)) {
                        collectExpr(pick->value.get());
                        for (const PickBranch& branch :
                             pick->branches) {
                            collectBlock(branch.body.get());
                        }
                    }
                };
                collectBlock = [&](const BlockStmt* block) {
                    if (!block || events.unknown) {
                        return;
                    }
                    for (const auto& stmtPtr :
                         block->statements) {
                        const Stmt* stmt = stmtPtr.get();
                        if (const auto* binding =
                                dynamic_cast<
                                    const BindingStmt*>(stmt)) {
                            collectExpr(
                                binding->value.get());
                        } else if (const auto* assign =
                                       dynamic_cast<
                                           const AssignStmt*>(
                                           stmt)) {
                            collectExpr(
                                assign->target.get());
                            collectExpr(
                                assign->value.get());
                        } else if (const auto* ret =
                                       dynamic_cast<
                                           const ReturnStmt*>(
                                           stmt)) {
                            collectExpr(ret->value.get());
                        } else if (const auto* exprStmt =
                                       dynamic_cast<
                                           const ExprStmt*>(
                                           stmt)) {
                            collectExpr(exprStmt->expr.get());
                        } else if (const auto* nested =
                                       dynamic_cast<
                                           const BlockStmt*>(
                                           stmt)) {
                            collectBlock(nested);
                        } else if (const auto* scope =
                                       dynamic_cast<
                                           const ScopeStmt*>(
                                           stmt)) {
                            collectBlock(scope->body.get());
                        } else if (const auto* ifStmt =
                                       dynamic_cast<
                                           const IfStmt*>(stmt)) {
                            collectExpr(
                                ifStmt->condition.get());
                            collectBlock(
                                ifStmt->thenBlock.get());
                            collectBlock(
                                ifStmt->elseBlock.get());
                        } else if (const auto* loop =
                                       dynamic_cast<
                                           const LoopStmt*>(
                                           stmt)) {
                            collectExpr(
                                loop->condition.get());
                            collectBlock(loop->body.get());
                        } else if (const auto* scan =
                                       dynamic_cast<
                                           const ScanStmt*>(
                                           stmt)) {
                            collectExpr(
                                scan->iterable.get());
                            collectBlock(scan->body.get());
                        } else if (const auto* tryStmt =
                                       dynamic_cast<
                                           const TryStmt*>(
                                           stmt)) {
                            collectExpr(
                                tryStmt->expr.get());
                            collectBlock(
                                tryStmt->failBlock.get());
                        } else if (const auto* pick =
                                       dynamic_cast<
                                           const PickStmt*>(
                                           stmt)) {
                            collectExpr(pick->value.get());
                            for (const PickBranch& branch :
                                 pick->branches) {
                                collectBlock(
                                    branch.body.get());
                            }
                        }
                        if (events.unknown) {
                            return;
                        }
                    }
                };
                collectBlock(fn->body.get());
                Summary& eventStored =
                    fnClaimEventSummaries[signature->identity];
                changed =
                    unionClaimSummary(eventStored, events) ||
                    changed;
            }
            // What the body may have stored into each
            // input place: the parameter's final env
            // summary minus its own symbolic identity.
            auto& storeStored =
                fnStoreClaimSummaries[signature->identity];
            size_t paramIndex = 0;
            for (const FnParam& param : fn->params) {
                const auto* found = env.values.find(param.name);
                if (found) {
                    Summary effect;
                    if (!found->has_value()) {
                        effect = unknownClaimSummary();
                    } else {
                        effect = **found;
                        // Dependencies on the target input
                        // itself name what the caller's place
                        // already carries; keeping them made
                        // a recursive forwarder look like it
                        // stored into a parameter it only
                        // passed through.
                        for (auto& [path, byDepth] :
                             effect.paramDeps) {
                            (void)path;
                            for (auto& [depth, deps] :
                                 byDepth) {
                                (void)depth;
                                std::erase_if(
                                    deps,
                                    [&](const auto& dep) {
                                        return dep.input ==
                                            paramIndex;
                                    });
                            }
                        }
                    }
                    std::erase_if(
                        effect.paramDeps,
                        [](const auto& entry) {
                            return std::all_of(
                                entry.second.begin(),
                                entry.second.end(),
                                [](const auto& byDepth) {
                                    return byDepth.second
                                        .empty();
                                });
                        });
                    if (effect.unknown || effect.hasClaims() ||
                        !effect.paramDeps.empty() ||
                        !effect.dispatches.empty()) {
                        Summary& slot = storeStored[paramIndex];
                        changed =
                            unionClaimSummary(slot, effect) ||
                            changed;
                    }
                }
                ++paramIndex;
            }
        }
        if (!changed) {
            break;
        }
    }
    // Which bodies may claim at all: a call whose
    // summary/effects name a claim, a dispatch, a
    // closure call of unknown or claiming provenance,
    // a direct take, or a call to a local body that
    // may claim (a forwarder handing its handle
    // parameter to a claiming callee claims through
    // it, so the set is a fixpoint over the module).
    // A generic instantiation, a call under a live
    // caller claim, or a call handing over a held
    // claim rechecks exactly these bodies.
    for (int pass = 0; pass < 32; ++pass) {
        const size_t beforePass = fnMayClaim.size();
        size_t rootsBeforePass = 0;
        for (const auto& [identity, roots] : fnClaimRoots) {
            (void)identity;
            rootsBeforePass += roots.size();
        }
        const size_t unknownBeforePass =
            fnClaimRootsUnknown.size();
        for (FnDecl* fn : decls) {
            const FunctionSignature* signature =
                semantic->lookupFunctionSignature(fn);
            if (!signature || signature->identity.empty() ||
                !fn->body) {
                continue;
            }
            bool mayClaim = false;
            std::set<std::string> claimRoots;
            bool claimRootsUnknown = false;
            std::function<void(const BlockStmt*)> scanBlock;
            const std::function<void(const Expr*)> scanExpr =
                [&](const Expr* expr) {
                if (!expr) {
                    return;
                }
                {
                    // An implicit invocation may claim
                    // through its implementation
                    // (integrasi44 audit).
                    ClaimEnv implicitEnv;
                    const Summary implicit =
                        resolveClaimDispatches(
                            implicitClaimEventSummaryIn(
                                expr, implicitEnv, 0));
                    if (implicit.unknown ||
                        implicit.hasClaims() ||
                        !implicit.dispatches.empty() ||
                        !implicit.paramDeps.empty()) {
                        mayClaim = true;
                    }
                    if (implicit.unknown) {
                        claimRootsUnknown = true;
                    }
                    const std::set<std::string> roots =
                        rootsAtClaimDepth(implicit, 1);
                    claimRoots.insert(roots.begin(),
                                      roots.end());
                }
                if (const auto* call =
                        dynamic_cast<const CallExpr*>(expr)) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                call->callee.get());
                        member && member->member == "take") {
                        if (const auto* ident =
                                dynamic_cast<const IdentExpr*>(
                                    member->object.get());
                            ident &&
                            staticPoolTypes.contains(ident->name)) {
                            mayClaim = true;
                            claimRoots.insert(nominalTypeIdentity(
                                moduleName, ident->name));
                            return;
                        }
                    }
                    const FunctionSignature* callSig =
                        resolveCallSignature(call->callee.get());
                    const auto methodSig =
                        resolveMethodSignature(call->callee.get());
                    const FunctionSignature* sig =
                        methodSig.has_value() ? &methodSig->function
                                              : callSig;
                    if (sig) {
                        if (!sig->viewReturnStaticClaims.empty() ||
                            fnMayClaim.contains(sig->identity) ||
                            (sig->claimEffects.has_value() &&
                             sig->claimEffects->hasEffects())) {
                            mayClaim = true;
                        }
                        claimRoots.insert(
                            sig->viewReturnStaticClaims.begin(),
                            sig->viewReturnStaticClaims.end());
                        if (sig->claimEffects.has_value()) {
                            for (const auto& [root, liveMax] :
                                 sig->claimEffects->rootLiveMax) {
                                (void)liveMax;
                                claimRoots.insert(root);
                            }
                        }
                        if (const auto found = fnClaimRoots.find(
                                sig->identity);
                            found != fnClaimRoots.end()) {
                            claimRoots.insert(found->second.begin(),
                                              found->second.end());
                        }
                        if (fnClaimRootsUnknown.contains(
                                sig->identity)) {
                            claimRootsUnknown = true;
                        }
                        if (const auto summary =
                                claimSummaryForSignature(sig);
                            summary.has_value() &&
                            summary->hasClaims()) {
                            mayClaim = true;
                        }
                        if (!sig->contractIdentity.empty() ||
                            !sig->contractName.empty()) {
                            mayClaim = true;
                            claimRootsUnknown = true;
                        }
                    } else {
                        const Summary callee =
                            claimSummaryOf(call->callee.get());
                        if (callee.unknown || callee.hasClaims() ||
                            !callee.paramDeps.empty()) {
                            mayClaim = true;
                        }
                        if (callee.unknown) {
                            claimRootsUnknown = true;
                        } else {
                            const std::set<std::string> roots =
                                rootsAtClaimDepth(callee, 1);
                            claimRoots.insert(roots.begin(),
                                              roots.end());
                        }
                    }
                    scanExpr(call->callee.get());
                    for (const auto& arg : call->args) {
                        scanExpr(arg.get());
                    }
                    return;
                }
                if (dynamic_cast<const ClosureExpr*>(expr)) {
                    return; // claims when called, via its summary
                }
                if (const auto* binary =
                        dynamic_cast<const BinaryExpr*>(expr)) {
                    scanExpr(binary->left.get());
                    scanExpr(binary->right.get());
                } else if (const auto* unary =
                               dynamic_cast<const UnaryExpr*>(expr)) {
                    scanExpr(unary->operand.get());
                } else if (const auto* member =
                               dynamic_cast<const MemberExpr*>(expr)) {
                    scanExpr(member->object.get());
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(expr)) {
                    scanExpr(index->object.get());
                    scanExpr(index->index.get());
                } else if (const auto* borrow =
                               dynamic_cast<const BorrowExpr*>(expr)) {
                    scanExpr(borrow->target.get());
                } else if (const auto* tuple =
                               dynamic_cast<const TupleExpr*>(expr)) {
                    for (const auto& element : tuple->elements) {
                        scanExpr(element.get());
                    }
                } else if (const auto* array =
                               dynamic_cast<const ArrayExpr*>(expr)) {
                    for (const auto& element : array->elements) {
                        scanExpr(element.get());
                    }
                } else if (const auto* shape =
                               dynamic_cast<const ShapeInitExpr*>(expr)) {
                    for (const auto& field : shape->fields) {
                        scanExpr(field.value.get());
                    }
                } else if (const auto* fstring =
                               dynamic_cast<const FStringExpr*>(expr)) {
                    for (const auto& part : fstring->parts) {
                        scanExpr(part.expr.get());
                    }
                } else if (const auto* ifExpr =
                               dynamic_cast<const IfExpr*>(expr)) {
                    scanExpr(ifExpr->condition.get());
                    scanBlock(ifExpr->thenBlock.get());
                    scanBlock(ifExpr->elseBlock.get());
                } else if (const auto* pick =
                               dynamic_cast<const PickExpr*>(expr)) {
                    scanExpr(pick->value.get());
                    for (const PickBranch& branch : pick->branches) {
                        scanBlock(branch.body.get());
                    }
                }
            };
            scanBlock = [&](const BlockStmt* block) {
                if (!block) {
                    return;
                }
                for (const auto& stmtPtr : block->statements) {
                    const Stmt* stmt = stmtPtr.get();
                    if (const auto* binding =
                            dynamic_cast<const BindingStmt*>(stmt)) {
                        scanExpr(binding->value.get());
                    } else if (const auto* assign =
                                   dynamic_cast<const AssignStmt*>(stmt)) {
                        scanExpr(assign->target.get());
                        scanExpr(assign->value.get());
                    } else if (const auto* ret =
                                   dynamic_cast<const ReturnStmt*>(stmt)) {
                        scanExpr(ret->value.get());
                    } else if (const auto* exprStmt =
                                   dynamic_cast<const ExprStmt*>(stmt)) {
                        scanExpr(exprStmt->expr.get());
                    } else if (const auto* nested =
                                   dynamic_cast<const BlockStmt*>(stmt)) {
                        scanBlock(nested);
                    } else if (const auto* scope =
                                   dynamic_cast<const ScopeStmt*>(stmt)) {
                        scanBlock(scope->body.get());
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(stmt)) {
                        scanExpr(ifStmt->condition.get());
                        scanBlock(ifStmt->thenBlock.get());
                        scanBlock(ifStmt->elseBlock.get());
                    } else if (const auto* loop =
                                   dynamic_cast<const LoopStmt*>(stmt)) {
                        scanExpr(loop->condition.get());
                        scanBlock(loop->body.get());
                    } else if (const auto* scan =
                                   dynamic_cast<const ScanStmt*>(stmt)) {
                        scanExpr(scan->iterable.get());
                        scanBlock(scan->body.get());
                    } else if (const auto* tryStmt =
                                   dynamic_cast<const TryStmt*>(stmt)) {
                        scanExpr(tryStmt->expr.get());
                        scanBlock(tryStmt->failBlock.get());
                    } else if (const auto* pick =
                                   dynamic_cast<const PickStmt*>(stmt)) {
                        scanExpr(pick->value.get());
                        for (const PickBranch& branch : pick->branches) {
                            scanBlock(branch.body.get());
                        }
                    }
                }
            };
            scanBlock(fn->body.get());
            if (mayClaim) {
                fnMayClaim.insert(signature->identity);
            }
            if (!claimRoots.empty()) {
                std::set<std::string>& stored =
                    fnClaimRoots[signature->identity];
                stored.insert(claimRoots.begin(), claimRoots.end());
            }
            if (claimRootsUnknown) {
                fnClaimRootsUnknown.insert(signature->identity);
            }
        }
        size_t rootsAfterPass = 0;
        for (const auto& [identity, roots] : fnClaimRoots) {
            (void)identity;
            rootsAfterPass += roots.size();
        }
        if (fnMayClaim.size() == beforePass &&
            rootsAfterPass == rootsBeforePass &&
            fnClaimRootsUnknown.size() == unknownBeforePass) {
            break;
        }
    }
    }
}

} // namespace claw::frontend
