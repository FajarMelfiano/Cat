#include "claw_ownership/ownership_claim_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstdint>

namespace claw::frontend {

using namespace ownership_detail;

void OwnershipChecker::claimEnvStoresIn(const Expr* expr,
                                        ClaimEnv& env,
                                        size_t depth) const {
    if (!expr || depth > 512) {
        return;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        claimEnvStoresIn(call->callee.get(), env, depth + 1);
        for (const auto& arg : call->args) {
            claimEnvStoresIn(arg.get(), env, depth + 1);
        }
        // A helper call storing into a container input
        // unions its proven store summary into that
        // place's env summary.
        {
            const FunctionSignature* signature =
                resolveCallSignature(call->callee.get());
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            const FunctionSignature* sig =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : signature;
            const auto stores =
                storeClaimSummariesForSignature(sig);
            if (sig && !stores.has_value() &&
                (!sig->contractIdentity.empty() ||
                 !sig->contractName.empty()) &&
                methodSignature.has_value()) {
                // Bound dispatch: the contract names no
                // implementation, so no proven store
                // summary exists, yet the admitted
                // implementation may store a fn argument
                // anywhere inside its `ref mut` receiver
                // or a `ref mut` container argument.
                // Recording nothing let a claimer stored
                // through generic dispatch be called
                // beside a live handle (integrasi42
                // audit). Union every may-carry argument
                // summary into every mutable target place
                // at the place itself; extraction reads
                // an above-place claim conservatively.
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                std::vector<std::pair<const Expr*, size_t>>
                    targets;
                std::vector<const Expr*> values;
                const auto classify =
                    [&](const Expr* input, bool isReceiver,
                        size_t inputIndex) {
                        const ResolvedType inputType =
                            typeOfExpr(input);
                        if (inputType.viewKind == "ref mut" ||
                            (isReceiver &&
                             inputType.isGeneric)) {
                            targets.emplace_back(input,
                                                 inputIndex);
                        }
                        if (typeMayCarryClaim(inputType)) {
                            values.push_back(input);
                        }
                    };
                if (member) {
                    classify(member->object.get(), true, 0);
                }
                for (size_t i = 0; i < call->args.size();
                     ++i) {
                    classify(call->args[i].get(), false,
                             i + 1);
                }
                for (const auto& [target, targetIndex] :
                     targets) {
                    std::string rootName;
                    std::string path;
                    const IdentExpr* rootIdent = nullptr;
                    if (!receiverPlace(target, rootName, path,
                                       rootIdent)) {
                        continue;
                    }
                    std::set<std::pair<std::string,
                                       std::string>>
                        places{{rootName, path}};
                    const auto* alias =
                        env.aliases.find(rootName);
                    if (alias) {
                        for (const auto& place : *alias) {
                            places.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    // The implementation may also create
                    // a claimer itself and store it into
                    // the target (`arm` pushing
                    // `|| claim()`): no argument summary
                    // names that, so record a dispatch
                    // store term the instantiation
                    // resolves against the admitted
                    // implementation's store summary for
                    // this input place (integrasi43
                    // audit).
                    // Only a mutable target can receive
                    // a store: a read dispatch (`self:
                    // ref`) recording a store term only
                    // accumulated terms in the receiver
                    // summary until resolution exploded.
                    const bool mutableTarget =
                        targetIndex == 0
                            ? sig->receiverType.has_value() &&
                                  sig->receiverType->viewKind ==
                                      "ref mut"
                            : typeOfExpr(target).viewKind ==
                                  "ref mut";
                    if (member && mutableTarget) {
                        Summary::DispatchTerm term;
                        term.contractName = sig->contractName;
                        term.contractIdentity =
                            sig->contractIdentity;
                        term.methodName = member->member;
                        term.receiverType =
                            typeOfExpr(member->object.get());
                        term.inputs = claimCallInputs(
                            call, methodSignature, env,
                            depth + 1);
                        term.storeTarget =
                            static_cast<int>(targetIndex);
                        // The target input's own summary
                        // is already in the place summary
                        // this term joins; carrying it in
                        // the term makes resolution
                        // substitute the term into itself.
                        if (targetIndex < term.inputs.size()) {
                            term.inputs[targetIndex] = Summary{};
                        }
                        for (const auto& [placeRoot,
                                          placePath] :
                             places) {
                            Summary applied;
                            Summary::DispatchTerm placed = term;
                            placed.path = placePath;
                            applied.dispatches.push_back(
                                std::move(placed));
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    applied, **existing);
                            }
                            env.values[placeRoot] =
                                std::optional<Summary>(
                                    std::move(applied));
                        }
                    }
                    for (const Expr* value : values) {
                        if (value == target) {
                            continue;
                        }
                        const Summary valueSummary =
                            claimSummaryIn(value, env,
                                           depth + 1);
                        for (const auto& [placeRoot,
                                          placePath] :
                             places) {
                            Summary applied =
                                prefixedClaimSummary(
                                    valueSummary, placePath);
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    applied, **existing);
                            }
                            env.values[placeRoot] =
                                applied.unknown
                                    ? std::optional<Summary>(
                                          std::nullopt)
                                    : std::optional<Summary>(
                                          std::move(applied));
                        }
                    }
                }
            }
            if (stores.has_value() && !stores->empty()) {
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature, env,
                                    depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                for (const auto& [target, summary] : *stores) {
                    const Expr* place = nullptr;
                    if (methodSignature.has_value() &&
                        target == 0) {
                        if (const auto* member =
                                dynamic_cast<const MemberExpr*>(
                                    call->callee.get())) {
                            place = member->object.get();
                        }
                    } else {
                        const size_t argIndex =
                            methodSignature.has_value()
                                ? target - 1
                                : target;
                        if (argIndex < call->args.size()) {
                            place = call->args[argIndex].get();
                        }
                    }
                    if (!place) {
                        continue;
                    }
                    std::string rootName;
                    std::string path;
                    const IdentExpr* rootIdent = nullptr;
                    if (!receiverPlace(place, rootName, path,
                                       rootIdent)) {
                        continue;
                    }
                    // A store through a carrier alias
                    // (`store(ref mut v, f)` where `v`
                    // spans `bag.fs`) lands in the
                    // aliased place, not in the alias
                    // binding: union into every alias
                    // place too (integrasi43 audit).
                    std::set<std::pair<std::string,
                                       std::string>>
                        places{{rootName, path}};
                    if (const auto* alias =
                            env.aliases.find(rootName)) {
                        for (const auto& place : *alias) {
                            places.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    for (const auto& [placeRoot, placePath] :
                         places) {
                        Summary applied =
                            prefixedClaimSummary(
                                applyClaimSummary(
                                    summary, inputs,
                                    &bindings),
                                placePath);
                        const auto* existing =
                            env.values.find(placeRoot);
                        if (existing) {
                            if (!existing->has_value()) {
                                continue;
                            }
                            unionClaimSummary(applied,
                                              **existing);
                        }
                        env.values[placeRoot] =
                            applied.unknown
                                ? std::optional<Summary>(
                                      std::nullopt)
                                : std::optional<Summary>(
                                      std::move(applied));
                    }
                }
            }
        }
        const MemberExpr* member = nullptr;
        const Expr* stored = containerStoreArg(call, member);
        if (!stored ||
            !isContainerReceiverName(
                typeOfExpr(member->object.get()).name)) {
            return;
        }
        const ResolvedType storedType = typeOfExpr(stored);
        if (!typeMayCarryClaim(storedType)) {
            return;
        }
        std::string rootName;
        std::string path;
        const IdentExpr* rootIdent = nullptr;
        if (!receiverPlace(member->object.get(), rootName,
                           path, rootIdent)) {
            return;
        }
        // A container store through a get_mut/Span
        // carrier (`row.push(f)`, `v.push(f)` over
        // `bag.fs`) lands in the aliased place.
        std::set<std::pair<std::string, std::string>>
            places{{rootName, path}};
        if (const auto* alias =
                env.aliases.find(rootName)) {
            for (const auto& place : *alias) {
                places.emplace(place.first,
                               place.second + path);
            }
        }
        for (const auto& [placeRoot, placePath] : places) {
            Summary summary = prefixedClaimSummary(
                claimSummaryIn(stored, env, depth + 1),
                placePath + "[]");
            const auto* existing =
                env.values.find(placeRoot);
            if (existing) {
                if (!existing->has_value()) {
                    continue; // unknown stays unknown
                }
                unionClaimSummary(summary, **existing);
            }
            env.values[placeRoot] = std::move(summary);
        }
        return;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        claimEnvStoresIn(member->object.get(), env, depth + 1);
    } else if (const auto* index =
                   dynamic_cast<const IndexExpr*>(expr)) {
        claimEnvStoresIn(index->object.get(), env, depth + 1);
        claimEnvStoresIn(index->index.get(), env, depth + 1);
    } else if (const auto* borrow =
                   dynamic_cast<const BorrowExpr*>(expr)) {
        claimEnvStoresIn(borrow->target.get(), env, depth + 1);
    } else if (const auto* binary =
                   dynamic_cast<const BinaryExpr*>(expr)) {
        claimEnvStoresIn(binary->left.get(), env, depth + 1);
        claimEnvStoresIn(binary->right.get(), env, depth + 1);
    } else if (const auto* unary =
                   dynamic_cast<const UnaryExpr*>(expr)) {
        claimEnvStoresIn(unary->operand.get(), env, depth + 1);
    } else if (const auto* shape =
                   dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            claimEnvStoresIn(field.value.get(), env, depth + 1);
        }
    } else if (const auto* tuple =
                   dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            claimEnvStoresIn(element.get(), env, depth + 1);
        }
    } else if (const auto* array =
                   dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            claimEnvStoresIn(element.get(), env, depth + 1);
        }
    } else if (const auto* fstring =
                   dynamic_cast<const FStringExpr*>(expr)) {
        for (const auto& part : fstring->parts) {
            claimEnvStoresIn(part.expr.get(), env, depth + 1);
        }
    } else if (const auto* ifExpr =
                   dynamic_cast<const IfExpr*>(expr)) {
        claimEnvStoresIn(ifExpr->condition.get(), env,
                         depth + 1);
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch, branchEnv, discarded,
                          depth + 1, false);
            mergeEnvInto(env, branchEnv);
        }
    } else if (const auto* pick =
                   dynamic_cast<const PickExpr*>(expr)) {
        claimEnvStoresIn(pick->value.get(), env, depth + 1);
        for (const PickBranch& branch : pick->branches) {
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch.body.get(), branchEnv,
                          discarded, depth + 1, false);
            mergeEnvInto(env, branchEnv);
        }
    } else if (const auto* closure =
                   dynamic_cast<const ClosureExpr*>(expr)) {
        // A store into an outer container inside the body
        // may run when the closure is called: union it
        // into the enclosing env for names that already
        // exist there (body locals never leak out).
        ClaimEnv bodyEnv = env;
        for (const ClosureParam& param : closure->params) {
            bodyEnv.values[param.name] = std::nullopt;
        }
        if (closure->bodyExpr) {
            claimEnvStoresIn(closure->bodyExpr.get(), bodyEnv,
                             depth + 1);
        } else if (closure->bodyBlock) {
            std::vector<Summary> discarded;
            claimEnvBlock(closure->bodyBlock.get(), bodyEnv,
                          discarded, depth + 1, true);
        }
        // Union back only names the body changed that
        // already exist in the enclosing env: an
        // unchanged body entry is the env entry itself,
        // and unioning it with itself changes nothing.
        const auto unionBack =
            [&](const std::string& name,
                const std::optional<Summary>& bodyValue) {
                const auto* value = env.values.find(name);
                if (!value) {
                    return;
                }
                if (!value->has_value() ||
                    !bodyValue.has_value()) {
                    env.values.set(name, std::nullopt);
                } else {
                    Summary merged = **value;
                    unionClaimSummary(merged, *bodyValue);
                    env.values.set(
                        name,
                        std::optional<Summary>(
                            std::move(merged)));
                }
            };
        for (const size_t slot :
             bodyEnv.values.dirtySlots()) {
            if (const auto* value =
                    bodyEnv.values.findSlot(slot)) {
                unionBack(claimEnvSlotName(slot), *value);
            }
        }
    }
}

void OwnershipChecker::recordClaimContainerStore(
    const CallExpr* call) {
    if (!call) {
        return;
    }
    const MemberExpr* member = nullptr;
    const Expr* stored = containerStoreArg(call, member);
    if (!stored ||
        !isContainerReceiverName(
            typeOfExpr(member->object.get()).name)) {
        return;
    }
    const ResolvedType storedType = typeOfExpr(stored);
    if (!typeContainsFnDeep(storedType) &&
        !storedType.isGeneric) {
        return;
    }
    std::string rootName;
    std::string path;
    const IdentExpr* rootIdent = nullptr;
    if (!receiverPlace(member->object.get(), rootName, path,
                       rootIdent)) {
        return;
    }
    const auto rootIt = varStates.find(rootName);
    const std::string rootKey =
        rootIt != varStates.end()
            ? rootIt->second.backendBindingKey.str()
            : rootIdent->backendBindingKey;
    if (rootKey.empty() && rootName.empty()) {
        return;
    }
    if (member->member == "insert" ||
        member->member == "replace") {
        // The old value handed back claims the pre-store
        // contents; snapshot before the store unions the
        // new element into the receiver summary.
        Summary receiverSummary =
            claimSummaryOf(member->object.get());
        if (member->member == "replace") {
            std::optional<size_t> literalIndex;
            if (!call->args.empty()) {
                if (const auto* literal =
                        dynamic_cast<const IntExpr*>(
                            call->args.front().get());
                    literal && !literal->value.empty() &&
                    std::all_of(literal->value.begin(),
                                literal->value.end(),
                                [](char c) {
                                    return c >= '0' && c <= '9';
                                })) {
                    literalIndex = static_cast<size_t>(
                        std::stoull(literal->value));
                }
            }
            receiverSummary = claimSummaryAtElement(
                receiverSummary, literalIndex);
        }
        claimOldValueSummary[call] = receiverSummary;
    }
    recordClaimSummary(
        rootKey, rootName,
        prefixedClaimSummary(claimSummaryOf(stored),
                             path + "[]"));
}

void OwnershipChecker::recordCallStoreClaimEffects(
    const CallExpr* call) {
    if (!call) {
        return;
    }
    const FunctionSignature* signature =
        resolveCallSignature(call->callee.get());
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* sig =
        methodSignature.has_value() ? &methodSignature->function
                                    : signature;
    const auto stores = storeClaimSummariesForSignature(sig);
    if (!stores.has_value() || stores->empty()) {
        return;
    }
    ClaimEnv env;
    const std::vector<Summary> inputs =
        claimCallInputs(call, methodSignature, env, 0);
    const auto bindings =
        claimCallTypeBindings(call, sig, methodSignature);
    for (const auto& [target, summary] : *stores) {
        const Expr* place = nullptr;
        if (methodSignature.has_value() && target == 0) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                place = member->object.get();
            }
        } else {
            const size_t argIndex =
                methodSignature.has_value() ? target - 1 : target;
            if (argIndex < call->args.size()) {
                place = call->args[argIndex].get();
            }
        }
        if (!place) {
            continue;
        }
        std::string rootName;
        std::string path;
        const IdentExpr* rootIdent = nullptr;
        if (!receiverPlace(place, rootName, path, rootIdent)) {
            continue;
        }
        const auto rootIt = varStates.find(rootName);
        const std::string rootKey =
            rootIt != varStates.end()
                ? rootIt->second.backendBindingKey.str()
                : rootIdent->backendBindingKey;
        const Summary applied =
            applyClaimSummary(summary, inputs, &bindings);
        recordClaimSummary(
            rootKey, rootName,
            prefixedClaimSummary(applied, path));
        // A store through a Span/get_mut carrier
        // (`store(ref mut v, f)` where `v` spans
        // `bag.fs`) lands in the ultimate container
        // at the carrier's place: recording only on
        // the carrier binding lost the claim when
        // the container was extracted after the
        // carrier's last use (integrasi43 audit).
        for (const auto& [ultimateKey, ultimateName,
                          ultimatePath] :
             successorUltimatePlaces(rootIdent)) {
            if (ultimateKey == rootKey) {
                continue;
            }
            recordClaimSummary(
                ultimateKey, ultimateName,
                prefixedClaimSummary(
                    applied, ultimatePath + path));
        }
    }
}

Summary OwnershipChecker::claimSummaryOf(const Expr* expr) const {
    ClaimEnv env;
    return claimSummaryIn(expr, env, 0);
}

// Walk a body recording local summaries and collecting
// return summaries. Branch/loop states union into the
// enclosing environment (flow-insensitive): a binding
// that may hold either of two closures carries both
// claim roots, and an unknown side poisons it.
void OwnershipChecker::claimEnvBlock(
    const BlockStmt* block, ClaimEnv& env,
    std::vector<Summary>& returns, size_t depth,
    bool closureReturns, bool tailIsReturn) const {
    if (!block || depth > 512) {
        return;
    }
    const auto recordValue = [&](const std::string& name,
                                 const Expr* value) {
        if (!value) {
            env.values[name] = std::nullopt;
            env.views[name] = std::nullopt;
            return;
        }
        const ResolvedType valueType = typeOfExpr(value);
        if (typeMayCarryClaim(valueType)) {
            Summary summary = claimSummaryIn(value, env, depth + 1);
            const auto* existing = env.values.find(name);
            if (existing && existing->has_value()) {
                unionClaimSummary(summary, **existing);
            }
            env.values[name] = std::move(summary);
        }
        if (valueType.isView() || isBorrowCarrierType(valueType)) {
            env.views[name] = viewClaimsIn(value, env, depth + 1);
        }
        if (valueType.name == "Span" ||
            valueType.viewKind == "ref mut" ||
            isBorrowCarrierType(valueType)) {
            std::set<std::pair<std::string, std::string>>
                places;
            const std::function<void(const Expr*,
                                     const std::string&)>
                collect = [&](const Expr* expr,
                              const std::string& suffix) {
                    if (!expr) {
                        return;
                    }
                    if (const auto* ident =
                            dynamic_cast<const IdentExpr*>(
                                expr)) {
                        const auto* found =
                            env.aliases.find(ident->name);
                        if (found) {
                            for (const auto& place :
                                 *found) {
                                places.emplace(
                                    place.first,
                                    place.second + suffix);
                            }
                        } else {
                            places.emplace(ident->name,
                                           suffix);
                        }
                        return;
                    }
                    if (const auto* borrow =
                            dynamic_cast<const BorrowExpr*>(
                                expr)) {
                        collect(borrow->target.get(), suffix);
                        return;
                    }
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                expr)) {
                        collect(member->object.get(),
                                "." + member->member + suffix);
                        return;
                    }
                    if (const auto* index =
                            dynamic_cast<const IndexExpr*>(
                                expr)) {
                        collect(index->object.get(),
                                "[]" + suffix);
                        return;
                    }
                    if (const auto* call =
                            dynamic_cast<const CallExpr*>(
                                expr)) {
                        if (const auto* member =
                                dynamic_cast<const MemberExpr*>(
                                    call->callee.get())) {
                            // A get_mut/try_get_mut
                            // carrier writes the element
                            // place of its receiver, not
                            // the receiver itself.
                            const bool elementCarrier =
                                member->member ==
                                    "get_mut" ||
                                member->member ==
                                    "try_get_mut" ||
                                member->member == "get" ||
                                member->member == "try_get";
                            collect(member->object.get(),
                                    elementCarrier
                                        ? "[]" + suffix
                                        : suffix);
                            if (elementCarrier) {
                                return;
                            }
                        }
                        for (const auto& arg : call->args) {
                            const ResolvedType argType =
                                typeOfExpr(arg.get());
                            if (argType.viewKind ==
                                    "ref mut" ||
                                argType.name == "Span" ||
                                isContainerReceiverName(
                                    argType.name)) {
                                collect(arg.get(), suffix);
                            }
                        }
                        return;
                    }
                    if (const auto* ifExpr =
                            dynamic_cast<const IfExpr*>(
                                expr)) {
                        collect(claimBranchTail(
                                    ifExpr->thenBlock.get()),
                                suffix);
                        collect(claimBranchTail(
                                    ifExpr->elseBlock.get()),
                                suffix);
                        return;
                    }
                    if (const auto* pick =
                            dynamic_cast<const PickExpr*>(
                                expr)) {
                        for (const PickBranch& branch :
                             pick->branches) {
                            collect(claimBranchTail(
                                        branch.body.get()),
                                    suffix);
                        }
                        return;
                    }
                };
            collect(value, "");
            std::erase_if(places, [&](const auto& place) {
                return place.first == name &&
                       place.second.empty();
            });
            if (!places.empty()) {
                // Union into any entry the binding
                // already holds, exactly as the old
                // insert into the map entry did; an
                // entry is never created empty, so a
                // missing entry and an empty one stay
                // indistinguishable to readers.
                if (const auto* existing =
                        env.aliases.find(name)) {
                    places.insert(existing->begin(),
                                  existing->end());
                }
                env.aliases[name] = std::move(places);
            }
        }
    };
    const auto recordReturn = [&](const Expr* value) {
        if (!value) {
            returns.push_back(Summary{});
            return;
        }
        const ResolvedType resultType = typeOfExpr(value);
        if (typeMayCarryClaim(resultType)) {
            Summary summary =
                claimSummaryIn(value, env, depth + 1);
            returns.push_back(closureReturns
                                  ? shiftedUpClaimSummary(summary)
                                  : summary);
        } else if (resultType.isView() ||
                   isBorrowCarrierType(resultType)) {
            // A function's view return claims ride the
            // signature's return equation, not this
            // summary; a closure returning the view
            // claims at depth 1 of its own summary.
            returns.push_back(closureReturns
                                  ? claimEventSummaryIn(
                                        value, env, depth + 1)
                                  : Summary{});
        } else {
            returns.push_back(Summary{});
        }
    };
    // Places a pick/try payload binding may write
    // through: a `get_mut`/`try_get_mut` scrutinee's
    // payload is the receiver's element place, and a
    // scrutinee binding that already aliases that
    // place (`val got = m.get_mut(ref k)`) hands the
    // alias to its payload. Without this a store
    // through the payload (`slot = claimer`,
    // `row[0] = claimer`) recorded only on the
    // payload binding, which dies with the branch,
    // and extraction through the container beside a
    // live handle panicked (integrasi43 audit).
    const auto payloadPlaces =
        [&](const Expr* scrutinee) {
            std::set<std::pair<std::string, std::string>>
                places;
            if (!scrutinee) {
                return places;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(scrutinee)) {
                if (const auto* alias =
                        env.aliases.find(ident->name)) {
                    places = *alias;
                }
                return places;
            }
            const auto* call =
                dynamic_cast<const CallExpr*>(scrutinee);
            const auto* member =
                call ? dynamic_cast<const MemberExpr*>(
                           call->callee.get())
                     : nullptr;
            if (!member ||
                (member->member != "get_mut" &&
                 member->member != "try_get_mut" &&
                 member->member != "get" &&
                 member->member != "try_get")) {
                return places;
            }
            std::string rootName;
            std::string path;
            const IdentExpr* rootIdent = nullptr;
            if (!receiverPlace(member->object.get(), rootName,
                               path, rootIdent)) {
                return places;
            }
            places.emplace(rootName, path + "[]");
            if (const auto* alias =
                    env.aliases.find(rootName)) {
                for (const auto& place : *alias) {
                    places.emplace(place.first,
                                   place.second + path + "[]");
                }
            }
            return places;
        };
    const auto seedPayloadAliases =
        [&](ClaimEnv& branchEnv, const Expr* scrutinee,
            const std::vector<std::string>& names) {
            const auto places = payloadPlaces(scrutinee);
            if (places.empty()) {
                return;
            }
            for (const std::string& name : names) {
                // Union into the persistent aliases
                // entry (integrasi43 perf): seeding a
                // payload alias only ever adds places,
                // exactly the old map insert.
                std::set<std::pair<std::string,
                                   std::string>>
                    merged = places;
                if (const auto* existing =
                        branchEnv.aliases.find(name)) {
                    merged.insert(existing->begin(),
                                  existing->end());
                }
                branchEnv.aliases[name] =
                    std::move(merged);
            }
        };
    for (size_t i = 0; i < block->statements.size(); ++i) {
        const Stmt* stmt = block->statements[i].get();
        const bool last = i + 1 == block->statements.size();
        if (const auto* binding =
                dynamic_cast<const BindingStmt*>(stmt)) {
            recordValue(binding->name, binding->value.get());
            claimEnvStoresIn(binding->value.get(), env,
                             depth + 1);
        } else if (const auto* assign =
                       dynamic_cast<const AssignStmt*>(stmt)) {
            claimEnvStoresIn(assign->value.get(), env,
                             depth + 1);
            if (const auto* ident = dynamic_cast<const IdentExpr*>(
                    assign->target.get())) {
                recordValue(ident->name, assign->value.get());
                // A write through a carrier payload
                // (`slot = claimer` from `get_mut`)
                // stores into the aliased place, which
                // outlives the payload binding.
                if (assign->value &&
                    typeMayCarryClaim(
                        typeOfExpr(assign->value.get()))) {
                    if (const auto* alias =
                            env.aliases.find(ident->name)) {
                        const Summary valueSummary =
                            claimSummaryIn(
                                assign->value.get(), env,
                                depth + 1);
                        for (const auto& [placeRoot,
                                          placePath] :
                             *alias) {
                            Summary joined =
                                prefixedClaimSummary(
                                    valueSummary, placePath);
                            const auto* existing =
                                env.values.find(placeRoot);
                            if (existing &&
                                !existing->has_value()) {
                                continue;
                            }
                            if (existing) {
                                unionClaimSummary(
                                    joined, **existing);
                            }
                            env.values[placeRoot] =
                                std::move(joined);
                        }
                    }
                }
            } else if (assign->value &&
                       typeMayCarryClaim(
                           typeOfExpr(assign->value.get()))) {
                // A generic-typed stored value may be a
                // claimer at instantiation (`Bag[T].put`
                // storing `f: T`): skipping it lost the
                // claim exactly like a concrete fn store
                // (integrasi42 audit).
                // A field/element store updates the root
                // binding's place summary.
                const Expr* root = assign->target.get();
                std::string path;
                while (root) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(root)) {
                        path = "." + member->member + path;
                        root = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<const IndexExpr*>(
                                       root)) {
                        path = "[]" + path;
                        root = index->object.get();
                    } else {
                        break;
                    }
                }
                if (const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(root)) {
                    const Summary valueSummary =
                        claimSummaryIn(assign->value.get(), env,
                                       depth + 1);
                    std::set<std::pair<std::string,
                                       std::string>>
                        targets{{rootIdent->name, path}};
                    const auto* alias =
                        env.aliases.find(rootIdent->name);
                    if (alias) {
                        for (const auto& place : *alias) {
                            targets.emplace(
                                place.first,
                                place.second + path);
                        }
                    }
                    for (const auto& [target, prefix] :
                         targets) {
                        Summary joined =
                            prefixedClaimSummary(
                                valueSummary, prefix);
                        const auto* existing =
                            env.values.find(target);
                        if (existing &&
                            existing->has_value()) {
                            unionClaimSummary(joined,
                                              **existing);
                        }
                        env.values[target] = std::move(joined);
                    }
                }
            }
        } else if (const auto* ret =
                       dynamic_cast<const ReturnStmt*>(stmt)) {
            recordReturn(ret->value.get());
            claimEnvStoresIn(ret->value.get(), env, depth + 1);
        } else if (const auto* exprStmt =
                       dynamic_cast<const ExprStmt*>(stmt)) {
            // A statement `if`/`pick` parses as an
            // expression statement, and an explicit
            // `return` inside one of its branches is a
            // function return: walk the branches into
            // `returns` (their tail values are
            // discarded, so they are not returns).
            // Walking them only for stores discarded
            // those returns, so a maker returning a
            // claiming closure from a branch and a
            // plain closure on the fallthrough lost
            // the claim and panicked at runtime beside
            // a live handle.
            if (const auto* ifExpr = dynamic_cast<const IfExpr*>(
                    exprStmt->expr.get())) {
                claimEnvStoresIn(ifExpr->condition.get(), env,
                                 depth + 1);
                for (const BlockStmt* branch :
                     {ifExpr->thenBlock.get(),
                      ifExpr->elseBlock.get()}) {
                    if (!branch) {
                        continue;
                    }
                    ClaimEnv branchEnv = env;
                    claimEnvBlock(branch, branchEnv, returns,
                                  depth + 1, closureReturns,
                                  false);
                    mergeEnvInto(env, branchEnv);
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(
                               exprStmt->expr.get())) {
                claimEnvStoresIn(pick->value.get(), env,
                                 depth + 1);
                const Summary scrutinee = claimSummaryIn(
                    pick->value.get(), env, depth + 1);
                for (const PickBranch& branch : pick->branches) {
                    ClaimEnv branchEnv = env;
                    for (const std::string& name :
                         branch.bindings) {
                        branchEnv.values[name] =
                            claimSummaryAtPath(scrutinee, "[]");
                    }
                    seedPayloadAliases(branchEnv,
                                       pick->value.get(),
                                       branch.bindings);
                    claimEnvBlock(branch.body.get(), branchEnv,
                                  returns, depth + 1,
                                  closureReturns, false);
                    mergeEnvInto(env, branchEnv);
                }
            } else {
                claimEnvStoresIn(exprStmt->expr.get(), env,
                                 depth + 1);
            }
            if (last && tailIsReturn && exprStmt->expr) {
                recordReturn(exprStmt->expr.get());
            }
        } else if (const auto* nested =
                       dynamic_cast<const BlockStmt*>(stmt)) {
            claimEnvBlock(nested, env, returns, depth + 1,
                          closureReturns, false);
        } else if (const auto* scope =
                       dynamic_cast<const ScopeStmt*>(stmt)) {
            claimEnvBlock(scope->body.get(), env, returns,
                          depth + 1, closureReturns, false);
        } else if (const auto* ifStmt =
                       dynamic_cast<const IfStmt*>(stmt)) {
            claimEnvStoresIn(ifStmt->condition.get(), env,
                             depth + 1);
            ClaimEnv thenEnv = env;
            claimEnvBlock(ifStmt->thenBlock.get(), thenEnv,
                          returns, depth + 1, closureReturns,
                          false);
            mergeEnvInto(env, thenEnv);
            if (ifStmt->elseBlock) {
                ClaimEnv elseEnv = env;
                claimEnvBlock(ifStmt->elseBlock.get(), elseEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, elseEnv);
            }
        } else if (const auto* pickStmt =
                       dynamic_cast<const PickStmt*>(stmt)) {
            claimEnvStoresIn(pickStmt->value.get(), env,
                             depth + 1);
            const Summary scrutinee = claimSummaryIn(
                pickStmt->value.get(), env, depth + 1);
            for (const PickBranch& branch : pickStmt->branches) {
                ClaimEnv branchEnv = env;
                for (const std::string& name : branch.bindings) {
                    Summary payload = claimSummaryAtPath(scrutinee, "[]");
                    branchEnv.values[name] = std::move(payload);
                }
                seedPayloadAliases(branchEnv,
                                   pickStmt->value.get(),
                                   branch.bindings);
                claimEnvBlock(branch.body.get(), branchEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, branchEnv);
            }
        } else if (const auto* loop =
                       dynamic_cast<const LoopStmt*>(stmt)) {
            claimEnvStoresIn(loop->condition.get(), env,
                             depth + 1);
            // Two passes: a binding assigned in the body
            // and read on the next iteration unions both.
            // The second pass runs only when the first
            // changed a pre-loop entry (see
            // claimEnvBaselineChanged); otherwise it would
            // recompute the identical summaries, and nested
            // loops multiply that work exponentially.
            const ClaimEnv beforeLoop = env;
            for (int pass = 0; pass < 2; ++pass) {
                ClaimEnv bodyEnv = env;
                claimEnvBlock(loop->body.get(), bodyEnv, returns,
                              depth + 1, closureReturns, false);
                const auto changed =
                    mergeEnvInto(env, bodyEnv, true);
                if (!claimEnvBaselineChanged(
                        beforeLoop, env, changed.first,
                        changed.second)) {
                    break;
                }
            }
        } else if (const auto* scan =
                       dynamic_cast<const ScanStmt*>(stmt)) {
            claimEnvStoresIn(scan->iterable.get(), env,
                             depth + 1);
            ClaimEnv bodyEnv = env;
            Summary item = claimSummaryAtPath(
                claimSummaryIn(scan->iterable.get(), env,
                               depth + 1),
                "[]");
            if (typeOfExpr(scan->iterable.get()).name ==
                "Map") {
                // A Map scan item is the entry tuple: the
                // value claim sits at `.1`, not the root.
                item = prefixedClaimSummary(item, ".1");
            }
            bodyEnv.values[scan->itemName] = std::move(item);
            claimEnvBlock(scan->body.get(), bodyEnv, returns,
                          depth + 1, closureReturns, false);
            mergeEnvInto(env, bodyEnv);
        } else if (const auto* tryStmt =
                       dynamic_cast<const TryStmt*>(stmt)) {
            claimEnvStoresIn(tryStmt->expr.get(), env,
                             depth + 1);
            // The binding is the Ok payload, spelled at
            // the payload path of the Result summary.
            {
                Summary payload = claimSummaryAtPath(
                    claimSummaryIn(tryStmt->expr.get(), env,
                                   depth + 1),
                    "[]");
                const auto* existing =
                    env.values.find(tryStmt->name);
                if (existing && existing->has_value()) {
                    unionClaimSummary(payload,
                                      **existing);
                }
                env.values[tryStmt->name] = std::move(payload);
                seedPayloadAliases(
                    env, tryStmt->expr.get(),
                    std::vector<std::string>{tryStmt->name});
            }
            if (tryStmt->failBlock) {
                ClaimEnv failEnv = env;
                claimEnvBlock(tryStmt->failBlock.get(), failEnv,
                              returns, depth + 1, closureReturns,
                              false);
                mergeEnvInto(env, failEnv);
            }
        } else if (dynamic_cast<const RawStmt*>(stmt)) {
            returns.push_back(unknownClaimSummary());
        }
    }
}

} // namespace claw::frontend
