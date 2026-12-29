#include "claw_ownership/ownership_claim_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstdint>

namespace claw::frontend {

using namespace ownership_detail;


// Integrasi44 audit: implicit invocations claim too.
//
// An operator method, an f-string Show conversion,
// the Hash/Equal calls inside a Set/Map literal or
// search/store builtin, and a derived/builtin
// show/hash/equal call all run user code exactly as
// an explicit call does, but none of them carried a
// claim event: a Hash implementation claiming a
// static Pool beside a live handle passed
// check/validate/llvm/build and panicked
// `already taken` in debug and release, while the
// direct `token.hash()` beside the same handle was
// rejected. The event below names each such site as
// the dispatch term the explicit call would carry,
// so summary collection, instantiation recheck, and
// the live-claim site check all see one fact.
namespace {

bool implicitClaimFreeType(const ResolvedType& type) {
    static const std::unordered_set<std::string> free = {
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "USize", "ISize", "Float32", "Float64",
        "Float128", "Bool", "Char", "Unit", "Str",
        "String"};
    return !type.isGeneric && free.contains(type.name);
}

Summary implicitDispatchEvent(
    const std::string& contractName,
    const std::string& contractIdentity,
    const std::string& methodName,
    const ResolvedType& receiverType,
    std::vector<Summary> inputs) {
    Summary summary;
    Summary::DispatchTerm term;
    term.contractName = contractName;
    term.contractIdentity = contractIdentity;
    term.methodName = methodName;
    term.receiverType = receiverType;
    term.inputs = std::move(inputs);
    term.effect = true;
    term.onlyDepth = 1;
    summary.dispatches.push_back(std::move(term));
    return summary;
}

// The Show event of one interpolated value: builtin
// container/tuple Show recurses into the element
// Show, a scalar/text value claims nothing, and any
// other type names its Show dispatch (manual,
// derived, or bound-generic; resolution decides).
Summary implicitShowEvent(const ResolvedType& rawType,
                          const Summary& input,
                          size_t depth) {
    if (depth > 64) {
        return unknownClaimSummary();
    }
    const ResolvedType type = stripClaimView(rawType);
    if (implicitClaimFreeType(type)) {
        return Summary{};
    }
    if (!type.isGeneric && !type.isUnknown() &&
        (type.name == "Vec" || type.name == "Array" ||
         type.name == "Span" || type.name == "Maybe" ||
         type.name == "Anchor") &&
        type.params.size() == 1) {
        return implicitShowEvent(
            type.params[0],
            claimSummaryAtPath(input, "[]"), depth + 1);
    }
    if (!type.isGeneric && !type.isUnknown() &&
        type.name == "Result" && type.params.size() == 2) {
        Summary merged = implicitShowEvent(
            type.params[0],
            claimSummaryAtPath(input, "[]"), depth + 1);
        unionClaimSummary(
            merged,
            implicitShowEvent(
                type.params[1],
                claimSummaryAtPath(input, "[]"),
                depth + 1));
        return merged;
    }
    if (!type.isGeneric && !type.isUnknown() &&
        type.name == "Tuple") {
        Summary merged;
        for (size_t i = 0; i < type.params.size(); ++i) {
            unionClaimSummary(
                merged,
                implicitShowEvent(
                    type.params[i],
                    claimSummaryAtPath(
                        input, "." + std::to_string(i)),
                    depth + 1));
        }
        return merged;
    }
    if (type.name == "Fn") {
        // A closure has no Show; sema rejects the
        // interpolation, so no event is owed here.
        return Summary{};
    }
    return implicitDispatchEvent(
        "Show", "builtin::Show", "show", type, {input});
}

// The Hash+Equal event of one key value entering or
// probing a Set/Map: both implementations may run
// (hash always, equal on a hash match), so both
// terms ride.
Summary implicitKeyEvent(const ResolvedType& rawType,
                         const Summary& input,
                         const Summary& other) {
    const ResolvedType type = stripClaimView(rawType);
    if (implicitClaimFreeType(type)) {
        return Summary{};
    }
    Summary merged = implicitDispatchEvent(
        "Hash", "builtin::Hash", "hash", type, {input});
    unionClaimSummary(
        merged,
        implicitDispatchEvent(
            "Equal", "builtin::Equal", "equal", type,
            {input, other}));
    return merged;
}

} // namespace

Summary OwnershipChecker::implicitClaimEventSummaryIn(
    const Expr* expr, const ClaimEnv& env,
    size_t depth) const {
    if (!expr || depth > 512) {
        return Summary{};
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        std::string opMethod;
        if (binary->op == "+") opMethod = "add";
        else if (binary->op == "-") opMethod = "sub";
        else if (binary->op == "*") opMethod = "mul";
        else if (binary->op == "/") opMethod = "div";
        else if (binary->op == "%") opMethod = "rem";
        else if (binary->op == "==" ||
                 binary->op == "!=") opMethod = "equal";
        else if (binary->op == "<" || binary->op == ">" ||
                 binary->op == "<=" ||
                 binary->op == ">=") opMethod = "compare";
        if (opMethod.empty()) {
            return Summary{};
        }
        const ResolvedType leftType =
            stripClaimView(typeOfExpr(binary->left.get()));
        if (implicitClaimFreeType(leftType)) {
            return Summary{};
        }
        const FunctionSignature* sig =
            resolveOperatorSignature(binary);
        if (!sig && !leftType.isGeneric &&
            !leftType.isUnknown() &&
            leftType.name != "Fn") {
            // No operator method exists for this type;
            // sema rejects the expression, so the
            // implicit call never runs.
            return Summary{};
        }
        std::vector<Summary> inputs;
        inputs.push_back(claimSummaryIn(
            binary->left.get(), env, depth + 1));
        inputs.push_back(claimSummaryIn(
            binary->right.get(), env, depth + 1));
        std::string contractName =
            sig ? sig->contractName : "";
        std::string contractIdentity =
            sig ? sig->contractIdentity : "";
        if (contractName.empty() && opMethod == "equal") {
            contractName = "Equal";
            contractIdentity = "builtin::Equal";
        }
        Summary event = implicitDispatchEvent(
            contractName, contractIdentity, opMethod,
            leftType, std::move(inputs));
        return substituteClaimSummaryTypes(
            event, claimTypeBindings);
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        Summary merged;
        for (const FStringPart& part : fstring->parts) {
            if (!part.expr) {
                continue;
            }
            unionClaimSummary(
                merged,
                implicitShowEvent(
                    typeOfExpr(part.expr.get()),
                    claimSummaryIn(
                        part.expr.get(), env, depth + 1),
                    0));
        }
        return substituteClaimSummaryTypes(
            merged, claimTypeBindings);
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        if (!array->isSet && !array->isMap) {
            return Summary{};
        }
        const ResolvedType type =
            stripClaimView(typeOfExpr(expr));
        if (type.params.empty()) {
            return Summary{};
        }
        Summary merged;
        for (size_t i = 0; i < array->elements.size();
             ++i) {
            if (array->isMap && i % 2 == 1) {
                continue; // values are not hashed
            }
            const Summary input = claimSummaryIn(
                array->elements[i].get(), env, depth + 1);
            unionClaimSummary(
                merged,
                implicitKeyEvent(
                    type.params[0], input, input));
        }
        return substituteClaimSummaryTypes(
            merged, claimTypeBindings);
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        if (!member) {
            return Summary{};
        }
        const ResolvedType receiverType =
            stripClaimView(
                typeOfExpr(member->object.get()));
        // Derived/builtin show/hash/equal/default:
        // the synthesized signature carries no local
        // declaration to recheck and no claim
        // effects, so the direct call claimed beside
        // a live handle exactly as the implicit
        // sites did. A manual implementation resolves
        // through its own signature and is not named
        // here twice. `default` is the same family:
        // `@derive(Default)` runs each field's
        // Default, `Array[T, N].default()` runs the
        // element Default, and a bound `T.default()`
        // runs the instantiation's implementation,
        // while a hand-written `Bag.default()` keeps
        // the ordinary method path (integrasi45
        // audit).
        if (member->member == "show" ||
            member->member == "hash" ||
            member->member == "equal" ||
            member->member == "default") {
            const auto methodSignature =
                resolveMethodSignature(call->callee.get());
            const FunctionSignature* sig =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : resolveCallSignature(
                          call->callee.get());
            const bool synthesized =
                methodSignature.has_value() &&
                methodSignature->isBuiltin &&
                (!sig || sig->identity.empty() ||
                 !fnDeclsByIdentity.contains(
                     sig->identity));
            if (!synthesized) {
                return Summary{};
            }
            if (member->member == "default") {
                // No receiver value exists yet: the
                // dispatch term names the target type
                // alone, and resolution synthesizes
                // the field/element Default terms (or
                // proves the empty-container/scalar
                // default claim-free).
                return substituteClaimSummaryTypes(
                    implicitDispatchEvent(
                        "Default", "builtin::Default",
                        "default", receiverType, {}),
                    claimTypeBindings);
            }
            const Summary input = claimSummaryIn(
                member->object.get(), env, depth + 1);
            if (member->member == "show") {
                return substituteClaimSummaryTypes(
                    implicitShowEvent(
                        receiverType, input, 0),
                    claimTypeBindings);
            }
            if (implicitClaimFreeType(receiverType)) {
                return Summary{};
            }
            std::vector<Summary> inputs{input};
            if (!call->args.empty()) {
                inputs.push_back(claimSummaryIn(
                    call->args[0].get(), env,
                    depth + 1));
            }
            const bool isHash = member->member == "hash";
            return substituteClaimSummaryTypes(
                implicitDispatchEvent(
                    isHash ? "Hash" : "Equal",
                    isHash ? "builtin::Hash"
                           : "builtin::Equal",
                    member->member, receiverType,
                    std::move(inputs)),
                claimTypeBindings);
        }
        // Set/Map search and store builtins hash and
        // compare the key type.
        if ((receiverType.name == "Set" ||
             receiverType.name == "Map") &&
            !receiverType.params.empty() &&
            (member->member == "insert" ||
             member->member == "get" ||
             member->member == "get_mut" ||
             member->member == "remove" ||
             member->member == "contains")) {
            const Summary receiver = claimSummaryIn(
                member->object.get(), env, depth + 1);
            const Summary stored =
                claimSummaryAtPath(receiver, "[]");
            Summary key = stored;
            if (!call->args.empty()) {
                key = claimSummaryIn(
                    call->args[0].get(), env,
                    depth + 1);
            }
            Summary merged = implicitKeyEvent(
                receiverType.params[0], key, stored);
            // The stored key's own implementations run
            // for `equal` as well.
            unionClaimSummary(
                merged,
                implicitKeyEvent(
                    receiverType.params[0], stored, key));
            return substituteClaimSummaryTypes(
                merged, claimTypeBindings);
        }
        return Summary{};
    }
    return Summary{};
}

// The live-claim check for one implicit invocation
// site, mirroring checkClosureClaimCall: a resolved
// claim root the caller already holds live across
// the site is the same CAT0202 a second explicit
// claim reports, and a conservative unknown beside
// a live claim conflicts rather than guessing the
// implementation claims nothing. A symbolic term
// (bound-generic receiver) keeps its known roots
// only; the instantiation recheck decides the rest.
void OwnershipChecker::checkImplicitClaimExpr(
    Expr* expr, const std::vector<const Expr*>& inputs) {
    if (!expr || !pathReachable) {
        return;
    }
    ClaimEnv env;
    const Summary event = resolveClaimDispatches(
        implicitClaimEventSummaryIn(expr, env, 0));
    recordRepeatedClaimEvent(expr, event);
    if (!event.unknown && !event.hasClaims() &&
        event.dispatches.empty()) {
        return;
    }
    const bool symbolicUnknown = event.unknown &&
        (!event.paramDeps.empty() ||
         !event.callDeps.empty() ||
         !event.dispatches.empty());
    const bool conservativeUnknown =
        event.unknown && !symbolicUnknown;
    std::set<std::string> claimRoots =
        rootsAtClaimDepth(event, 1);
    if (claimRoots.empty() && !conservativeUnknown) {
        return;
    }
    std::set<std::string> liveRoots =
        liveClaimRootsForCall(nullptr, inputs);
    if (conservativeUnknown) {
        claimRoots.insert(liveRoots.begin(),
                          liveRoots.end());
    }
    for (const std::string& root : claimRoots) {
        if (!liveRoots.contains(root)) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        reportError(expr, borrowConflictMessage(token, token));
    }
}

// The claim obtaining this value makes, at depth 1.
Summary OwnershipChecker::claimEventSummaryIn(
    const Expr* expr, const ClaimEnv& env, size_t depth) const {
    if (!expr || depth > 512) {
        return unknownClaimSummary();
    }
    if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        if (const auto* found = env.views.find(ident->name);
            found) {
            if (!found->has_value()) {
                return unknownClaimSummary();
            }
            Summary summary;
            if (!(*found)->empty()) {
                summary.claims[""][1] = **found;
            }
            return summary;
        }
        return Summary{};
    }
    if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(borrow->target.get());
            ident && staticPoolTypes.contains(ident->name) &&
            !env.values.contains(ident->name)) {
            Summary summary;
            summary.claims[""][1].insert(
                nominalTypeIdentity(moduleName, ident->name));
            return summary;
        }
        return claimEventSummaryIn(borrow->target.get(), env,
                                   depth + 1);
    }
    if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        Summary merged;
        for (const BlockStmt* branch :
             {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
            const Expr* tail = claimBranchTail(branch);
            if (!tail) {
                return unknownClaimSummary();
            }
            // Branch locals (a container built then
            // extracted in the tail) are part of the env
            // the tail reads.
            ClaimEnv branchEnv = env;
            std::vector<Summary> discarded;
            claimEnvBlock(branch, branchEnv, discarded,
                          depth + 1, false);
            unionClaimSummary(
                merged,
                claimEventSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
        if (pick->branches.empty()) {
            return unknownClaimSummary();
        }
        const Summary scrutinee = claimSummaryIn(
            pick->value.get(), env, depth + 1);
        Summary merged;
        for (const PickBranch& branch : pick->branches) {
            const Expr* tail = claimBranchTail(branch.body.get());
            if (!tail) {
                return unknownClaimSummary();
            }
            ClaimEnv branchEnv = env;
            for (const std::string& name : branch.bindings) {
                Summary payload =
                    claimSummaryAtPath(scrutinee, "[]");
                branchEnv.values[name] = std::move(payload);
            }
            std::vector<Summary> discarded;
            claimEnvBlock(branch.body.get(), branchEnv,
                          discarded, depth + 1, false);
            unionClaimSummary(
                merged,
                claimEventSummaryIn(tail, branchEnv, depth + 1));
        }
        return merged;
    }
    if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get());
            member && member->member == "take") {
            if (const auto* ident = dynamic_cast<const IdentExpr*>(
                    member->object.get());
                ident && staticPoolTypes.contains(ident->name) &&
                !env.values.contains(ident->name)) {
                Summary summary;
                summary.claims[""][1].insert(
                    nominalTypeIdentity(moduleName, ident->name));
                return summary;
            }
        }
        // An implicit invocation at this call (the
        // Hash/Equal a Set/Map builtin runs on its key
        // type, a derived/builtin show/hash/equal)
        // claims exactly as the explicit dispatch
        // would (integrasi44 audit).
        {
            const Summary implicit =
                implicitClaimEventSummaryIn(
                    call, env, depth + 1);
            if (!implicit.dispatches.empty()) {
                return implicit;
            }
        }
        // Obtaining an extracted closure/container makes
        // no claim itself; the claim happens when the
        // extracted maker is called, which its nested
        // summary (claimSummaryIn) names.
        if (const auto* member = dynamic_cast<const MemberExpr*>(
                call->callee.get())) {
            const std::string& receiver =
                typeOfExpr(member->object.get()).name;
            const bool containerReceiver =
                receiver == "Vec" || receiver == "Array" ||
                receiver == "Span" || receiver == "Queue" ||
                receiver == "Map" || receiver == "Set" ||
                receiver == "Arena" || receiver == "Pool" ||
                receiver == "Anchor";
            const std::string& method = member->member;
            if (containerReceiver &&
                (method == "span" || method == "try_span" ||
                 method == "pop" || method == "get" ||
                 method == "get_mut" || method == "try_get" ||
                 method == "try_get_mut" ||
                 method == "replace" || method == "remove" ||
                 method == "insert" || method == "push" ||
                 method == "try_push" || method == "alloc" ||
                 method == "try_alloc" || method == "clone" ||
                 method == "default" || method == "new")) {
                return Summary{};
            }
        }
        const FunctionSignature* signature =
            resolveCallSignature(call->callee.get());
        const auto methodSignature =
            resolveMethodSignature(call->callee.get());
        const FunctionSignature* sig =
            methodSignature.has_value() ? &methodSignature->function
                                        : signature;
        if (sig) {
            Summary event;
            bool proven = false;
            if (!sig->viewReturnStaticClaims.empty()) {
                event.claims[""][1] = sig->viewReturnStaticClaims;
                proven = true;
            }
            if (sig->claimEffects.has_value() &&
                !sig->claimEffects->unknown) {
                proven = true;
                for (const auto& [root, liveMax] :
                     sig->claimEffects->rootLiveMax) {
                    (void)liveMax;
                    event.claims[""][1].insert(root);
                }
                for (const auto& [dep, liveMax] :
                     sig->claimEffects->paramLiveMax) {
                    (void)liveMax;
                    const auto& [path, input, delta] = dep;
                    const auto argsIt =
                        sig->claimEffects->paramArgs.find(dep);
                    if (argsIt ==
                            sig->claimEffects->paramArgs.end() ||
                        argsIt->second.empty()) {
                        Summary::ClaimDep claimDep;
                        claimDep.path = path;
                        claimDep.input = input;
                        claimDep.delta = delta - 1;
                        event.paramDeps[""][1].insert(
                            std::move(claimDep));
                    } else {
                        // One dependency per recorded
                        // invocation, carrying its
                        // arguments in the callee's input
                        // namespace; composing with the
                        // actual inputs below substitutes
                        // them.
                        for (const auto& argList :
                             argsIt->second) {
                            Summary::ClaimDep claimDep;
                            claimDep.path = path;
                            claimDep.input = input;
                            claimDep.delta = delta - 1;
                            claimDep.args = argList;
                            event.paramDeps[""][1].insert(
                                std::move(claimDep));
                        }
                    }
                }
                const std::vector<Summary> inputs = claimCallInputs(
                    call, methodSignature, env, depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                for (const auto& effect :
                     sig->claimEffects->dispatches) {
                    auto term = effect.term;
                    for (Summary& input : term.inputs) {
                        input = applyClaimSummary(input, inputs,
                                                  &bindings);
                    }
                    term.receiverType = substituteType(
                        term.receiverType, bindings);
                    for (ResolvedType& arg : term.contractArgs) {
                        arg = substituteType(arg, bindings);
                    }
                    term.path.clear();
                    term.onlyDepth = 1;
                    term.depthDelta =
                        1 - static_cast<int>(effect.depth);
                    event.dispatches.push_back(std::move(term));
                }
            }
            if (proven) {
                // Compose the symbolic parameter
                // dependencies with the actual inputs:
                // an imported helper invoking a parameter
                // closure claims what the argument handed
                // to it claims, at this call.
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature,
                                    env, depth + 1);
                const auto bindings = claimCallTypeBindings(
                    call, sig, methodSignature);
                Summary depsOnly;
                depsOnly.paramDeps = event.paramDeps;
                event.paramDeps.clear();
                const Summary composed = applyClaimSummary(
                    depsOnly, inputs, &bindings);
                if (composed.unknown) {
                    return unknownClaimSummary();
                }
                unionClaimSummary(event, composed);
                return event;
            }
            // A bound dispatch claims what the admitted
            // implementation claims: record the effect
            // term the instantiation resolves, instead
            // of proving no claim from the contract
            // signature's empty static-claim set.
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get())) {
                const std::vector<Summary> inputs =
                    claimCallInputs(call, methodSignature, env,
                                    depth + 1);
                if (const auto dispatch = dispatchSummaryForCall(
                        call, sig, methodSignature, inputs,
                        typeOfExpr(member->object.get()))) {
                    Summary event = substituteClaimSummaryTypes(
                        *dispatch, claimTypeBindings);
                    for (auto& term : event.dispatches) {
                        term.effect = true;
                        term.onlyDepth = 1;
                    }
                    return event;
                }
            }
            if (sig->viewReturnSourceProven &&
                sig->hasViewReturnSourceSummary() &&
                !fnDeclsByIdentity.contains(sig->identity)) {
                // An imported proven view return claims
                // through its stamped token, not an
                // event this module cannot name. A local
                // callee still composes its event
                // summary below: a generic helper whose
                // return is proven at the declaration
                // (`fn gapply[T](f: fn() -> T) -> T`)
                // claims through invoking its argument
                // at a scalar/carrier instantiation,
                // and returning empty here lost that
                // claim inside a closure summary.
                return Summary{};
            }
            // A local callee's claim effect names the
            // concrete roots its body may claim when
            // called (fnClaimRoots fixpoint), whatever
            // its return type: a scalar-returning
            // claimer claims exactly as a
            // handle-returning one does. Rechecking the
            // body at the call site still proves the
            // symbolic remainder (parameter/dispatch
            // dependencies this root set cannot name).
            if (fnDeclsByIdentity.contains(sig->identity)) {
                if (const auto found =
                        fnClaimEventSummaries.find(
                            sig->identity);
                    found != fnClaimEventSummaries.end()) {
                    if (found->second.unknown) {
                        return unknownClaimSummary();
                    }
                    const std::vector<Summary> inputs =
                        claimCallInputs(call, methodSignature,
                                        env, depth + 1);
                    const auto bindings =
                        claimCallTypeBindings(
                            call, sig, methodSignature);
                    Summary event = applyClaimSummary(
                        found->second, inputs, &bindings);
                    if (!sig->viewReturnStaticClaims.empty()) {
                        event.claims[""][1].insert(
                            sig->viewReturnStaticClaims.begin(),
                            sig->viewReturnStaticClaims.end());
                    }
                    return event;
                }
                Summary event;
                if (const auto found =
                        fnClaimRoots.find(sig->identity);
                    found != fnClaimRoots.end() &&
                    !found->second.empty()) {
                    event.claims[""][1] = found->second;
                } else if (fnClaimRootsUnknown.contains(
                               sig->identity)) {
                    return unknownClaimSummary();
                }
                return event;
            }
            return unknownClaimSummary();
        }
        // A closure call: the callee summary's depth-1
        // claims, dependencies, and dispatch terms are
        // exactly what this call claims.
        const Summary callee =
            claimSummaryIn(call->callee.get(), env, depth + 1);
        if (callee.unknown) {
            return unknownClaimSummary();
        }
        Summary event;
        const std::set<std::string> roots =
            rootsAtClaimDepth(callee, 1);
        if (!roots.empty()) {
            event.claims[""][1] = roots;
        }
        std::vector<Summary> argSummaries;
        for (const auto& arg : call->args) {
            argSummaries.push_back(
                claimSummaryIn(arg.get(), env, depth + 1));
        }
        if (const auto pathIt = callee.paramDeps.find("");
            pathIt != callee.paramDeps.end()) {
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                if (const auto found = pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    for (auto dep : found->second) {
                        // Calling the parameter closure
                        // itself: record the invocation
                        // arguments on its identity
                        // dependency, so composing with
                        // the actual closure (which may
                        // claim through its arguments)
                        // names the claim.
                        if (depDepth == 0 &&
                            !dep.placeholderId.empty() &&
                            dep.args.empty() && dep.delta == 0) {
                            dep.identityPlaceholder = false;
                            dep.args = argSummaries;
                        }
                        event.paramDeps[""][1].insert(
                            std::move(dep));
                    }
                }
            }
        }
        if (const auto pathIt = callee.callDeps.find("");
            pathIt != callee.callDeps.end()) {
            std::set<Summary::ClaimDep> deps;
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                if (const auto found = pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    deps.insert(found->second.begin(),
                                found->second.end());
                }
            }
            if (!deps.empty()) {
                unionClaimSummary(
                    event,
                    applyClaimCallDeps(deps, argSummaries));
            }
        }
        for (auto term : callee.dispatches) {
            if (term.onlyDepth == 0 || term.onlyDepth == 1) {
                term.onlyDepth = 1;
                // This call is the dispatch result's
                // invocation: record its arguments so
                // resolution composes the returned
                // value's call dependencies with them
                // (`get_dispatch(ref m)(claimer)`).
                // The callee place was already extracted,
                // so the term's value path is spent.
                term.path.clear();
                if (!term.callArgs.has_value()) {
                    term.callArgs = argSummaries;
                }
                event.dispatches.push_back(std::move(term));
            }
        }
        return event;
    }
    if (dynamic_cast<const MemberExpr*>(expr) ||
        dynamic_cast<const IndexExpr*>(expr)) {
        const Summary place = claimSummaryIn(expr, env, depth + 1);
        if (place.unknown) {
            return unknownClaimSummary();
        }
        Summary event;
        const std::set<std::string> roots =
            rootsAtClaimDepth(place, 1);
        if (!roots.empty()) {
            event.claims[""][1] = roots;
        }
        return event;
    }
    if (dynamic_cast<const StringExpr*>(expr)) {
        return Summary{};
    }
    // An implicit invocation node (operator method,
    // f-string Show, Set/Map literal Hash/Equal):
    // obtaining its value claims what its operands
    // claim plus what the implicit implementation
    // claims (integrasi44 audit).
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        Summary merged = claimEventSummaryIn(
            binary->left.get(), env, depth + 1);
        if (binary->op != "is") {
            unionClaimSummary(
                merged,
                claimEventSummaryIn(
                    binary->right.get(), env, depth + 1));
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        Summary merged;
        for (const FStringPart& part : fstring->parts) {
            if (part.expr) {
                unionClaimSummary(
                    merged,
                    claimEventSummaryIn(
                        part.expr.get(), env, depth + 1));
            }
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr);
        array && (array->isSet || array->isMap)) {
        Summary merged;
        for (const auto& element : array->elements) {
            unionClaimSummary(
                merged,
                claimEventSummaryIn(
                    element.get(), env, depth + 1));
        }
        unionClaimSummary(
            merged,
            implicitClaimEventSummaryIn(
                expr, env, depth + 1));
        return merged;
    }
    return unknownClaimSummary();
}

// Static roots a view-valued expression is proven to
// exclusively claim, or nullopt when unproven. This is
// the depth-1 claim of a closure returning the value.
std::optional<std::set<std::string>>
OwnershipChecker::viewClaimsIn(const Expr* expr,
                               const ClaimEnv& env,
                               size_t depth) const {
    const Summary event = claimEventSummaryIn(expr, env, depth);
    const Summary resolved = resolveClaimDispatches(event);
    const std::set<std::string> roots =
        rootsAtClaimDepth(resolved, 1);
    if (!roots.empty()) {
        // Proven roots name a claim even when an
        // unknown or symbolic side merged in.
        return roots;
    }
    if (resolved.unknown || !resolved.dispatches.empty() ||
        resolved.paramDeps.contains("")) {
        // A dispatch whose receiver is still generic, or
        // a parameter dependency, names no concrete root
        // yet: the claim is symbolic, not proven empty.
        return std::nullopt;
    }
    return roots;
}

std::vector<BorrowToken>
OwnershipChecker::claimEventStaticTokens(
    const Expr* expr) const {
    std::vector<BorrowToken> tokens;
    if (!expr) {
        return tokens;
    }
    ClaimEnv env;
    const Summary event = claimEventSummaryIn(expr, env, 0);
    const Summary resolved = resolveClaimDispatches(event);
    for (const std::string& root :
         rootsAtClaimDepth(resolved, 1)) {
        // Only a qualified static root stamps a claim
        // token: an unqualified root here names a local
        // owner place (a `try_get_mut` cell of a local
        // Pool), whose borrow token the candidate set
        // already carries; stamping it again as a
        // static claim made the closure capturing the
        // cell conflict with itself.
        if (root.find("::") == std::string::npos) {
            continue;
        }
        BorrowToken token;
        token.rootName = root;
        token.viewKind = "ref mut";
        token.rootBindingIdentity = "static:" + root;
        tokens.push_back(std::move(token));
    }
    return tokens;
}

// Summary of a value that may hold a closure (directly,
// in a field/element, or returned by a maker).
} // namespace claw::frontend
