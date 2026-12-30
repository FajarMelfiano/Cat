#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

// Helper-store proof (integrasi60 residual, split
// from ownership_borrow_sibling_transfers.cpp): a
// local callee body stores its value parameter into
// a `ref mut` parameter place on every path --
// directly, in both branches of a branch store,
// through a forwarding helper, or as a bound-result
// store whose result the body returns intact --
// beside harmless side expressions (a compute call,
// an f-string, a println, a header read), and never
// drops, extracts, calls, or escapes the value or
// the stored element. The extraction form proves
// every return path hands an element extracted from
// one `ref mut` parameter place back intact.
// Anything else keeps the ordinary conflict; the
// proof never guesses a body is clean.
namespace claw::frontend {

using namespace ownership_detail;

namespace {

struct ProofState {
    bool stored = false;
    // Local binding holding a bound-result /
    // extraction result not yet returned: dropping
    // it would drop the handed-back element, so
    // every return must carry it and it must not
    // fall out of its block.
    std::string boundResult;
    int boundDepth = 0;
    // Whether the pending bound result may hand the
    // incoming or the replaced old element back:
    // carried with the pending result until a return
    // (or an assign into a parameter place) decides
    // the caller classification.
    bool boundIncoming = false;
    bool boundOld = false;
};

enum class ExprContext {
    Discard,
    Return,
    Bind,
    Assign,
    Tail,
};

struct ProofContext {
    FnDecl* fn = nullptr;
    std::string valueName;
    bool extractionMode = false;
    int depth = 0;
    std::set<std::pair<const FnDecl*, size_t>>*
        visitingStore = nullptr;
    std::set<const FnDecl*>* visitingExtraction =
        nullptr;
    std::optional<std::pair<size_t,
                            std::vector<std::string>>>
        target;
    std::string targetName;
    bool handBackIncoming = false;
    bool handBackOld = false;
    std::optional<size_t> paramPlaceParam;
    // Side expressions and assign targets, scanned
    // once the target is known: the target may be
    // mentioned only as a header read's receiver,
    // and never as an assign target.
    std::vector<const Expr*> sideExprs;
    std::vector<const Expr*> assignTargets;
    // Local closure bindings proven side beside the
    // store (integrasi61 residual): defined in this
    // body from a closure literal capturing only
    // body locals, with a side body. Scoped by
    // proveBlock save/restore, so a shadowing inner
    // definition never leaks out.
    std::set<std::string> sideClosures;
    // Exit-state collectors of enclosing exactly-once
    // loop/scan bodies: a `stop` appends its states
    // to the innermost collector.
    std::vector<std::vector<ProofState>*> loopExits;
    bool failed = false;
};

} // namespace

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperStore(FnDecl* fn,
                                   size_t valueIndex) const {
    const auto key = std::pair{fn, valueIndex};
    const auto cached = helperStoreProofCache.find(key);
    if (cached != helperStoreProofCache.end()) {
        return cached->second;
    }
    std::set<std::pair<const FnDecl*, size_t>> visiting;
    auto result =
        proveHelperStoreInner(fn, valueIndex, 0, visiting);
    helperStoreProofCache.emplace(key, result);
    return result;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperExtraction(FnDecl* fn) const {
    const auto cached =
        helperExtractionProofCache.find(fn);
    if (cached != helperExtractionProofCache.end()) {
        return cached->second;
    }
    std::set<const FnDecl*> visiting;
    auto result =
        proveHelperExtractionInner(fn, 0, visiting);
    helperExtractionProofCache.emplace(fn, result);
    return result;
}

// The shared body walk for the store and extraction
// proofs. Returns the proof, or nullopt when any
// path drops, escapes, or fails to store/extract.
std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperBody(FnDecl* fn,
                const std::string& valueName,
                bool extractionMode, int depth,
                std::set<std::pair<const FnDecl*, size_t>>&
                    visitingStore,
                std::set<const FnDecl*>&
                    visitingExtraction) const {
    if (!fn || !fn->body || depth > 4) {
        return std::nullopt;
    }
    const FunctionSignature* fnSig =
        semantic
            ? semantic->lookupFunctionSignature(fn)
            : nullptr;
    if (!fnSig) {
        return std::nullopt;
    }
    const bool hasSelf = !fn->params.empty() &&
        fn->params.front().isSelf;
    const auto paramType =
        [&](size_t index) -> std::optional<ResolvedType> {
        if (index == 0 && hasSelf) {
            return fnSig->receiverType;
        }
        const size_t plain = index - (hasSelf ? 1 : 0);
        if (plain < fnSig->paramTypes.size()) {
            return fnSig->paramTypes[plain];
        }
        return std::nullopt;
    };
    const auto paramIndexOf =
        [&](const std::string& name)
        -> std::optional<size_t> {
        for (size_t i = 0; i < fn->params.size(); ++i) {
            if (fn->params[i].name == name) {
                return i;
            }
        }
        return std::nullopt;
    };

    ProofContext ctx;
    ctx.fn = fn;
    ctx.valueName = valueName;
    ctx.extractionMode = extractionMode;
    ctx.depth = depth;
    ctx.visitingStore = &visitingStore;
    ctx.visitingExtraction = &visitingExtraction;

    const auto noteTarget =
        [&](size_t targetIndex,
            std::vector<std::string> path) {
            if (targetIndex >= fn->params.size()) {
                return false;
            }
            const auto targetType = paramType(targetIndex);
            if (!targetType.has_value() ||
                targetType->viewKind != "ref mut") {
                return false;
            }
            if (ctx.target.has_value()) {
                return ctx.target->first == targetIndex &&
                    ctx.target->second == path;
            }
            ctx.target = std::pair{targetIndex,
                                   std::move(path)};
            ctx.targetName = fn->params[targetIndex].name;
            return true;
        };

    // Register a local closure binding as side when
    // its literal captures only body locals (never a
    // parameter place, the value, or a pending bound
    // result) and its body is a side expression or
    // side statements: calling it beside the store
    // then reaches neither the value nor the target
    // (integrasi61 residual). Any other definition
    // of the name unregisters it.
    const auto noteSideClosure =
        [&](const std::string& name, const Expr* value,
            const std::vector<ProofState>& states) {
            ctx.sideClosures.erase(name);
            const auto* closure =
                dynamic_cast<const ClosureExpr*>(value);
            if (!closure || name == valueName ||
                paramIndexOf(name).has_value()) {
                return;
            }
            for (const ClosureCapture& capture :
                 closure->captures) {
                if (capture.name == valueName ||
                    paramIndexOf(capture.name)
                        .has_value()) {
                    return;
                }
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        capture.name ==
                            state.boundResult) {
                        return;
                    }
                }
            }
            const std::string boundName =
                states.empty()
                    ? std::string{}
                    : states.front().boundResult;
            bool side = false;
            if (closure->bodyExpr) {
                side = harmlessHelperSideExpr(
                    closure->bodyExpr.get(), valueName,
                    boundName, &ctx.sideClosures);
            } else if (closure->bodyBlock) {
                side = true;
                for (const auto& stmt :
                     closure->bodyBlock->statements) {
                    const Expr* stmtExpr = nullptr;
                    if (const auto* exprStmt =
                            dynamic_cast<
                                const ExprStmt*>(
                                stmt.get())) {
                        stmtExpr = exprStmt->expr.get();
                    } else if (const auto* bind =
                                   dynamic_cast<
                                       const BindingStmt*>(
                                       stmt.get())) {
                        if (bind->tuplePattern ||
                            paramIndexOf(bind->name)
                                .has_value() ||
                            bind->name == valueName) {
                            side = false;
                            break;
                        }
                        stmtExpr = bind->value.get();
                    } else if (const auto* ret =
                                   dynamic_cast<
                                       const ReturnStmt*>(
                                       stmt.get())) {
                        stmtExpr = ret->value.get();
                    } else if (const auto* assign =
                                   dynamic_cast<
                                       const AssignStmt*>(
                                       stmt.get())) {
                        const auto place =
                            placeRootAndPath(
                                assign->target.get());
                        if (!place.has_value() ||
                            place->first == valueName ||
                            paramIndexOf(place->first)
                                .has_value()) {
                            side = false;
                            break;
                        }
                        stmtExpr = assign->value.get();
                    } else {
                        side = false;
                        break;
                    }
                    if (stmtExpr &&
                        !harmlessHelperSideExpr(
                            stmtExpr, valueName,
                            boundName,
                            &ctx.sideClosures)) {
                        side = false;
                        break;
                    }
                }
            }
            if (side) {
                ctx.sideClosures.insert(name);
                ctx.sideExprs.push_back(value);
            }
        };

    std::vector<ProofState> returns;

    std::function<std::optional<std::vector<ProofState>>(
        const BlockStmt*, std::vector<ProofState>, int,
        std::optional<ExprContext>, const std::string&)>
        proveBlock;
    std::function<std::optional<std::vector<ProofState>>(
        const BlockStmt*, std::vector<ProofState>, int,
        std::optional<ExprContext>, const std::string&)>
        proveBlockInner;
    std::function<std::optional<std::vector<ProofState>>(
        const Expr*, ProofState, ExprContext,
        const std::string&, int)>
        classifyExpr;
    classifyExpr =
            [&](const Expr* expr, ProofState state,
                ExprContext context,
                const std::string& bindName,
                int blockDepth)
        -> std::optional<std::vector<ProofState>> {
        if (!expr || ctx.failed) {
            return std::nullopt;
        }
        // Apply the receiving context to a bound
        // result this expression produced.
        const auto applyBound =
            [&](ProofState next, bool incoming, bool old)
            -> std::optional<ProofState> {
            if (!next.boundResult.empty()) {
                return std::nullopt;
            }
            if (context == ExprContext::Discard) {
                return std::nullopt;
            }
            if (context == ExprContext::Assign &&
                bindName.rfind("\x1fparamplace", 0) ==
                    0) {
                // Kept in a parameter place the
                // caller owns (`holder =
                // kept.try_push(bag)`): that place
                // holds the handed-back element, so
                // the caller result context does not
                // decide it.
                const size_t paramIndex =
                    static_cast<size_t>(std::stoul(
                        bindName.substr(11)));
                if (ctx.paramPlaceParam.has_value() &&
                    *ctx.paramPlaceParam != paramIndex) {
                    return std::nullopt;
                }
                ctx.paramPlaceParam = paramIndex;
                next.boundIncoming = false;
                next.boundOld = false;
                return next;
            }
            if (context == ExprContext::Return) {
                ctx.handBackIncoming =
                    ctx.handBackIncoming || incoming ||
                    next.boundIncoming;
                ctx.handBackOld = ctx.handBackOld ||
                    old || next.boundOld;
                next.boundIncoming = false;
                next.boundOld = false;
                return next;
            }
            next.boundIncoming =
                next.boundIncoming || incoming;
            next.boundOld = next.boundOld || old;
            if (context == ExprContext::Tail) {
                next.boundResult = "\x1ftail";
                next.boundDepth = blockDepth;
                return next;
            }
            next.boundResult = bindName;
            next.boundDepth =
                context == ExprContext::Assign
                    ? 0
                    : blockDepth;
            return next;
        };
        // The value store transition: exactly once
        // on this path.
        const auto storeTransition =
            [&](ProofState next) -> std::optional<ProofState> {
            if (next.stored) {
                return std::nullopt;
            }
            next.stored = true;
            return next;
        };

        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto method =
                resolveMethodSignature(
                    call->callee.get());
            const bool builtinMethod =
                method.has_value() && method->isBuiltin;
            // Growth / bound-result / extraction
            // builtin on a place.
            if (member && builtinMethod &&
                (method->name == "push" ||
                 method->name == "alloc" ||
                 method->name == "try_push" ||
                 method->name == "insert" ||
                 method->name == "replace" ||
                 method->name == "pop" ||
                 method->name == "remove")) {
                const bool growth =
                    method->name == "push" ||
                    method->name == "alloc";
                const bool bound =
                    method->name == "try_push" ||
                    method->name == "insert" ||
                    method->name == "replace";
                const bool extraction =
                    method->name == "pop" ||
                    method->name == "remove";
                if (extraction &&
                    !((method->name == "pop" &&
                       (method->receiverType.name ==
                            "Vec" ||
                        method->receiverType.name ==
                            "Queue")) ||
                      (method->name == "remove" &&
                       method->receiverType.name ==
                           "Map"))) {
                    return std::nullopt;
                }
                const size_t valueArg =
                    method->name == "insert" ||
                            method->name == "replace"
                        ? 1
                        : 0;
                const bool storesValue =
                    !extractionMode && !extraction &&
                    valueArg < call->args.size() &&
                    aggregateMovesValueOnce(
                        call->args[valueArg].get(),
                        valueName);
                const auto place = placeRootAndPath(
                    member->object.get());
                if (!place.has_value() ||
                    place->first == valueName ||
                    (!state.boundResult.empty() &&
                     place->first == state.boundResult)) {
                    return std::nullopt;
                }
                // Other arguments are side expressions
                // (an insert key, a replace index, a
                // remove key borrow of a plain key).
                for (size_t i = 0; i < call->args.size();
                     ++i) {
                    if (!extraction && i == valueArg &&
                        storesValue) {
                        continue;
                    }
                    const Expr* arg = call->args[i].get();
                    if (const auto* borrow =
                            dynamic_cast<const BorrowExpr*>(
                                arg)) {
                        // `table.remove(ref key)`: a
                        // shared borrow of a side place.
                        if (borrow->isMutable ||
                            !harmlessHelperSideExpr(
                                     borrow->target.get(),
                                     valueName,
                                     state.boundResult,
                                     &ctx.sideClosures)) {
                            return std::nullopt;
                        }
                        ctx.sideExprs.push_back(
                            borrow->target.get());
                        continue;
                    }
                    if (!harmlessHelperSideExpr(
                            arg, valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                    ctx.sideExprs.push_back(arg);
                }
                if (extraction) {
                    if (!extractionMode) {
                        // Extracting beside the store
                        // could drop the stored
                        // element: never a side form.
                        return std::nullopt;
                    }
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    if (!targetIndex.has_value() ||
                        !noteTarget(*targetIndex,
                                    place->second)) {
                        return std::nullopt;
                    }
                    auto next = storeTransition(state);
                    if (!next.has_value()) {
                        return std::nullopt;
                    }
                    auto applied =
                        applyBound(*next, false, false);
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    return std::vector{*applied};
                }
                if (storesValue) {
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    if (!targetIndex.has_value() ||
                        !noteTarget(*targetIndex,
                                    place->second)) {
                        return std::nullopt;
                    }
                    auto next = storeTransition(state);
                    if (!next.has_value()) {
                        return std::nullopt;
                    }
                    if (growth) {
                        // `kept.push(bag)` /
                        // `id = kept.alloc(bag)` /
                        // `return kept.alloc(bag)`.
                        return std::vector{*next};
                    }
                    auto applied = applyBound(
                        *next,
                        method->name == "try_push",
                        method->name != "try_push");
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    return std::vector{*applied};
                }
                // Another element stored beside the
                // value (`kept.push(other)`,
                // `val r = kept.try_push(other)`):
                // growth drops nothing; a bound
                // result must be kept exactly as the
                // value's own would, or the old /
                // handed-back element could be the
                // guarded one. The receiver place is
                // scanned as a side expression, so a
                // store into the proven target is
                // admitted only through this arm's
                // bound-keeping rule, never as a
                // plain side mention.
                if (exprMentionsName(member->object.get(),
                                     valueName)) {
                    return std::nullopt;
                }
                if (growth) {
                    return std::vector{state};
                }
                auto applied = applyBound(state, false,
                                          false);
                if (!applied.has_value()) {
                    return std::nullopt;
                }
                return std::vector{*applied};
            }
            // Forwarding through a proven helper, or
            // a plain-`fn` side call.
            const auto innerMethod =
                resolveMethodSignature(
                    call->callee.get());
            const FunctionSignature* innerSig =
                innerMethod.has_value()
                    ? &innerMethod->function
                    : resolveCallSignature(
                          call->callee.get());
            if (innerSig && !innerSig->identity.empty() &&
                !(innerMethod.has_value() &&
                  innerMethod->isBuiltin)) {
                const auto innerDeclIt =
                    fnDeclsByIdentity.find(
                        innerSig->identity);
                FnDecl* innerDecl =
                    innerDeclIt == fnDeclsByIdentity.end()
                        ? nullptr
                        : innerDeclIt->second;
                if (innerDecl) {
                    std::vector<const Expr*> inputs;
                    if (innerMethod.has_value()) {
                        if (const auto* innerMember =
                                dynamic_cast<
                                    const MemberExpr*>(
                                    call->callee.get())) {
                            inputs.push_back(
                                innerMember->object.get());
                        }
                    }
                    for (const auto& input : call->args) {
                        inputs.push_back(input.get());
                    }
                    // Extraction forwarding.
                    if (extractionMode) {
                        if (auto inner = proveHelperExtractionInner(
                                    innerDecl, depth + 1,
                                    visitingExtraction);
                            inner.has_value() &&
                            inner->targetParam <
                                inputs.size()) {
                            const auto place =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam]);
                            if (place.has_value()) {
                                const auto targetIndex =
                                    paramIndexOf(
                                        place->first);
                                std::vector<std::string>
                                    path = place->second;
                                path.insert(
                                    path.end(),
                                    inner->path.begin(),
                                    inner->path.end());
                                if (targetIndex
                                        .has_value() &&
                                    noteTarget(*targetIndex,
                                               path)) {
                                    auto next =
                                        storeTransition(
                                            state);
                                    if (!next.has_value()) {
                                        return std::nullopt;
                                    }
                                    if (inner
                                            ->paramPlaceParam
                                            .has_value()) {
                                        if (*inner
                                                 ->paramPlaceParam >=
                                            inputs.size()) {
                                            return std::nullopt;
                                        }
                                        const auto holder =
                                            placeRootAndPath(
                                                inputs[*inner
                                                           ->paramPlaceParam]);
                                        const auto holderIndex =
                                            holder.has_value()
                                                ? paramIndexOf(
                                                      holder
                                                          ->first)
                                                : std::nullopt;
                                        if (!holderIndex
                                                 .has_value() ||
                                            (ctx.paramPlaceParam
                                                 .has_value() &&
                                             *ctx.paramPlaceParam !=
                                                 *holderIndex)) {
                                            return std::nullopt;
                                        }
                                        ctx.paramPlaceParam =
                                            holderIndex;
                                        return std::vector{
                                            *next};
                                    }
                                    auto applied =
                                        applyBound(
                                            *next, false,
                                            false);
                                    if (!applied
                                             .has_value()) {
                                        return std::nullopt;
                                    }
                                    return std::vector{
                                        *applied};
                                }
                            }
                        }
                    }
                    // Value forwarding.
                    if (!extractionMode) {
                        for (size_t i = 0;
                             i < inputs.size(); ++i) {
                            if (!aggregateMovesValueOnce(
                                    inputs[i], valueName)) {
                                continue;
                            }
                            auto inner = proveHelperStoreInner(
                                    innerDecl, i, depth + 1,
                                    visitingStore);
                            if (!inner.has_value() ||
                                inner->targetParam >=
                                    inputs.size()) {
                                continue;
                            }
                            const auto place =
                                placeRootAndPath(
                                    inputs[inner
                                               ->targetParam]);
                            if (!place.has_value()) {
                                continue;
                            }
                            const auto targetIndex =
                                paramIndexOf(place->first);
                            if (!targetIndex.has_value()) {
                                continue;
                            }
                            std::vector<std::string> path =
                                place->second;
                            path.insert(
                                path.end(),
                                inner->path.begin(),
                                inner->path.end());
                            if (!noteTarget(*targetIndex,
                                            path)) {
                                return std::nullopt;
                            }
                            // Every other input is a
                            // side expression; the
                            // target input is the
                            // proven place itself.
                            for (size_t j = 0;
                                 j < inputs.size(); ++j) {
                                if (j == i ||
                                    j == inner
                                             ->targetParam) {
                                    continue;
                                }
                                if (!harmlessHelperSideExpr(
                                             inputs[j],
                                             valueName,
                                             state
                                                 .boundResult, &ctx.sideClosures)) {
                                    return std::nullopt;
                                }
                                ctx.sideExprs.push_back(
                                    inputs[j]);
                            }
                            auto next =
                                storeTransition(state);
                            if (!next.has_value()) {
                                return std::nullopt;
                            }
                            if (inner->paramPlaceParam
                                    .has_value()) {
                                if (*inner
                                         ->paramPlaceParam >=
                                    inputs.size()) {
                                    return std::nullopt;
                                }
                                const auto holder =
                                    placeRootAndPath(
                                        inputs[*inner
                                                   ->paramPlaceParam]);
                                const auto holderIndex =
                                    holder.has_value()
                                        ? paramIndexOf(
                                              holder->first)
                                        : std::nullopt;
                                if (!holderIndex
                                         .has_value() ||
                                    (ctx.paramPlaceParam
                                         .has_value() &&
                                     *ctx.paramPlaceParam !=
                                         *holderIndex)) {
                                    return std::nullopt;
                                }
                                ctx.paramPlaceParam =
                                    holderIndex;
                                if (!inner
                                         ->handBackIncoming &&
                                    !inner->handBackOld) {
                                    return std::vector{
                                        *next};
                                }
                            } else if (!inner
                                            ->handBackIncoming &&
                                       !inner
                                            ->handBackOld) {
                                return std::vector{*next};
                            }
                            auto applied = applyBound(
                                *next,
                                inner->handBackIncoming,
                                inner->handBackOld);
                            if (!applied.has_value()) {
                                return std::nullopt;
                            }
                            return std::vector{*applied};
                        }
                    }
                    // Another value stored or extracted
                    // through a helper beside the
                    // store, result kept: the same
                    // bound-keeping rule as the direct
                    // other-element store. A plain
                    // growth forward drops nothing.
                    for (size_t i = 0; i < inputs.size();
                         ++i) {
                        auto inner = proveHelperStoreInner(
                                innerDecl, i, depth + 1,
                                visitingStore);
                        if (!inner.has_value() ||
                            inner->targetParam >=
                                inputs.size()) {
                            continue;
                        }
                        // The stored argument and the
                        // target place mention neither
                        // the value nor the pending
                        // bound result.
                        if (exprMentionsName(inputs[i],
                                             valueName) ||
                            (!state.boundResult.empty() &&
                             exprMentionsName(
                                 inputs[i],
                                 state.boundResult)) ||
                            exprMentionsName(
                                inputs[inner->targetParam],
                                valueName)) {
                            continue;
                        }
                        for (size_t j = 0;
                             j < inputs.size(); ++j) {
                            if (j == i ||
                                j == inner->targetParam) {
                                continue;
                            }
                            if (!harmlessHelperSideExpr(
                                         inputs[j],
                                         valueName,
                                         state
                                             .boundResult, &ctx.sideClosures)) {
                                return std::nullopt;
                            }
                            ctx.sideExprs.push_back(
                                inputs[j]);
                        }
                        if (inner->paramPlaceParam
                                .has_value() &&
                            !inner->handBackIncoming &&
                            !inner->handBackOld) {
                            return std::vector{state};
                        }
                        if (!inner->handBackIncoming &&
                            !inner->handBackOld) {
                            return std::vector{state};
                        }
                        auto applied = applyBound(
                            state, false, false);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        return std::vector{*applied};
                    }
                }
            }
        }
        // Aggregate / wrapper carrying a bound store,
        // the pending bound result, or side parts.
        const auto classifyParts =
            [&](const std::vector<const Expr*>& parts)
            -> std::optional<std::vector<ProofState>> {
            std::vector<ProofState> states{state};
            for (const Expr* part : parts) {
                std::vector<ProofState> next;
                for (const ProofState& current : states) {
                    auto classified = classifyExpr(
                        part, current, ExprContext::Tail,
                        "", blockDepth);
                    if (!classified.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                classified->begin(),
                                classified->end());
                }
                states = std::move(next);
            }
            std::vector<ProofState> out;
            for (ProofState current : states) {
                if (current.boundResult == "\x1ftail") {
                    current.boundResult.clear();
                    auto applied =
                        applyBound(current, false, false);
                    if (!applied.has_value()) {
                        return std::nullopt;
                    }
                    out.push_back(*applied);
                } else {
                    out.push_back(current);
                }
            }
            return out;
        };
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& element : tuple->elements) {
                parts.push_back(element.get());
            }
            return classifyParts(parts);
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& element : array->elements) {
                parts.push_back(element.get());
            }
            return classifyParts(parts);
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(expr)) {
            std::vector<const Expr*> parts;
            for (const auto& field : shape->fields) {
                parts.push_back(field.value.get());
            }
            return classifyParts(parts);
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get());
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto* memberObject =
                member ? dynamic_cast<const IdentExpr*>(
                             member->object.get())
                       : nullptr;
            const bool wrapper =
                (calleeIdent &&
                 !calleeIdent->name.empty() &&
                 calleeIdent->name.front() >= 'A' &&
                 calleeIdent->name.front() <= 'Z') ||
                (member && member->member == "new" &&
                 memberObject &&
                 memberObject->name == "Anchor");
            if (wrapper) {
                std::vector<const Expr*> parts;
                for (const auto& arg : call->args) {
                    parts.push_back(arg.get());
                }
                return classifyParts(parts);
            }
        }
        // Pending bound result carried intact.
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(expr)) {
            if (!state.boundResult.empty() &&
                ident->name == state.boundResult) {
                if (context == ExprContext::Discard) {
                    return std::nullopt;
                }
                ProofState next = state;
                next.boundResult.clear();
                auto applied =
                    applyBound(next, false, false);
                if (!applied.has_value()) {
                    return std::nullopt;
                }
                return std::vector{*applied};
            }
        }
        // Branch expression: every branch proves the
        // same store/extract and tail value.
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            if (!harmlessHelperSideExpr(
                    ifExpr->condition.get(), valueName,
                    state.boundResult,
                                     &ctx.sideClosures)) {
                return std::nullopt;
            }
            ctx.sideExprs.push_back(
                ifExpr->condition.get());
            auto thenStates = proveBlock(
                ifExpr->thenBlock.get(),
                std::vector{state}, blockDepth + 1,
                ExprContext::Tail, "");
            auto elseStates = proveBlock(
                ifExpr->elseBlock.get(),
                std::vector{state}, blockDepth + 1,
                ExprContext::Tail, "");
            if (!thenStates.has_value() ||
                !elseStates.has_value()) {
                return std::nullopt;
            }
            std::vector<ProofState> out;
            for (auto* branchStates :
                 {&*thenStates, &*elseStates}) {
                for (ProofState current : *branchStates) {
                    if (current.boundResult ==
                        "\x1ftail") {
                        current.boundResult.clear();
                        auto applied = applyBound(
                            current, false, false);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        out.push_back(*applied);
                    } else {
                        out.push_back(current);
                    }
                }
            }
            return out;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            if (pick->branches.empty() ||
                !harmlessHelperSideExpr(
                    pick->value.get(), valueName,
                    state.boundResult,
                                     &ctx.sideClosures)) {
                return std::nullopt;
            }
            ctx.sideExprs.push_back(pick->value.get());
            std::vector<ProofState> out;
            for (const PickBranch& branch :
                 pick->branches) {
                for (const std::string& binding :
                     branch.bindings) {
                    if (paramIndexOf(binding)
                            .has_value() ||
                        binding == valueName ||
                        (!state.boundResult.empty() &&
                         binding == state.boundResult)) {
                        return std::nullopt;
                    }
                }
                auto branchStates = proveBlock(
                    branch.body.get(),
                    std::vector{state}, blockDepth + 1,
                    ExprContext::Tail, "");
                if (!branchStates.has_value()) {
                    return std::nullopt;
                }
                for (ProofState current :
                     *branchStates) {
                    if (current.boundResult ==
                        "\x1ftail") {
                        current.boundResult.clear();
                        auto applied = applyBound(
                            current, false, false);
                        if (!applied.has_value()) {
                            return std::nullopt;
                        }
                        out.push_back(*applied);
                    } else {
                        out.push_back(current);
                    }
                }
            }
            return out;
        }
        // Side expression beside the store.
        if (harmlessHelperSideExpr(
                expr, valueName, state.boundResult,
                                     &ctx.sideClosures)) {
            ctx.sideExprs.push_back(expr);
            return std::vector{state};
        }
        return std::nullopt;
    };

    const auto dedupStates =
        [](std::vector<ProofState> states) {
            std::vector<ProofState> out;
            for (const ProofState& state : states) {
                bool present = false;
                for (const ProofState& kept : out) {
                    present = present ||
                        (kept.stored == state.stored &&
                         kept.boundResult ==
                             state.boundResult &&
                         kept.boundDepth ==
                             state.boundDepth &&
                         kept.boundIncoming ==
                             state.boundIncoming &&
                         kept.boundOld == state.boundOld);
                }
                if (!present) {
                    out.push_back(state);
                }
            }
            return out;
        };

    proveBlockInner =
        [&](const BlockStmt* block,
            std::vector<ProofState> states, int blockDepth,
            std::optional<ExprContext> tailContext,
            const std::string& tailBindName)
        -> std::optional<std::vector<ProofState>> {
        if (!block) {
            return std::nullopt;
        }
        for (size_t index = 0;
             index < block->statements.size(); ++index) {
            const Stmt* stmt =
                block->statements[index].get();
            const bool last =
                index + 1 == block->statements.size();
            std::vector<ProofState> next;
            const auto collect =
                [&](std::optional<std::vector<ProofState>>
                        classified) {
                    if (!classified.has_value()) {
                        return false;
                    }
                    next.insert(next.end(),
                                classified->begin(),
                                classified->end());
                    return true;
                };
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                const ExprContext context =
                    last && tailContext.has_value()
                        ? *tailContext
                        : ExprContext::Discard;
                for (const ProofState& state : states) {
                    if (!collect(classifyExpr(
                            exprStmt->expr.get(), state,
                            context, tailBindName,
                            blockDepth))) {
                        return std::nullopt;
                    }
                }
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                // A binding shadowing a parameter (or
                // the pending bound result) makes
                // every later mention ambiguous.
                if (bind->tuplePattern ||
                    paramIndexOf(bind->name).has_value()) {
                    return std::nullopt;
                }
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        bind->name == state.boundResult) {
                        return std::nullopt;
                    }
                    if (!bind->value) {
                        next.push_back(state);
                        continue;
                    }
                    if (!collect(classifyExpr(
                            bind->value.get(), state,
                            ExprContext::Bind, bind->name,
                            blockDepth))) {
                        return std::nullopt;
                    }
                }
                if (bind->value) {
                    noteSideClosure(bind->name,
                                    bind->value.get(),
                                    states);
                } else {
                    ctx.sideClosures.erase(bind->name);
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (assign->op != "=") {
                    return std::nullopt;
                }
                const auto place = placeRootAndPath(
                    assign->target.get());
                if (!place.has_value() ||
                    place->first == valueName) {
                    return std::nullopt;
                }
                ctx.assignTargets.push_back(
                    assign->target.get());
                for (const ProofState& state : states) {
                    // Assigning over the pending bound
                    // result drops the handed-back
                    // element unless the value carries
                    // it (classifyExpr decides that
                    // through the transfer arm; a
                    // value that does not mention it
                    // drops it here).
                    if (!state.boundResult.empty() &&
                        place->first ==
                            state.boundResult &&
                        !exprMentionsName(
                            assign->value.get(),
                            state.boundResult)) {
                        return std::nullopt;
                    }
                    if (!collect(classifyExpr(
                            assign->value.get(), state,
                            ExprContext::Assign,
                            paramIndexOf(place->first)
                                    .has_value()
                                ? "\x1fparamplace" +
                                      std::to_string(
                                          *paramIndexOf(
                                              place
                                                  ->first))
                                : place->first,
                            blockDepth))) {
                        return std::nullopt;
                    }
                }
                if (place->second.empty()) {
                    noteSideClosure(place->first,
                                    assign->value.get(),
                                    states);
                } else {
                    ctx.sideClosures.erase(place->first);
                }
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                for (const ProofState& state : states) {
                    std::vector<ProofState> classified;
                    if (ret->value) {
                        auto result = classifyExpr(
                            ret->value.get(), state,
                            ExprContext::Return, "",
                            blockDepth);
                        if (!result.has_value()) {
                            return std::nullopt;
                        }
                        classified = std::move(*result);
                    } else {
                        classified = {state};
                    }
                    for (const ProofState& done :
                         classified) {
                        // A return before the store
                        // drops the value; a return
                        // that leaves the bound result
                        // behind drops the
                        // handed-back element.
                        if (!done.stored ||
                            !done.boundResult.empty()) {
                            return std::nullopt;
                        }
                        returns.push_back(done);
                    }
                }
                // No fallthrough past a return.
                next.clear();
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(
                               stmt)) {
                for (const ProofState& state : states) {
                    if (!harmlessHelperSideExpr(
                            ifStmt->condition.get(),
                            valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                ctx.sideExprs.push_back(
                    ifStmt->condition.get());
                auto thenStates = proveBlock(
                    ifStmt->thenBlock.get(), states,
                    blockDepth + 1, std::nullopt, "");
                if (!thenStates.has_value()) {
                    return std::nullopt;
                }
                next.insert(next.end(),
                            thenStates->begin(),
                            thenStates->end());
                if (ifStmt->elseBlock) {
                    auto elseStates = proveBlock(
                        ifStmt->elseBlock.get(), states,
                        blockDepth + 1, std::nullopt,
                        "");
                    if (!elseStates.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                elseStates->begin(),
                                elseStates->end());
                } else {
                    next.insert(next.end(), states.begin(),
                                states.end());
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickStmt*>(
                               stmt)) {
                if (pick->branches.empty()) {
                    return std::nullopt;
                }
                for (const ProofState& state : states) {
                    if (!harmlessHelperSideExpr(
                            pick->value.get(), valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                ctx.sideExprs.push_back(
                    pick->value.get());
                for (const PickBranch& branch :
                     pick->branches) {
                    for (const std::string& binding :
                         branch.bindings) {
                        if (paramIndexOf(binding)
                                .has_value() ||
                            binding == valueName) {
                            return std::nullopt;
                        }
                        for (const ProofState& state :
                             states) {
                            if (!state.boundResult
                                     .empty() &&
                                binding ==
                                    state.boundResult) {
                                return std::nullopt;
                            }
                        }
                    }
                    for (const std::string& binding :
                         branch.bindings) {
                        ctx.sideClosures.erase(binding);
                    }
                    auto branchStates = proveBlock(
                        branch.body.get(), states,
                        blockDepth + 1, std::nullopt,
                        "");
                    if (!branchStates.has_value()) {
                        return std::nullopt;
                    }
                    next.insert(next.end(),
                                branchStates->begin(),
                                branchStates->end());
                }
            } else if (const auto* inner =
                           dynamic_cast<const BlockStmt*>(
                               stmt)) {
                auto innerStates = proveBlock(
                    inner, states, blockDepth + 1,
                    std::nullopt, "");
                if (!innerStates.has_value()) {
                    return std::nullopt;
                }
                next = std::move(*innerStates);
            } else if (dynamic_cast<const StopStmt*>(
                           stmt)) {
                // `stop` leaves the innermost
                // exactly-once loop/scan body with its
                // current states; outside one it proves
                // nothing.
                if (ctx.loopExits.empty()) {
                    return std::nullopt;
                }
                ctx.loopExits.back()->insert(
                    ctx.loopExits.back()->end(),
                    states.begin(), states.end());
                next.clear();
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(
                               stmt)) {
                // An unconditional loop whose body
                // stores and then stops or returns on
                // every path runs the store exactly
                // once (`loop { kept.push(bag) stop }`,
                // integrasi61 residual). A conditional
                // loop may run zero times, and a body
                // path falling through would iterate
                // again: both stay conservative. A
                // `skip` likewise never proves.
                const auto* condition =
                    loop->condition
                        ? dynamic_cast<const BoolExpr*>(
                              loop->condition.get())
                        : nullptr;
                if ((loop->condition &&
                     (!condition || !condition->value)) ||
                    !loop->body) {
                    return std::nullopt;
                }
                std::vector<ProofState> exits;
                ctx.loopExits.push_back(&exits);
                auto fallthrough = proveBlock(
                    loop->body.get(), states,
                    blockDepth + 1, std::nullopt, "");
                ctx.loopExits.pop_back();
                if (!fallthrough.has_value() ||
                    !fallthrough->empty()) {
                    return std::nullopt;
                }
                next = std::move(exits);
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(
                               stmt)) {
                // A scan over a provably nonempty
                // literal whose body stores and then
                // stops or returns on every path runs
                // the store exactly once on its first
                // element (`scan n over vec[1] {
                // kept.push(bag) stop }`, integrasi61
                // residual); an exactly-one literal
                // also proves a falling-through body.
                // A scan over a parameter or another
                // place may run zero times and stays
                // conservative.
                if (!scan->body || !scan->iterable ||
                    paramIndexOf(scan->itemName)
                        .has_value() ||
                    scan->itemName == valueName ||
                    (!scan->indexName.empty() &&
                     (paramIndexOf(scan->indexName)
                          .has_value() ||
                      scan->indexName == valueName))) {
                    return std::nullopt;
                }
                for (const ProofState& state : states) {
                    if (!state.boundResult.empty() &&
                        (scan->itemName ==
                             state.boundResult ||
                         scan->indexName ==
                             state.boundResult)) {
                        return std::nullopt;
                    }
                    if (!harmlessHelperSideExpr(
                            scan->iterable.get(),
                            valueName,
                            state.boundResult,
                            &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                }
                bool nonempty = false;
                bool exactlyOne = false;
                if (const auto* array =
                        dynamic_cast<const ArrayExpr*>(
                            scan->iterable.get())) {
                    const size_t count =
                        array->isMap
                            ? array->elements.size() / 2
                            : array->elements.size();
                    nonempty = count >= 1;
                    exactlyOne = count == 1;
                } else if (const auto* string =
                               dynamic_cast<
                                   const StringExpr*>(
                                   scan->iterable
                                       .get())) {
                    nonempty = !string->value.empty();
                    exactlyOne =
                        string->value.size() == 1;
                } else if (const auto* range =
                               dynamic_cast<
                                   const BinaryExpr*>(
                                   scan->iterable
                                       .get());
                           range &&
                           (range->op == ".." ||
                            range->op == "..=")) {
                    const auto literalInt =
                        [](const Expr* expr)
                        -> std::optional<long long> {
                        const auto* intExpr =
                            dynamic_cast<
                                const IntExpr*>(expr);
                        if (!intExpr) {
                            return std::nullopt;
                        }
                        try {
                            return std::stoll(
                                intExpr->value);
                        } catch (...) {
                            return std::nullopt;
                        }
                    };
                    const auto start =
                        literalInt(range->left.get());
                    const auto end =
                        literalInt(range->right.get());
                    if (start.has_value() &&
                        end.has_value()) {
                        const long long count =
                            *end - *start +
                            (range->op == "..=" ? 1 : 0);
                        nonempty = count >= 1;
                        exactlyOne = count == 1;
                    }
                }
                if (!nonempty) {
                    return std::nullopt;
                }
                ctx.sideExprs.push_back(
                    scan->iterable.get());
                ctx.sideClosures.erase(scan->itemName);
                if (!scan->indexName.empty()) {
                    ctx.sideClosures.erase(
                        scan->indexName);
                }
                std::vector<ProofState> exits;
                ctx.loopExits.push_back(&exits);
                auto fallthrough = proveBlock(
                    scan->body.get(), states,
                    blockDepth + 1, std::nullopt, "");
                ctx.loopExits.pop_back();
                if (!fallthrough.has_value() ||
                    (!exactlyOne &&
                     !fallthrough->empty())) {
                    return std::nullopt;
                }
                next = std::move(exits);
                next.insert(next.end(),
                            fallthrough->begin(),
                            fallthrough->end());
            } else {
                // Scopes, try, raw, skip: a store
                // inside one is not proven exactly
                // once, so it never proves the
                // unconditional store.
                return std::nullopt;
            }
            states = dedupStates(std::move(next));
            if (states.empty() && !last) {
                // Every path returned; statements
                // after are unreachable. Sema flags
                // them dead; the proof stands on the
                // returns alone.
                return states;
            }
        }
        // A bound result bound in this block drops
        // at its end unless a return carried it out
        // or an assign transferred it to an outer
        // place (boundDepth 0).
        for (const ProofState& state : states) {
            if (!state.boundResult.empty() &&
                state.boundResult != "\x1ftail" &&
                state.boundDepth >= blockDepth &&
                blockDepth > 0) {
                return std::nullopt;
            }
        }
        return states;
    };
    proveBlock =
        [&](const BlockStmt* block,
            std::vector<ProofState> states,
            int blockDepth,
            std::optional<ExprContext> tailContext,
            const std::string& tailBindName)
        -> std::optional<std::vector<ProofState>> {
        // Side-closure registrations are scoped to
        // the block that defines them.
        const std::set<std::string> saved =
            ctx.sideClosures;
        auto result = proveBlockInner(
            block, std::move(states), blockDepth,
            tailContext, tailBindName);
        ctx.sideClosures = saved;
        return result;
    };

    const bool returnsValue =
        fnSig->returnType.name != "Unit";
    auto fallthrough = proveBlock(
        fn->body.get(), std::vector{ProofState{}}, 0,
        returnsValue
            ? std::optional<ExprContext>(
                  ExprContext::Return)
            : std::nullopt,
        "");
    if (!fallthrough.has_value() ||
        !ctx.target.has_value()) {
        return std::nullopt;
    }
    for (const ProofState& state : *fallthrough) {
        // Falling off the end is the Unit return: the
        // value must be stored and no bound result
        // may drop with the frame. A value-returning
        // body falling through has no tail value to
        // carry a bound result out.
        if (!state.stored ||
            !state.boundResult.empty()) {
            return std::nullopt;
        }
    }
    if (returns.empty() && fallthrough->empty()) {
        return std::nullopt;
    }
    // The proven target is mentioned only as a
    // header read's receiver in every side
    // expression, and never as an assign target: any
    // other mention (a pop, a reset, a hand-off, an
    // extraction beside the store) could drop the
    // stored element before the carrier's last use.
    for (const Expr* side : ctx.sideExprs) {
        if (!targetOnlyHeaderRead(side,
                                  ctx.targetName)) {
            return std::nullopt;
        }
    }
    for (const Expr* target : ctx.assignTargets) {
        if (exprMentionsName(target, ctx.targetName)) {
            return std::nullopt;
        }
    }
    HelperStoreProof proof;
    proof.targetParam = ctx.target->first;
    proof.path = ctx.target->second;
    proof.handBackIncoming = ctx.handBackIncoming;
    proof.handBackOld = ctx.handBackOld;
    proof.paramPlaceParam = ctx.paramPlaceParam;
    return proof;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperStoreInner(
    FnDecl* fn, size_t valueIndex, int depth,
    std::set<std::pair<const FnDecl*, size_t>>&
        visiting) const {
    if (!fn || !fn->body || depth > 4 ||
        valueIndex >= fn->params.size() ||
        fn->params[valueIndex].isSelf ||
        !visiting.emplace(fn, valueIndex).second) {
        return std::nullopt;
    }
    const FunctionSignature* fnSig =
        semantic ? semantic->lookupFunctionSignature(fn)
                 : nullptr;
    if (!fnSig) {
        return std::nullopt;
    }
    const bool hasSelf = !fn->params.empty() &&
        fn->params.front().isSelf;
    const size_t plain =
        valueIndex - (hasSelf ? 1 : 0);
    if (plain >= fnSig->paramTypes.size() ||
        !fnSig->paramTypes[plain].viewKind.empty()) {
        return std::nullopt;
    }
    std::set<const FnDecl*> visitingExtraction;
    auto result = proveHelperBody(
        fn, fn->params[valueIndex].name, false, depth,
        visiting, visitingExtraction);
    visiting.erase({fn, valueIndex});
    return result;
}

std::optional<OwnershipChecker::HelperStoreProof>
OwnershipChecker::proveHelperExtractionInner(
    FnDecl* fn, int depth,
    std::set<const FnDecl*>& visiting) const {
    if (!fn || !fn->body || depth > 4 ||
        !visiting.emplace(fn).second) {
        return std::nullopt;
    }
    std::set<std::pair<const FnDecl*, size_t>>
        visitingStore;
    auto result = proveHelperBody(
        fn, "\x1fnone", true, depth, visitingStore,
        visiting);
    visiting.erase(fn);
    return result;
}

} // namespace claw::frontend
