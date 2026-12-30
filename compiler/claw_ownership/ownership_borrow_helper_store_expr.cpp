#include "claw_ownership/ownership_borrow_helper_store_walker.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>

// Helper-store proof expression classifier
// (integrasi63 residual split): one expression of
// the helper body beside/performing the proven
// store or extraction. See
// ownership_borrow_helper_store_proof.cpp for the
// proof grammar.
namespace claw::frontend {

using namespace ownership_detail;

using ProofState = helper_store_detail::ProofState;
using ExprContext = helper_store_detail::ExprContext;
using CountMap = ownership_detail::HelperCountMap;

std::optional<std::vector<ProofState>>
OwnershipChecker::HelperStoreProofWalker::classifyExpr(
    const Expr* expr, ProofState state,
    ExprContext context, const std::string& bindName,
    int blockDepth) {
    if (!expr || ctx.failed) {
        return std::nullopt;
    }
    // Apply the receiving context to a bound
    // result this expression produced.
    const auto applyBound =
        [&](ProofState next, bool incoming, bool old,
            bool otherOld = false)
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
            if (otherOld || next.boundOtherOld) {
                // The old element of another
                // element's bound store kept in a
                // parameter place beside the
                // value's own handed-back result
                // needs a second keeping place
                // the summary does not carry:
                // stay conservative rather than
                // clone the guard to the wrong
                // place (integrasi62 audit).
                return std::nullopt;
            }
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
                old || otherOld || next.boundOld ||
                next.boundOtherOld;
            next.boundIncoming = false;
            next.boundOld = false;
            next.boundOtherOld = false;
            return next;
        }
        next.boundIncoming =
            next.boundIncoming || incoming;
        next.boundOld = next.boundOld || old;
        next.boundOtherOld =
            next.boundOtherOld || otherOld;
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
            checker.resolveMethodSignature(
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
                !ctx.extractionMode && !extraction &&
                valueArg < call->args.size() &&
                aggregateMovesValueOnce(
                    call->args[valueArg].get(),
                    ctx.valueName);
            const auto place = placeRootAndPath(
                member->object.get());
            if (!place.has_value() ||
                place->first == ctx.valueName ||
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
                        !checker.harmlessHelperSideExpr(
                                 borrow->target.get(),
                                 ctx.valueName,
                                 state.boundResult,
                                 &ctx.sideClosures)) {
                        return std::nullopt;
                    }
                    ctx.sideExprs.push_back(
                        borrow->target.get());
                    continue;
                }
                if (!checker.harmlessHelperSideExpr(
                        arg, ctx.valueName,
                        state.boundResult,
                        &ctx.sideClosures)) {
                    return std::nullopt;
                }
                ctx.sideExprs.push_back(arg);
            }
            if (extraction) {
                if (!ctx.extractionMode) {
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
                {
                    std::vector<std::string> key{
                        place->first};
                    key.insert(
                        key.end(),
                        place->second.begin(),
                        place->second.end());
                    applyCountEffect(*next, key,
                                     "shrink");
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
                {
                    std::vector<std::string> key{
                        place->first};
                    key.insert(
                        key.end(),
                        place->second.begin(),
                        place->second.end());
                    applyCountEffect(
                        *next, key,
                        growth ? "grow"
                        : method->name ==
                                "try_push"
                            ? "unknown"
                            : "insert");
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
                                 ctx.valueName)) {
                return std::nullopt;
            }
            // Another element stored into a
            // parameter place beside the value
            // store changes that place's exact
            // count beyond the value store's own
            // effect, and a bound insert/replace
            // of it hands back an old element
            // that may be the guarded one already
            // stored there or the value just
            // stored and replaced back out: the
            // summary must say both, or the
            // caller assigned over that old
            // element, or dropped the container
            // after a pop the count claimed
            // emptied it, while the carrier read
            // after (integrasi62 audit). A store
            // into a body-local container reaches
            // neither and stays exact; its local
            // count is still tracked for scans
            // over it (integrasi62 residual).
            const bool receiverParam =
                paramIndexOf(place->first)
                    .has_value();
            if (receiverParam) {
                ctx.countUnproven = true;
            }
            {
                ProofState counted = state;
                if (const auto receiverPlace =
                        placeRootAndPath(
                            member->object.get())) {
                    std::vector<std::string> key{
                        receiverPlace->first};
                    key.insert(
                        key.end(),
                        receiverPlace->second
                            .begin(),
                        receiverPlace->second
                            .end());
                    applyCountEffect(
                        counted, key,
                        extraction ? "shrink"
                        : growth ? "grow"
                        : method->name ==
                                "try_push"
                            ? "unknown"
                            : "insert");
                }
                if (growth) {
                    return std::vector{counted};
                }
                auto applied = applyBound(
                    counted, false, false,
                    receiverParam &&
                        (method->name == "insert" ||
                         method->name == "replace"));
                if (!applied.has_value()) {
                    return std::nullopt;
                }
                return std::vector{*applied};
            }
        }
        // Forwarding through a proven helper, or
        // a plain-`fn` side call.
        const auto innerMethod =
            checker.resolveMethodSignature(
                call->callee.get());
        const FunctionSignature* innerSig =
            innerMethod.has_value()
                ? &innerMethod->function
                : checker.resolveCallSignature(
                      call->callee.get());
        if (innerSig && !innerSig->identity.empty() &&
            !(innerMethod.has_value() &&
              innerMethod->isBuiltin)) {
            const auto innerDeclIt =
                checker.fnDeclsByIdentity.find(
                    innerSig->identity);
            FnDecl* innerDecl =
                innerDeclIt == checker.fnDeclsByIdentity.end()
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
                if (ctx.extractionMode) {
                    if (auto inner = checker.proveHelperExtractionInner(
                                innerDecl, ctx.depth + 1,
                                *ctx.visitingExtraction);
                        inner.has_value() &&
                        inner->targetParam <
                            inputs.size()) {
                        if (!noteForwardedPreconditions(
                                *inner, inputs, state)) {
                            return std::nullopt;
                        }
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
                                {
                                    std::vector<
                                        std::string>
                                        key{place->first};
                                    key.insert(
                                        key.end(),
                                        path.begin(),
                                        path.end());
                                    applyCountEffect(
                                        *next, key,
                                        "shrink");
                                }
                                ctx.countUnproven =
                                    ctx.countUnproven ||
                                    inner->countUnproven;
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
                if (!ctx.extractionMode) {
                    for (size_t i = 0;
                         i < inputs.size(); ++i) {
                        if (!aggregateMovesValueOnce(
                                inputs[i], ctx.valueName)) {
                            continue;
                        }
                        auto inner = checker.proveHelperStoreInner(
                                innerDecl, i, ctx.depth + 1,
                                *ctx.visitingStore);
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
                        if (!noteForwardedPreconditions(
                                *inner, inputs, state)) {
                            continue;
                        }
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
                            // A plain place input
                            // discharging a nonempty
                            // precondition (`ref xs`
                            // forwarded, integrasi63
                            // residual) is part of
                            // the proven inner call,
                            // not a side borrow; a
                            // complex precondition
                            // argument keeps the side
                            // grammar.
                            bool preconditionPlace =
                                false;
                            for (const auto& pre :
                                 inner
                                     ->nonemptyPreconditions) {
                                if (pre.first == j &&
                                    placeRootAndPath(
                                        inputs[j])
                                        .has_value() &&
                                    !exprMayRunCode(
                                        inputs[j])) {
                                    preconditionPlace =
                                        true;
                                }
                            }
                            if (preconditionPlace) {
                                continue;
                            }
                            if (!checker.harmlessHelperSideExpr(
                                         inputs[j],
                                         ctx.valueName,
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
                        {
                            std::vector<std::string>
                                key{place->first};
                            key.insert(key.end(),
                                       path.begin(),
                                       path.end());
                            applyCountEffect(
                                *next, key,
                                inner
                                        ->handBackIncoming
                                    ? "unknown"
                                : inner->handBackOld ||
                                          inner
                                              ->paramPlaceParam
                                              .has_value()
                                    ? "insert"
                                    : "grow");
                        }
                        ctx.countUnproven =
                            ctx.countUnproven ||
                            inner->countUnproven;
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
                    auto inner = checker.proveHelperStoreInner(
                            innerDecl, i, ctx.depth + 1,
                            *ctx.visitingStore);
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
                                         ctx.valueName) ||
                        (!state.boundResult.empty() &&
                         exprMentionsName(
                             inputs[i],
                             state.boundResult)) ||
                        exprMentionsName(
                            inputs[inner->targetParam],
                            ctx.valueName)) {
                        continue;
                    }
                    if (!noteForwardedPreconditions(
                            *inner, inputs, state)) {
                        return std::nullopt;
                    }
                    for (size_t j = 0;
                         j < inputs.size(); ++j) {
                        if (j == i ||
                            j == inner->targetParam) {
                            continue;
                        }
                        bool preconditionPlace = false;
                        for (const auto& pre :
                             inner
                                 ->nonemptyPreconditions) {
                            if (pre.first == j &&
                                placeRootAndPath(
                                    inputs[j])
                                    .has_value() &&
                                !exprMayRunCode(
                                    inputs[j])) {
                                preconditionPlace = true;
                            }
                        }
                        if (preconditionPlace) {
                            continue;
                        }
                        if (!checker.harmlessHelperSideExpr(
                                     inputs[j],
                                     ctx.valueName,
                                     state
                                         .boundResult, &ctx.sideClosures)) {
                            return std::nullopt;
                        }
                        ctx.sideExprs.push_back(
                            inputs[j]);
                    }
                    ProofState counted = state;
                    if (const auto place =
                            placeRootAndPath(
                                inputs[inner
                                           ->targetParam])) {
                        std::vector<std::string>
                            key{place->first};
                        key.insert(
                            key.end(),
                            place->second.begin(),
                            place->second.end());
                        key.insert(
                            key.end(),
                            inner->path.begin(),
                            inner->path.end());
                        applyCountEffect(
                            counted, key,
                            inner->handBackIncoming
                                ? "unknown"
                            : inner->handBackOld ||
                                      inner
                                          ->paramPlaceParam
                                          .has_value()
                                ? "insert"
                                : "grow");
                    }
                    // The other element's store
                    // into a parameter place is an
                    // other store beside this
                    // proof's value store: same
                    // count and old-element
                    // summary as the direct form.
                    if (const auto innerPlace =
                            placeRootAndPath(
                                inputs[inner
                                           ->targetParam]);
                        innerPlace.has_value() &&
                        paramIndexOf(innerPlace->first)
                            .has_value()) {
                        ctx.countUnproven = true;
                    }
                    ctx.countUnproven =
                        ctx.countUnproven ||
                        inner->countUnproven;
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
                            return std::vector{counted};
                        }
                    } else if (!inner
                                    ->handBackIncoming &&
                               !inner->handBackOld) {
                        return std::vector{counted};
                    }
                    auto applied = applyBound(
                        counted,
                        inner->handBackIncoming,
                        false, inner->handBackOld);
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
        if (!checker.harmlessHelperSideExpr(
                ifExpr->condition.get(), ctx.valueName,
                state.boundResult,
                                 &ctx.sideClosures)) {
            return std::nullopt;
        }
        ctx.sideExprs.push_back(
            ifExpr->condition.get());
        ProofState conditioned = state;
        eraseSideEffects(ifExpr->condition.get(),
                         conditioned);
        const auto knownCondition =
            evalLiteralCondition(
                ifExpr->condition.get());
        auto thenStates =
            knownCondition.has_value() &&
                    !*knownCondition
                ? std::optional<
                      std::vector<ProofState>>(
                      std::vector<ProofState>{})
                : proveBlock(
                      ifExpr->thenBlock.get(),
                      std::vector{conditioned},
                      blockDepth + 1,
                      ExprContext::Tail, "");
        // No else block: the false path falls
        // through unchanged (a `skip`/`stop` in
        // the then block leaves through its
        // collector, integrasi62 residual).
        auto elseStates =
            knownCondition.has_value() &&
                    *knownCondition
                ? std::optional<
                      std::vector<ProofState>>(
                      std::vector<ProofState>{})
                : ifExpr->elseBlock
                      ? proveBlock(
                            ifExpr->elseBlock
                                .get(),
                            std::vector{
                                conditioned},
                            blockDepth + 1,
                            ExprContext::Tail,
                            "")
                      : std::optional<
                            std::vector<
                                ProofState>>(
                            std::vector{
                                conditioned});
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
            !checker.harmlessHelperSideExpr(
                pick->value.get(), ctx.valueName,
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
                    binding == ctx.valueName ||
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
    if (checker.harmlessHelperSideExpr(
            expr, ctx.valueName, state.boundResult,
                                 &ctx.sideClosures)) {
        ctx.sideExprs.push_back(expr);
        ProofState next = state;
        eraseSideEffects(expr, next);
        return std::vector{next};
    }
    return std::nullopt;
}

} // namespace claw::frontend
