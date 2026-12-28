#include "claw_semantic/type_checking/sema/sema_internal.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

bool SemanticAnalyzer::typeContainsFnNominal(
    const ResolvedType& type) const {
    std::unordered_map<std::string, int> visiting;
    const std::function<bool(const ResolvedType&, int)> contains =
        [&](const ResolvedType& candidate, int depth) -> bool {
        if (candidate.name == "Fn") {
            return true;
        }
        if (candidate.name == "Id") {
            return false;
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
        if (depth >= 128) {
            return false;
        }
        if (const ShapeInfo* shape =
                lookupShapeForType(candidate)) {
            const auto bindings = buildTypeBindings(
                shape->typeParams, candidate.params);
            for (const auto& [fieldName, fieldType] :
                 shape->fields) {
                (void)fieldName;
                if (contains(
                        substituteType(fieldType, bindings),
                        depth + 1)) {
                    return true;
                }
            }
        }
        if (const ChoiceInfo* choice =
                lookupChoiceForType(candidate)) {
            const auto bindings = buildTypeBindings(
                choice->typeParams, candidate.params);
            for (const auto& [tag, variant] : choice->variants) {
                (void)tag;
                for (const ResolvedType& payload :
                     variant.payloadTypes) {
                    if (contains(
                            substituteType(payload, bindings),
                            depth + 1)) {
                        return true;
                    }
                }
            }
        }
        return false;
    };
    return contains(type, 0);
}

bool SemanticAnalyzer::typeMayCarryFnProvenance(
    const ResolvedType& type) const {
    return typeMayCarryBorrow(type) || typeContainsFnNominal(type);
}

namespace {

// Root place of a store target: strip member/index/borrow
// projections to the ident that owns the place, if any.
const IdentExpr* storeTargetRoot(const Expr* target) {
    const Expr* root = target;
    while (root) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(root)) {
            root = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(root)) {
            root = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(root)) {
            root = borrow->target.get();
        } else {
            break;
        }
    }
    return dynamic_cast<const IdentExpr*>(root);
}

} // namespace

void SemanticAnalyzer::recordProvenanceStore(
    const Expr* target, const Expr* value,
    const AstNode* node,
    const std::vector<std::string>& slotSuffix) {
    if (!target || !value || !currentFunction) {
        return;
    }
    const ResolvedType* valueType = lookupExprType(value);
    if (!valueType || !typeMayCarryFnProvenance(*valueType)) {
        return;
    }
    // The slot written must itself be able to hold implicit
    // provenance: a plain copy out of a borrow into a plain
    // slot (`a = p` where `a: ref mut Point`, `p: ref
    // Point`) binds no owner, however fn-containing the
    // surrounding aggregate is.
    if (const ResolvedType* targetType =
            lookupExprType(target)) {
        ResolvedType slotType = *targetType;
        if (slotType.viewKind == "ref mut" ||
            slotType.viewKind == "ref") {
            if (const auto pointee =
                    refMutPointeeType(slotType)) {
                slotType = *pointee;
            } else {
                slotType.viewKind.clear();
                slotType.viewScope.clear();
            }
        }
        if (!typeMayCarryFnProvenance(slotType)) {
            return;
        }
    }
    // A borrow-capture closure stored anywhere is already
    // CAT0114 at the store site; its stack environment
    // cannot cross a frame however exact its provenance.
    if (valueType->name == "Fn" &&
        valueType->category == TypeCategory::View) {
        return;
    }
    const IdentExpr* root = storeTargetRoot(target);
    const auto symbol =
        root ? lookupSymbol(root->name) : nullptr;
    if (!symbol || symbol->kind != SymbolKind::Variable) {
        return;
    }
    auto sources = resolveViewSources(value);
    // The exact slot this store writes, relative to the
    // target root (`self.fs.push(f)` writes `fs[]`), when
    // the root is a parameter or an owned local and the
    // descent is member/index/borrow only. A local
    // alias/carrier root (`val r = ref mut h.fs; r.push(f)`)
    // names no ultimate slot here: unknown.
    std::optional<std::vector<std::string>> storePlacePath;
    {
        std::vector<std::string> path;
        const Expr* place = target;
        bool descentKnown = true;
        while (place &&
               !dynamic_cast<const IdentExpr*>(place)) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(place)) {
                path.insert(path.begin(), member->member);
                place = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(
                               place)) {
                path.insert(path.begin(), "[]");
                place = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(
                               place)) {
                place = borrow->target.get();
            } else {
                descentKnown = false;
                break;
            }
        }
        const bool carrierRoot =
            symbol->origin != BindingOrigin::Parameter &&
            (symbol->type.viewKind == "ref mut" ||
             symbol->type.viewKind == "ref" ||
             symbol->type.name == "Span");
        if (descentKnown && place && !carrierRoot) {
            path.insert(path.end(), slotSuffix.begin(),
                        slotSuffix.end());
            storePlacePath = std::move(path);
        }
    }
    const auto recordEquationPlace =
        [&](StoreEffectEquation& equation) {
            if (!storePlacePath.has_value()) {
                equation.placePaths = std::nullopt;
            } else if (equation.placePaths.has_value()) {
                equation.placePaths->insert(*storePlacePath);
            }
        };
    if (sources.has_value() && !sources->unknown) {
        // Self/local provenance of the stored value,
        // spelled relative to the target root: a closure
        // borrowing a place of the target local itself
        // (`h.fs.push(make(ref h.xs))`) becomes a
        // self-path of the target, and a value borrowing
        // inside itself (`g.fs.push(make_holder())`)
        // borrows that path under the store slot. A
        // borrow of any other local stays named as a
        // local path, so a later frame boundary (return,
        // parameter store) reports the escape instead of
        // treating it as proven-empty.
        std::vector<std::string> targetPath;
        const Expr* place = target;
        while (place) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(place)) {
                targetPath.insert(targetPath.begin(),
                                  member->member);
                place = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(
                               place)) {
                targetPath.insert(targetPath.begin(), "[]");
                place = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(
                               place)) {
                place = borrow->target.get();
            } else {
                break;
            }
        }
        std::set<std::vector<std::string>> selfPaths;
        for (const std::vector<std::string>& path :
             sources->selfPaths) {
            std::vector<std::string> prefixed = targetPath;
            prefixed.insert(prefixed.end(),
                            slotSuffix.begin(),
                            slotSuffix.end());
            prefixed.insert(prefixed.end(), path.begin(),
                            path.end());
            selfPaths.insert(std::move(prefixed));
        }
        if (!symbol->backendBindingKey.empty()) {
            const auto own = sources->localPaths.find(
                symbol->backendBindingKey);
            if (own != sources->localPaths.end()) {
                selfPaths.insert(own->second.begin(),
                                 own->second.end());
                sources->localPaths.erase(own);
            }
        }
        sources->selfPaths = std::move(selfPaths);
    }
    const bool unknown =
        !sources.has_value() || sources->unknown;
    if (symbol->isStatic) {
        reportError(
            node,
            "This closure cannot be stored in static `" +
                root->name +
                "`: it captures a borrowed value whose owner "
                "cannot be tracked for the whole program. "
                "Hint: capture the owning value with `move` "
                "instead of a view of it, or keep the closure "
                "in a local container.",
            "CAT0202");
        return;
    }
    // Write through a carrier binding (`cell = closure`
    // where `cell: ref mut fn` came from `pool.get_mut(id)`
    // or `table.get_mut(ref key)`): the place written is
    // the parameter storage the carrier borrows. A local
    // Span binding derived from a parameter container
    // (`var view = fs.span()` then `view[0] = f`, an alias
    // or branch-merged view included) is the same write
    // through a carrier: its element slot is the source
    // container's storage. (Integrasi41 audit: recording
    // only the local Span binding lost the caller's
    // provenance/claim guard, so mutating the captured
    // owner after the helper returned and calling through
    // the container read freed memory, and a stored
    // claimer panicked `already taken` beside a handle.)
    if (symbol->origin != BindingOrigin::Parameter &&
        (symbol->type.viewKind == "ref mut" ||
         symbol->type.name == "Span") &&
        symbol->viewSources.has_value() &&
        !symbol->viewSources->params.empty() &&
        !symbol->viewSources->unknown) {
        for (const size_t place : symbol->viewSources->params) {
            if (unknown) {
                reportError(
                    node,
                    "This closure cannot be stored through a "
                    "parameter: the compiler cannot prove "
                    "which parameter it borrows from, so its "
                    "owner could be gone when it is called. "
                    "Hint: capture the owning value with "
                    "`move` instead of a view of it, or "
                    "derive the closure from one of this "
                    "function's parameters.",
                    "CAT0202");
            }
            auto& equation = currentStoreEffectEquations[place];
            ViewSourceExpr joined =
                sources.value_or(ViewSourceExpr{});
            if (!sources.has_value()) {
                joined.unknown = true;
            }
            equation.sources = unionViewSources(
                std::move(equation.sources), joined);
            // The exact slot inside the parameter place
            // when the carrier's provenance names it:
            // a Span over `self.fs` written at `v[0]`
            // lands at `fs[]`, a `get_mut` payload
            // assigned through lands at the payload
            // place itself. Naming the slot lets the
            // caller's self-guard release after the
            // stored closure's last call (call-then-push
            // through Span/get_mut stores, integrasi44);
            // an unnamed carrier place stays unknown.
            {
                std::vector<std::string> descent;
                const Expr* placeExpr = target;
                bool descentKnown = true;
                while (placeExpr &&
                       !dynamic_cast<const IdentExpr*>(
                           placeExpr)) {
                    if (const auto* member =
                            dynamic_cast<
                                const MemberExpr*>(
                                placeExpr)) {
                        descent.insert(descent.begin(),
                                       member->member);
                        placeExpr = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       placeExpr)) {
                        descent.insert(descent.begin(),
                                       "[]");
                        placeExpr = index->object.get();
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       placeExpr)) {
                        placeExpr = borrow->target.get();
                    } else {
                        descentKnown = false;
                        break;
                    }
                }
                const auto pathsIt =
                    symbol->viewSources->paramPaths.find(
                        place);
                if (!descentKnown || !placeExpr ||
                    pathsIt ==
                        symbol->viewSources->paramPaths
                            .end() ||
                    pathsIt->second.empty()) {
                    equation.placePaths = std::nullopt;
                } else if (equation.placePaths.has_value()) {
                    for (const auto& base :
                         pathsIt->second) {
                        std::vector<std::string> full =
                            base;
                        full.insert(full.end(),
                                    descent.begin(),
                                    descent.end());
                        full.insert(full.end(),
                                    slotSuffix.begin(),
                                    slotSuffix.end());
                        equation.placePaths->insert(
                            std::move(full));
                    }
                }
            }
            if (const auto* valueIdent =
                    dynamic_cast<const IdentExpr*>(value)) {
                if (const auto valueSymbol =
                        lookupSymbol(valueIdent->name);
                    valueSymbol &&
                    !valueSymbol->backendBindingKey.empty()) {
                    equation.sourceLocalKeys.push_back(
                        valueSymbol->backendBindingKey);
                }
            }
            if (!equation.node) {
                equation.node = node;
            }
        }
        return;
    }
    // A carrier whose source is a call equation (a
    // contract dispatch returning `ref mut Span[fn]`
    // over a parameter container, a forwarding helper)
    // names no direct parameter place here: the store
    // may land in any `ref mut` fn-container input, so
    // record the effect conservatively on each such
    // input instead of dropping it into the local
    // binding. A purely local derivation (no params, no
    // calls, not unknown) stays a local place below.
    if (symbol->origin != BindingOrigin::Parameter &&
        (symbol->type.viewKind == "ref mut" ||
         symbol->type.name == "Span") &&
        symbol->viewSources.has_value() &&
        (symbol->viewSources->unknown ||
         !symbol->viewSources->calls.empty()) &&
        currentSignature) {
        std::vector<size_t> places;
        size_t index = 0;
        if (currentSignature->receiverType.has_value()) {
            if (currentSignature->receiverType->viewKind ==
                    "ref mut" &&
                typeMayCarryFnProvenance(
                    *currentSignature->receiverType)) {
                places.push_back(index);
            }
            ++index;
        }
        for (const ResolvedType& param :
             currentSignature->paramTypes) {
            if (param.viewKind == "ref mut" &&
                typeMayCarryFnProvenance(param)) {
                places.push_back(index);
            }
            ++index;
        }
        if (!places.empty()) {
            if (unknown) {
                reportError(
                    node,
                    "This closure cannot be stored through a "
                    "parameter: the compiler cannot prove "
                    "which parameter it borrows from, so its "
                    "owner could be gone when it is called. "
                    "Hint: capture the owning value with "
                    "`move` instead of a view of it, or "
                    "derive the closure from one of this "
                    "function's parameters.",
                    "CAT0202");
            }
            for (const size_t place : places) {
                auto& equation =
                    currentStoreEffectEquations[place];
                ViewSourceExpr joined =
                    sources.value_or(ViewSourceExpr{});
                if (!sources.has_value()) {
                    joined.unknown = true;
                }
                equation.sources = unionViewSources(
                    std::move(equation.sources), joined);
                equation.placePaths = std::nullopt;
                if (const auto* valueIdent =
                        dynamic_cast<const IdentExpr*>(value)) {
                    if (const auto valueSymbol =
                            lookupSymbol(valueIdent->name);
                        valueSymbol &&
                        !valueSymbol->backendBindingKey
                             .empty()) {
                        equation.sourceLocalKeys.push_back(
                            valueSymbol->backendBindingKey);
                    }
                }
                if (!equation.node) {
                    equation.node = node;
                }
            }
            return;
        }
    }
    if (symbol->origin == BindingOrigin::Parameter) {
        // Which parameter place is this? The symbol's own
        // provenance names itself when it may carry one; a
        // plain container parameter (`fs: ref mut Vec[fn]`)
        // is seeded the same way, so read the index back.
        std::optional<size_t> targetParam;
        if (symbol->viewSources.has_value() &&
            symbol->viewSources->params.size() == 1) {
            targetParam = *symbol->viewSources->params.begin();
        }
        if (!targetParam.has_value()) {
            return;
        }
        if (unknown) {
            reportError(
                node,
                "This closure cannot be stored through a "
                "parameter: the compiler cannot prove which "
                "parameter it borrows from, so its owner "
                "could be gone when it is called. Hint: "
                "capture the owning value with `move` "
                "instead of a view of it, or derive the "
                "closure from one of this function's "
                "parameters.",
                "CAT0202");
            ViewSourceExpr poison;
            poison.unknown = true;
            auto& equation =
                currentStoreEffectEquations[*targetParam];
            equation.sources = unionViewSources(
                std::move(equation.sources), poison);
            equation.placePaths = std::nullopt;
            equation.node = node;
            return;
        }
        auto& equation =
            currentStoreEffectEquations[*targetParam];
        equation.sources = unionViewSources(
            std::move(equation.sources), *sources);
        recordEquationPlace(equation);
        if (const auto* valueIdent =
                dynamic_cast<const IdentExpr*>(value)) {
            if (const auto valueSymbol =
                    lookupSymbol(valueIdent->name);
                valueSymbol &&
                !valueSymbol->backendBindingKey.empty()) {
                equation.sourceLocalKeys.push_back(
                    valueSymbol->backendBindingKey);
            }
        }
        if (!equation.node) {
            equation.node = node;
        }
        return;
    }
    // Local place: union into the binding so a later
    // return or parameter store of the local carries the
    // stored value's sources. An unknown source poisons
    // the local exactly like an unknown carrier binding.
    if (!symbol->backendBindingKey.empty()) {
        ViewSourceExpr joined = sources.value_or(ViewSourceExpr{});
        if (!sources.has_value()) {
            joined.unknown = true;
        }
        auto& local =
            currentLocalStoreSources[symbol->backendBindingKey];
        local = unionViewSources(std::move(local), joined);
        auto& localPlaces = currentLocalStorePlacePaths
            .try_emplace(symbol->backendBindingKey,
                         std::set<std::vector<std::string>>{})
            .first->second;
        if (!storePlacePath.has_value()) {
            localPlaces = std::nullopt;
        } else if (localPlaces.has_value()) {
            localPlaces->insert(*storePlacePath);
        }
        if (const auto* valueIdent =
                dynamic_cast<const IdentExpr*>(value)) {
            if (const auto valueSymbol =
                    lookupSymbol(valueIdent->name);
                valueSymbol &&
                !valueSymbol->backendBindingKey.empty() &&
                valueSymbol->backendBindingKey !=
                    symbol->backendBindingKey) {
                currentLocalStoreSourceKeys
                    [symbol->backendBindingKey]
                        .push_back(
                            valueSymbol->backendBindingKey);
            }
        }
    }
    if (symbol->viewSources.has_value() || unknown) {
        ViewSourceExpr joined = sources.value_or(ViewSourceExpr{});
        if (!sources.has_value()) {
            joined.unknown = true;
        }
        if (symbol->viewSources.has_value()) {
            symbol->viewSources = unionViewSources(
                std::move(*symbol->viewSources), joined);
        } else {
            symbol->viewSources = std::move(joined);
        }
    }
}

void SemanticAnalyzer::recordCallStoreEffects(
    const CallExpr* call) {
    if (!call || !currentFunction) {
        return;
    }
    if (analysisResult.choiceConstructors.contains(call)) {
        return;
    }
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    std::optional<MethodSignature> methodSignature;
    const FunctionSignature* signature = nullptr;
    const Expr* receiverExpr = nullptr;
    if (member) {
        methodSignature = lookupMethodSignature(call->callee.get());
        if (methodSignature.has_value()) {
            signature = &methodSignature->function;
            receiverExpr = member->object.get();
        } else if (const FunctionSignature* associated =
                       lookupCallableSignature(call->callee.get());
                   associated &&
                   !associated->receiverType.has_value()) {
            signature = associated;
        } else {
            // Qualified module fn (`api.store(...)`).
            signature = lookupCallableSignature(call->callee.get());
        }
    } else if (const auto* calleeIdent =
                   dynamic_cast<const IdentExpr*>(
                       call->callee.get())) {
        const auto calleeSymbol = lookupSymbol(calleeIdent->name);
        if (!calleeSymbol ||
            calleeSymbol->kind == SymbolKind::Function) {
            signature = lookupFunctionSignature(calleeIdent->name);
        }
    }
    // Builtin storing methods keep the argument in the
    // receiver place.
    if (methodSignature.has_value() &&
        methodSignature->isBuiltin) {
        const std::string& name = methodSignature->name;
        const auto storeArg = [&](size_t index) {
            if (receiverExpr && index < call->args.size()) {
                recordProvenanceStore(
                    receiverExpr, call->args[index].get(), call,
                    {"[]"});
            }
        };
        if (name == "push" || name == "try_push" ||
            name == "alloc" || name == "try_alloc") {
            storeArg(0);
        } else if (name == "insert") {
            storeArg(0);
            storeArg(1);
        } else if (name == "replace") {
            storeArg(1);
        }
        return;
    }
    const bool isMethod = methodSignature.has_value();
    const auto inputExpr = [&](size_t paramIndex) -> const Expr* {
        if (isMethod && paramIndex == 0) {
            return receiverExpr;
        }
        const size_t argIndex =
            isMethod ? paramIndex - 1 : paramIndex;
        return argIndex < call->args.size()
            ? call->args[argIndex].get()
            : nullptr;
    };
    const bool isBoundDispatch =
        methodSignature.has_value() &&
        !methodSignature->contractName.empty();
    if (signature && !signature->externalInfo.has_value() &&
        signature->storeEffectsProven && !isBoundDispatch) {
        // Compose the callee's proven store effects onto
        // the argument places: the stored value's sources
        // are this body's provenance of the callee's source
        // inputs. An unproven source input poisons the
        // effect exactly like an unproven return input.
        for (const auto& [targetParam, effect] :
             signature->storeEffects) {
            const Expr* target = inputExpr(targetParam);
            if (!target) {
                continue;
            }
            ViewSourceExpr joined;
            joined.staticClaims = effect.staticClaims;
            bool unknown = false;
            // Paths inside the target place, for spelling
            // self-referential effects relative to the
            // target root (`h.inner.arm()` borrows
            // `inner.xs` of `h`).
            std::vector<std::string> targetPath;
            for (const Expr* place = target; place;) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(place)) {
                    targetPath.insert(targetPath.begin(),
                                      member->member);
                    place = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(
                                   place)) {
                    targetPath.insert(targetPath.begin(),
                                      "[]");
                    place = index->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<const BorrowExpr*>(
                                   place)) {
                    place = borrow->target.get();
                } else {
                    break;
                }
            }
            const auto prefixTarget =
                [&](const std::set<std::vector<std::string>>&
                        paths) {
                    for (const auto& path : paths) {
                        std::vector<std::string> prefixed =
                            targetPath;
                        prefixed.insert(prefixed.end(),
                                        path.begin(),
                                        path.end());
                        joined.selfPaths.insert(
                            std::move(prefixed));
                    }
                };
            prefixTarget(effect.selfPaths);
            for (const size_t sourceParam : effect.sources) {
                const auto effectPaths =
                    effect.sourcePaths.find(sourceParam);
                const std::set<std::vector<std::string>>
                    suffixes =
                        effectPaths == effect.sourcePaths.end()
                            ? std::set<std::vector<std::string>>{
                                  {}}
                            : effectPaths->second;
                if (sourceParam == targetParam) {
                    prefixTarget(suffixes);
                    continue;
                }
                const Expr* input = inputExpr(sourceParam);
                auto inputSources =
                    input ? resolveViewSources(input)
                          : std::nullopt;
                if (!inputSources.has_value() ||
                    inputSources->unknown) {
                    unknown = true;
                    continue;
                }
                // Compose the callee's path inside this
                // input over the input's own provenance.
                for (auto& [param, paths] :
                     inputSources->paramPaths) {
                    std::set<std::vector<std::string>>
                        composed;
                    for (const auto& prefix : paths) {
                        for (const auto& suffix : suffixes) {
                            std::vector<std::string> path =
                                prefix;
                            path.insert(path.end(),
                                        suffix.begin(),
                                        suffix.end());
                            composed.insert(std::move(path));
                        }
                    }
                    paths = std::move(composed);
                }
                for (auto& [key, paths] :
                     inputSources->localPaths) {
                    std::set<std::vector<std::string>>
                        composed;
                    for (const auto& prefix : paths) {
                        for (const auto& suffix : suffixes) {
                            std::vector<std::string> path =
                                prefix;
                            path.insert(path.end(),
                                        suffix.begin(),
                                        suffix.end());
                            composed.insert(std::move(path));
                        }
                    }
                    paths = std::move(composed);
                }
                if (!inputSources->selfPaths.empty()) {
                    const IdentExpr* inputRoot =
                        input ? storeTargetRoot(input)
                              : nullptr;
                    const auto inputSymbol =
                        inputRoot
                            ? lookupSymbol(inputRoot->name)
                            : nullptr;
                    if (inputSymbol &&
                        inputSymbol->origin !=
                            BindingOrigin::Parameter &&
                        !inputSymbol->backendBindingKey
                             .empty()) {
                        inputSources->localPaths
                            [inputSymbol->backendBindingKey]
                            .insert(
                                inputSources->selfPaths
                                    .begin(),
                                inputSources->selfPaths.end());
                    }
                    inputSources->selfPaths.clear();
                }
                joined = unionViewSources(
                    std::move(joined), *inputSources);
            }
            if (unknown) {
                joined.unknown = true;
            }
            // Route through the place recorder by storing a
            // synthetic equation: reuse its target handling
            // with the composed sources already resolved.
            const IdentExpr* root = storeTargetRoot(target);
            const auto symbol =
                root ? lookupSymbol(root->name) : nullptr;
            if (!symbol ||
                symbol->kind != SymbolKind::Variable) {
                continue;
            }
            if (symbol->isStatic) {
                reportError(
                    call,
                    "This closure cannot be stored in static `" +
                        root->name +
                        "` through a call: it captures a "
                        "borrowed value whose owner cannot be "
                        "tracked for the whole program. Hint: "
                        "capture the owning value with `move` "
                        "instead of a view of it, or keep the "
                        "closure in a local container.",
                    "CAT0202");
                continue;
            }
            if (symbol->origin == BindingOrigin::Parameter) {
                std::optional<size_t> place;
                if (symbol->viewSources.has_value() &&
                    symbol->viewSources->params.size() == 1) {
                    place =
                        *symbol->viewSources->params.begin();
                }
                if (!place.has_value()) {
                    continue;
                }
                if (joined.unknown) {
                    reportError(
                        call,
                        "This closure cannot be stored through "
                        "a parameter: the compiler cannot prove "
                        "which parameter it borrows from, so "
                        "its owner could be gone when it is "
                        "called. Hint: capture the owning "
                        "value with `move` instead of a view "
                        "of it, or derive the closure from one "
                        "of this function's parameters.",
                        "CAT0202");
                }
                auto& equation =
                    currentStoreEffectEquations[*place];
                equation.sources = unionViewSources(
                    std::move(equation.sources), joined);
                if (!equation.node) {
                    equation.node = call;
                }
            } else if (!symbol->backendBindingKey.empty()) {
                auto& local = currentLocalStoreSources
                    [symbol->backendBindingKey];
                local = unionViewSources(
                    std::move(local), joined);
                if (symbol->viewSources.has_value() ||
                    joined.unknown) {
                    if (symbol->viewSources.has_value()) {
                        symbol->viewSources = unionViewSources(
                            std::move(*symbol->viewSources),
                            joined);
                    } else {
                        symbol->viewSources = joined;
                    }
                }
            }
        }
        return;
    }
    if (signature && !signature->externalInfo.has_value() &&
        (!signature->identity.empty() || isBoundDispatch)) {
        // A named callee whose body summary is not proven
        // yet (declared later, recursive, or an import the
        // export walk has not summarized): record the
        // forwarding symbolically and let the fixpoint
        // compose the callee's exact store effects, so a
        // call-only helper does not over-guard its caller.
        std::vector<ViewSourceExpr> inputs;
        std::vector<std::string> inputLocalKeys;
        const size_t inputCount =
            (isMethod ? 1 : 0) + call->args.size();
        for (size_t i = 0; i < inputCount; ++i) {
            const Expr* input = inputExpr(i);
            const auto resolved =
                input ? resolveViewSources(input) : std::nullopt;
            ViewSourceExpr expr =
                resolved.value_or(ViewSourceExpr{});
            if (!resolved.has_value()) {
                expr.unknown = true;
            }
            inputs.push_back(std::move(expr));
            std::string key;
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(input)) {
                if (const auto inputSymbol =
                        lookupSymbol(ident->name)) {
                    key = inputSymbol->backendBindingKey;
                }
            }
            inputLocalKeys.push_back(std::move(key));
        }
        for (size_t i = 0; i < inputCount; ++i) {
            const Expr* target = inputExpr(i);
            const ResolvedType* targetType =
                target ? lookupExprType(target) : nullptr;
            // A method receiver is an implicit `ref mut`
            // input (parameter 0): the receiver expression
            // itself spells the owned place (`h.arm()`),
            // so its type carries no view kind even
            // though the callee may store into it exactly
            // as through an explicit `ref mut` argument.
            // Skipping it lost the forwarding for a
            // self-storing method, so a builder returning
            // the armed local carried no self-guard to
            // its caller (integrasi47 audit).
            const bool implicitReceiver =
                isMethod && i == 0 &&
                methodSignature.has_value() &&
                methodSignature->receiverType.viewKind ==
                    "ref mut";
            if (!targetType ||
                (targetType->viewKind != "ref mut" &&
                 !implicitReceiver) ||
                (!typeContainsFnNominal(*targetType) &&
                 !targetType->isGeneric)) {
                // A generic `ref mut T` receiver may be a
                // shape holding closures at instantiation:
                // bound dispatch `t.put(f)` stores into
                // it for the admitted implementation, so
                // the forwarding must be recorded or the
                // stored closure's provenance guard is
                // lost (integrasi42 audit).
                continue;
            }
            StoreForward forward;
            forward.calleeIdentity = signature->identity;
            if (const auto instantiation =
                    analysisResult.callInstantiations.find(
                        call);
                instantiation !=
                analysisResult.callInstantiations.end()) {
                forward.calleeTypeArgs =
                    instantiation->second.typeArgs;
            }
            if (isBoundDispatch) {
                forward.contractName =
                    methodSignature->contractName;
                forward.contractIdentity =
                    methodSignature->contractIdentity;
                forward.methodName =
                    methodSignature->name;
                forward.receiverType =
                    methodSignature->receiverType;
            }
            forward.targetParam = i;
            forward.inputs = inputs;
            forward.inputLocalKeys = inputLocalKeys;
            forward.node = call;
            {
                std::vector<std::string> path;
                const Expr* place = target;
                bool descentKnown = true;
                while (place &&
                       !dynamic_cast<const IdentExpr*>(
                           place)) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                place)) {
                        path.insert(path.begin(),
                                    member->member);
                        place = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       place)) {
                        path.insert(path.begin(), "[]");
                        place = index->object.get();
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       place)) {
                        place = borrow->target.get();
                    } else {
                        descentKnown = false;
                        break;
                    }
                }
                const IdentExpr* placeRoot =
                    storeTargetRoot(target);
                const auto placeSymbol =
                    placeRoot
                        ? lookupSymbol(placeRoot->name)
                        : nullptr;
                const bool carrierRoot =
                    placeSymbol &&
                    placeSymbol->origin !=
                        BindingOrigin::Parameter &&
                    (placeSymbol->type.viewKind ==
                         "ref mut" ||
                     placeSymbol->type.viewKind == "ref" ||
                     placeSymbol->type.name == "Span");
                if (descentKnown && place && placeSymbol &&
                    !carrierRoot) {
                    forward.targetPlacePath =
                        std::move(path);
                }
            }
            const IdentExpr* root = storeTargetRoot(target);
            const auto symbol =
                root ? lookupSymbol(root->name) : nullptr;
            if (!symbol ||
                symbol->kind != SymbolKind::Variable) {
                continue;
            }
            if (symbol->isStatic) {
                reportError(
                    call,
                    "This closure cannot be stored in static `" +
                        root->name +
                        "` through a call: it captures a "
                        "borrowed value whose owner cannot be "
                        "tracked for the whole program. Hint: "
                        "capture the owning value with `move` "
                        "instead of a view of it, or keep the "
                        "closure in a local container.",
                    "CAT0202");
                continue;
            }
            if (symbol->origin == BindingOrigin::Parameter) {
                if (symbol->viewSources.has_value() &&
                    symbol->viewSources->params.size() == 1) {
                    auto& equation = currentStoreEffectEquations
                        [*symbol->viewSources->params.begin()];
                    equation.forwards.push_back(std::move(forward));
                    if (!equation.node) {
                        equation.node = call;
                    }
                }
            } else if (!symbol->backendBindingKey.empty()) {
                currentLocalStoreForwards
                    [symbol->backendBindingKey]
                        .push_back(std::move(forward));
            }
        }
        return;
    }
    // Unknown callee (closure call, contract dispatch, an
    // unproven import, foreign): it may store any
    // fn/carrier argument into any `ref mut` container
    // argument, and may store its own captures there too.
    // Record that conservatively; a proven callee above
    // already returned with its exact effects.
    std::vector<const Expr*> targets;
    std::vector<const Expr*> values;
    const auto classify = [&](const Expr* expr) {
        const ResolvedType* type = lookupExprType(expr);
        if (!type) {
            return;
        }
        if (type->viewKind == "ref mut" &&
            (typeContainsFnNominal(*type) ||
             type->isGeneric)) {
            targets.push_back(expr);
        }
        if (typeMayCarryFnProvenance(*type)) {
            values.push_back(expr);
        }
    };
    if (receiverExpr) {
        classify(receiverExpr);
    }
    for (const auto& arg : call->args) {
        classify(arg.get());
    }
    if (const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(call->callee.get())) {
        const auto calleeSymbol = lookupSymbol(calleeIdent->name);
        if (calleeSymbol &&
            calleeSymbol->kind == SymbolKind::Variable &&
            typeContainsFnNominal(calleeSymbol->type)) {
            values.push_back(call->callee.get());
        }
    }
    for (const Expr* target : targets) {
        for (const Expr* value : values) {
            if (value != target) {
                recordProvenanceStore(target, value, call);
            }
        }
    }
}

void SemanticAnalyzer::recordViewReturnSources(const Expr* value,
                                               const AstNode* node) {
    if (!currentViewReturnNode) {
        currentViewReturnNode = node;
    }
    const auto sources = value ? resolveViewSources(value) : std::nullopt;
    if (!sources.has_value() && value &&
        lookupExprType(value) && lookupExprType(value)->isUnknown()) {
        // The value already carries its root diagnostic (for
        // example `return a + b` on `Str` operands, rejected
        // at the operator with the owned-`String` tutor); a
        // second generic provenance error would only bury it.
        // The equation stays unknown, so callers keep the
        // conservative summary for this already-rejected body.
        currentViewReturnSources.unknown = true;
        currentViewReturnSeen = true;
        return;
    }
    if (!sources.has_value()) {
        // A return type that only may carry a borrow (a
        // generic `T`) is not an escape in the definition:
        // `T` may be owned, and an unproven equation simply
        // keeps the conservative caller summary. Only a
        // definite carrier return owes CAT0114 here, and a
        // definite fn-containing return owes CAT0202: its
        // implicit provenance cannot be proven from a
        // parameter source.
        if (currentSignature &&
            typeContainsFnNominal(currentSignature->returnType)) {
            reportError(
                node,
                "This closure escapes its owner: it holds a view of a source the compiler cannot prove which parameter it borrows from, so its owner could be gone when it is called. Hint: capture the owning value itself with `move`, or derive the closure from one of this function's parameters.",
                "CAT0202");
        } else if (!currentSignature ||
                   typeCarriesBorrow(
                       currentSignature->returnType)) {
            reportError(
                node,
                "Returned ref value must come from one of the function's ref parameters. Hint: return a view derived from a ref parameter, or return an owned `String` copy (`view.to_string()`) instead.",
                "CAT0114");
        }
        currentViewReturnSources.unknown = true;
        currentViewReturnSeen = true;
        return;
    }
    currentViewReturnSources =
        unionViewSources(std::move(currentViewReturnSources), *sources);
    currentViewReturnSeen = true;
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(value)) {
        if (const auto symbol = lookupSymbol(ident->name);
            symbol && !symbol->backendBindingKey.empty()) {
            currentReturnedLocalKeys.push_back(
                symbol->backendBindingKey);
        }
    }
}

} // namespace claw::frontend
