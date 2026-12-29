#include "claw_semantic/type_checking/sema/sema_internal.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

std::shared_ptr<Symbol> SemanticAnalyzer::lookupSymbol(const std::string& name) const {
    return const_cast<ScopeTree&>(scopes).lookup(name);
}

const FunctionSignature* SemanticAnalyzer::findSignatureByIdentity(
    const std::string& identity) const {
    if (identity.empty()) {
        return nullptr;
    }
    for (const auto& [name, signature] :
         analysisResult.functionsByName) {
        (void)name;
        if (signature.identity == identity) {
            return &signature;
        }
    }
    for (const auto& [fn, signature] :
         analysisResult.functionSignatures) {
        (void)fn;
        if (signature.identity == identity) {
            return &signature;
        }
    }
    // Imported declarations that never registered under a
    // local name (a qualified module call's callee, an
    // implementation reachable only through its contract):
    // search the imported bindings recursively.
    const std::function<const FunctionSignature*(
        const ImportedBinding&, int)>
        searchBinding = [&](const ImportedBinding& binding,
                            int depth) -> const FunctionSignature* {
        if (depth > 8) {
            return nullptr;
        }
        if (binding.functionSignature.has_value() &&
            binding.functionSignature->identity == identity) {
            return &*binding.functionSignature;
        }
        for (const auto& [methodName, signature] :
             binding.exportedMethods) {
            (void)methodName;
            if (signature.identity == identity) {
                return &signature;
            }
        }
        for (const auto& exported : binding.exportedContractImpls) {
            for (const auto& [methodName, signature] :
                 exported.methods) {
                (void)methodName;
                if (signature.identity == identity) {
                    return &signature;
                }
            }
        }
        if (binding.moduleInfo) {
            for (const auto& [itemName, item] :
                 binding.moduleInfo->exportedItems) {
                (void)itemName;
                if (const auto* found =
                        searchBinding(item, depth + 1)) {
                    return found;
                }
            }
        }
        return nullptr;
    };
    for (const auto& binding : importedBindings) {
        if (const auto* found = searchBinding(binding, 0)) {
            return found;
        }
    }
    return nullptr;
}

std::optional<ViewSourceEvaluation>
SemanticAnalyzer::evaluateViewSourceEquation(
    const ViewSourceExpr& expr,
    const std::unordered_map<std::string, ResolvedType>& bindings,
    const std::vector<BoundInfo>& assumedBounds,
    const std::unordered_map<std::string, ViewReturnEquationInfo>&
        registry,
    bool* stable) const {
    // Least-fixpoint evaluation over instantiation states
    // (callee identity + type arguments + assumed bounds +
    // sibling registry). A recursive term contributes the
    // state's current value, starting empty, so only
    // parameters some base return reaches enter the set --
    // the same least fixpoint the collapsed summaries use,
    // now per instantiation. Sets only grow (poison, an
    // unproven selected input, is the top element), each
    // bounded by the callee's parameter count, so iteration
    // terminates; the caps are backstops that fall back to
    // the complete conservative set, never to a guess.
    struct EvalState {
        ViewSourceExpr expr;
        std::unordered_map<std::string, ResolvedType> bindings;
        std::vector<BoundInfo> bounds;
        std::unordered_map<std::string, ViewReturnEquationInfo>
            registry;
        std::optional<ViewSourceEvaluation> value =
            ViewSourceEvaluation{};
    };
    std::unordered_map<std::string, EvalState> states;
    std::unordered_set<std::string> visiting;
    bool dirty = false;

    const auto stripView = [](ResolvedType type) {
        type.viewKind.clear();
        type.viewScope.clear();
        if (type.category == TypeCategory::View) {
            type.category = TypeCategory::Owned;
        }
        return type;
    };
    const std::function<bool(
        const ResolvedType&, const ResolvedType&,
        std::unordered_map<std::string, ResolvedType>&)>
        matchPattern = [&](const ResolvedType& pattern,
                           const ResolvedType& actual,
                           std::unordered_map<std::string,
                                              ResolvedType>& bound)
        -> bool {
        if (pattern.isGeneric) {
            const auto it = bound.find(pattern.name);
            if (it == bound.end()) {
                bound[pattern.name] = stripView(actual);
                return true;
            }
            return sameType(it->second, stripView(actual));
        }
        const ResolvedType patternBase = stripView(pattern);
        const ResolvedType actualBase = stripView(actual);
        if (!patternBase.nominalIdentity.empty() &&
            !actualBase.nominalIdentity.empty()) {
            if (patternBase.nominalIdentity !=
                actualBase.nominalIdentity) {
                return false;
            }
        } else if (canonicalTypeName(patternBase.name) !=
                   canonicalTypeName(actualBase.name)) {
            return false;
        }
        if (patternBase.params.size() !=
            actualBase.params.size()) {
            return false;
        }
        for (size_t i = 0; i < patternBase.params.size(); ++i) {
            if (!matchPattern(patternBase.params[i],
                              actualBase.params[i], bound)) {
                return false;
            }
        }
        return true;
    };
    const auto sameContract = [](const std::string& leftName,
                                 const std::string& leftIdentity,
                                 const std::string& rightName,
                                 const std::string& rightIdentity) {
        if (!leftIdentity.empty() && !rightIdentity.empty()) {
            return leftIdentity == rightIdentity;
        }
        return leftName == rightName;
    };
    const std::function<std::string(const ResolvedType&)> typeKey =
        [&](const ResolvedType& type) {
            std::string key = type.describeQualified();
            key += type.isGeneric ? "<generic>" : "<concrete>";
            key += "|" + type.nominalIdentity + "|" +
                   type.viewKind + "|" + type.scopeName + "|" +
                   type.viewScope + "[";
            for (const auto& param : type.params) {
                key += typeKey(param) + ",";
            }
            key += "]";
            return key;
        };
    const auto boundsKey =
        [&](const std::vector<BoundInfo>& bounds) {
            std::vector<std::string> parts;
            for (const auto& bound : bounds) {
                std::string part = bound.param + ":" +
                    (bound.contractIdentity.empty()
                         ? bound.contract
                         : bound.contractIdentity) +
                    "[";
                for (const auto& arg : bound.contractArgs) {
                    part += typeKey(arg) + ",";
                }
                part += "]";
                parts.push_back(std::move(part));
            }
            std::sort(parts.begin(), parts.end());
            std::string key;
            for (const auto& part : parts) {
                key += part + ";";
            }
            return key;
        };
    const auto mergeBounds =
        [&](std::vector<BoundInfo> left,
            const std::vector<BoundInfo>& right) {
            for (const auto& bound : right) {
                const bool present = std::any_of(
                    left.begin(), left.end(),
                    [&](const BoundInfo& existing) {
                        return existing.param == bound.param &&
                            sameContract(existing.contract,
                                         existing.contractIdentity,
                                         bound.contract,
                                         bound.contractIdentity) &&
                            existing.contractArgs.size() ==
                                bound.contractArgs.size() &&
                            std::equal(
                                existing.contractArgs.begin(),
                                existing.contractArgs.end(),
                                bound.contractArgs.begin(),
                                [](const ResolvedType& a,
                                   const ResolvedType& b) {
                                    return sameType(a, b);
                                });
                    });
                if (!present) {
                    left.push_back(bound);
                }
            }
            return left;
        };
    const auto substituteBounds =
        [&](const std::vector<BoundInfo>& bounds,
            const std::unordered_map<std::string, ResolvedType>&
                bound) {
            std::vector<BoundInfo> substituted;
            for (BoundInfo info : bounds) {
                // A bound on a callee parameter becomes a
                // fact about the type it was instantiated
                // with: rename it when that type is itself a
                // generic parameter, drop it when concrete
                // (the implementation registry proves it).
                // Keeping the callee's parameter name would
                // let it masquerade as a bound on a
                // same-spelled parameter of the caller.
                const auto actual = bound.find(info.param);
                if (actual != bound.end()) {
                    if (!actual->second.isGeneric) {
                        continue;
                    }
                    info.param = actual->second.name;
                }
                for (auto& arg : info.contractArgs) {
                    arg = substituteType(arg, bound);
                }
                substituted.push_back(std::move(info));
            }
            return substituted;
        };

    using Registry =
        std::unordered_map<std::string, ViewReturnEquationInfo>;
    using Bindings =
        std::unordered_map<std::string, ResolvedType>;

    const std::function<std::optional<ViewSourceEvaluation>(
        const ViewSourceExpr&, const Bindings&,
        const std::vector<BoundInfo>&, const Registry&)>
        evaluateExpr =
            [&](const ViewSourceExpr& current,
                const Bindings& bound,
                const std::vector<BoundInfo>& bounds,
                const Registry& reg)
        -> std::optional<ViewSourceEvaluation> {
        if (current.unknown) {
            return std::nullopt;
        }
        ViewSourceEvaluation evaluation;
        evaluation.sources = current.params;
        evaluation.paramPaths = current.paramPaths;
        evaluation.selfPaths = current.selfPaths;
        evaluation.localPaths = current.localPaths;
        evaluation.staticClaims = current.staticClaims;
        for (const auto& term : current.calls) {
            // Selected callee parameter indices, resolved
            // below; the term's conservative set is the
            // fallback whenever resolution cannot prove a
            // narrower subset.
            std::optional<std::set<size_t>> selected;
            // Path confinement per selected callee parameter,
            // from the resolved callee's own evaluation; a
            // fallback/summary selection leaves it empty
            // (whole root).
            ViewSourcePaths selectedPaths;
            // Static Pool claims the resolved callee's own
            // return carries: they travel with the result
            // whether or not any parameter is selected.
            std::set<std::string> termClaims;
            // Self-referential paths of the callee's own
            // return value: they are paths inside this
            // call's result, whatever inputs are selected.
            std::set<std::vector<std::string>> termSelfPaths;
            bool poison = false;
            const auto fallback = [&]() {
                if (term.hasFixedSources) {
                    selected = std::set<size_t>(
                        term.fixedSources.begin(),
                        term.fixedSources.end());
                }
            };

            // Evaluate one resolved callee (declaration
            // signature and/or registry equation) at the
            // given type arguments as a fixpoint state.
            const auto evaluateCallee =
                [&](const std::string& identity,
                    const FunctionSignature* signature,
                    const ViewReturnEquationInfo* info,
                    std::vector<ResolvedType> typeArgs) {
                    const std::optional<ViewSourceExpr> equation =
                        signature && signature->viewReturnSourceExpr
                            ? signature->viewReturnSourceExpr
                            : info
                                ? std::optional<ViewSourceExpr>(
                                      info->sources)
                                : std::nullopt;
                    if (!equation.has_value()) {
                        if (signature) {
                            termClaims =
                                signature->viewReturnStaticClaims;
                            termSelfPaths =
                                signature->viewReturnSelfPaths;
                        }
                        if (signature &&
                            (signature->viewReturnSourceProven ||
                             signature
                                 ->hasViewReturnSourceSummary())) {
                            selected =
                                signature->viewReturnSources();
                        } else if (info) {
                            selected = std::set<size_t>(
                                info->fallbackSources.begin(),
                                info->fallbackSources.end());
                        } else {
                            fallback();
                        }
                        return;
                    }
                    const std::vector<std::string> typeParams =
                        signature ? signature->typeParams
                                  : info->typeParams;
                    while (typeArgs.size() < typeParams.size()) {
                        ResolvedType placeholder;
                        placeholder.name =
                            typeParams[typeArgs.size()];
                        placeholder.category =
                            TypeCategory::Owned;
                        placeholder.isGeneric = true;
                        typeArgs.push_back(placeholder);
                    }
                    Bindings calleeBindings = buildTypeBindings(
                        typeParams, typeArgs);
                    std::vector<BoundInfo> calleeBounds = bounds;
                    calleeBounds = mergeBounds(
                        std::move(calleeBounds),
                        substituteBounds(
                            signature ? signature->bounds
                                      : info->bounds,
                            calleeBindings));
                    Registry calleeRegistry = reg;
                    if (signature) {
                        for (const auto& [key, entry] :
                             signature
                                 ->viewReturnCalleeEquations) {
                            calleeRegistry.emplace(key, entry);
                        }
                    }
                    std::string key = identity + "<";
                    for (const auto& arg : typeArgs) {
                        key += typeKey(arg) + ",";
                    }
                    key += ">|" + boundsKey(calleeBounds) + "|";
                    std::vector<std::string> registryKeys;
                    for (const auto& [regKey, entry] :
                         calleeRegistry) {
                        (void)entry;
                        registryKeys.push_back(regKey);
                    }
                    std::sort(registryKeys.begin(),
                              registryKeys.end());
                    for (const auto& regKey : registryKeys) {
                        key += regKey + ";";
                    }
                    if (!states.contains(key)) {
                        if (states.size() >= 512) {
                            // Growing instantiations
                            // (`walk[Box[T]]` recursing on
                            // `Box[Box[T]]`): the complete
                            // conservative set stays sound.
                            fallback();
                            if (signature) {
                                termClaims = signature
                                    ->viewReturnStaticClaims;
                            }
                            if (!selected.has_value() &&
                                signature &&
                                signature
                                    ->hasViewReturnSourceSummary()) {
                                selected = signature
                                               ->viewReturnSources();
                            }
                            return;
                        }
                        EvalState state;
                        state.expr = *equation;
                        state.bindings = calleeBindings;
                        state.bounds = calleeBounds;
                        state.registry = calleeRegistry;
                        states.emplace(key, std::move(state));
                        dirty = true;
                    }
                    if (visiting.contains(key)) {
                        const auto& stateValue = states[key].value;
                        selected = stateValue.has_value()
                            ? std::optional<std::set<size_t>>(
                                  stateValue->sources)
                            : std::nullopt;
                        if (stateValue.has_value()) {
                            termClaims = stateValue->staticClaims;
                            selectedPaths = stateValue->paramPaths;
                            termSelfPaths = stateValue->selfPaths;
                        }
                        poison = !selected.has_value();
                        return;
                    }
                    const EvalState snapshot = states[key];
                    visiting.insert(key);
                    std::optional<ViewSourceEvaluation> value =
                        evaluateExpr(snapshot.expr,
                                     snapshot.bindings,
                                     snapshot.bounds,
                                     snapshot.registry);
                    visiting.erase(key);
                    if (states[key].value != value) {
                        states[key].value = value;
                        dirty = true;
                    }
                    selected = value.has_value()
                        ? std::optional<std::set<size_t>>(
                              value->sources)
                        : std::nullopt;
                    if (value.has_value()) {
                        termClaims = value->staticClaims;
                        selectedPaths = value->paramPaths;
                        termSelfPaths = value->selfPaths;
                    }
                    poison = !selected.has_value();
                };

            if (term.isContractDispatch &&
                term.receiverType.has_value()) {
                const ResolvedType receiver = stripView(
                    substituteType(*term.receiverType, bound));
                std::vector<ResolvedType> contractArgs;
                for (const auto& arg : term.contractArgs) {
                    contractArgs.push_back(
                        substituteType(arg, bound));
                }
                // Resolve the one implementation the overlap
                // rule admits for this receiver and contract.
                // A generic receiver, an invisible
                // implementation, an unprovable impl bound, or
                // any ambiguity keeps the conservative set:
                // narrowing is claimed only from the resolved
                // implementation's own equation.
                const FunctionSignature* resolved = nullptr;
                std::vector<ResolvedType> resolvedTypeArgs;
                if (!receiver.isGeneric &&
                    !receiver.isUnknown() &&
                    !receiver.isOpaqueExternal()) {
                    size_t implMatches = 0;
                    Bindings implBindings;
                    for (const auto& impl :
                         analysisResult.contractImpls) {
                        if (impl.isDerived ||
                            !sameContract(
                                impl.contractName,
                                impl.contractIdentity,
                                term.contractName,
                                term.contractIdentity) ||
                            impl.targetArgs.size() !=
                                receiver.params.size() ||
                            impl.contractArgs.size() !=
                                contractArgs.size()) {
                            continue;
                        }
                        if (!impl.targetIdentity.empty() &&
                            !receiver.nominalIdentity.empty()) {
                            if (impl.targetIdentity !=
                                receiver.nominalIdentity) {
                                continue;
                            }
                        } else if (canonicalTypeName(
                                       impl.targetName) !=
                                   canonicalTypeName(
                                       receiver.name)) {
                            continue;
                        }
                        Bindings candidate;
                        bool matched = true;
                        for (size_t i = 0;
                             i < impl.targetArgs.size(); ++i) {
                            matched = matched &&
                                matchPattern(impl.targetArgs[i],
                                             receiver.params[i],
                                             candidate);
                        }
                        for (size_t i = 0;
                             i < impl.contractArgs.size(); ++i) {
                            matched = matched &&
                                matchPattern(impl.contractArgs[i],
                                             contractArgs[i],
                                             candidate);
                        }
                        if (!matched) {
                            continue;
                        }
                        bool boundsOk = true;
                        for (const auto& implBound : impl.bounds) {
                            const auto actual =
                                candidate.find(implBound.param);
                            if (actual == candidate.end()) {
                                boundsOk = false;
                                break;
                            }
                            std::vector<ResolvedType> boundArgs;
                            for (const auto& arg :
                                 implBound.contractArgs) {
                                boundArgs.push_back(
                                    substituteType(arg, candidate));
                            }
                            boundsOk = boundsOk &&
                                satisfiesContract(
                                    actual->second,
                                    implBound.contract, boundArgs,
                                    bounds,
                                    implBound.contractIdentity);
                        }
                        if (!boundsOk) {
                            continue;
                        }
                        ++implMatches;
                        implBindings = candidate;
                    }
                    if (implMatches == 1) {
                        const std::string suffix =
                            "." + term.methodName;
                        std::unordered_map<
                            std::string,
                            std::pair<const FunctionSignature*,
                                      Bindings>>
                            methodMatches;
                        for (const auto& [key, signature] :
                             analysisResult.functionsByName) {
                            if (signature.identity.empty() ||
                                key.size() <= suffix.size() ||
                                key.compare(
                                    key.size() - suffix.size(),
                                    suffix.size(), suffix) != 0 ||
                                !signature.receiverType
                                     .has_value() ||
                                !sameContract(
                                    signature.contractName,
                                    signature.contractIdentity,
                                    term.contractName,
                                    term.contractIdentity)) {
                                continue;
                            }
                            Bindings candidate = implBindings;
                            if (!matchPattern(
                                    *signature.receiverType,
                                    receiver, candidate)) {
                                continue;
                            }
                            methodMatches.emplace(
                                signature.identity,
                                std::make_pair(&signature,
                                               candidate));
                        }
                        if (methodMatches.size() == 1) {
                            const auto& [signature, candidate] =
                                methodMatches.begin()->second;
                            resolved = signature;
                            for (const auto& param :
                                 signature->typeParams) {
                                const auto it =
                                    candidate.find(param);
                                if (it != candidate.end()) {
                                    resolvedTypeArgs.push_back(
                                        it->second);
                                } else {
                                    ResolvedType placeholder;
                                    placeholder.name = param;
                                    placeholder.category =
                                        TypeCategory::Owned;
                                    placeholder.isGeneric = true;
                                    resolvedTypeArgs.push_back(
                                        placeholder);
                                }
                            }
                        }
                    }
                }
                if (resolved) {
                    evaluateCallee(resolved->identity, resolved,
                                   nullptr, resolvedTypeArgs);
                } else {
                    fallback();
                }
            } else if (!term.calleeIdentity.empty()) {
                std::vector<ResolvedType> typeArgs;
                for (const auto& arg : term.calleeTypeArgs) {
                    typeArgs.push_back(substituteType(arg, bound));
                }
                const FunctionSignature* signature =
                    findSignatureByIdentity(term.calleeIdentity);
                const auto infoIt = reg.find(term.calleeIdentity);
                const ViewReturnEquationInfo* info =
                    infoIt != reg.end() ? &infoIt->second : nullptr;
                if (info &&
                    (!signature ||
                     !signature->viewReturnSourceExpr
                          .has_value())) {
                    evaluateCallee(term.calleeIdentity, nullptr,
                                   info, typeArgs);
                } else if (signature) {
                    evaluateCallee(term.calleeIdentity, signature,
                                   nullptr, typeArgs);
                } else {
                    fallback();
                }
            } else {
                fallback();
            }

            if (poison || !selected.has_value()) {
                return std::nullopt;
            }
            evaluation.staticClaims.insert(termClaims.begin(),
                                           termClaims.end());
            for (const size_t index : *selected) {
                if (index >= term.inputs.size()) {
                    return std::nullopt;
                }
                const auto input = evaluateExpr(
                    term.inputs[index], bound, bounds, reg);
                if (!input.has_value()) {
                    return std::nullopt;
                }
                // Compose path confinement: the callee
                // borrows path `p` of its parameter, the
                // argument borrows path `q` of an enclosing
                // parameter, so the result borrows `q + p`.
                // A callee with no proven path (a builtin
                // receiver source, a conservative summary)
                // borrows somewhere inside the argument
                // value itself, so the result stays confined
                // to `q` (`self.values.span()` borrows
                // `values` of `self`). An argument with no
                // confinement may point anywhere in the
                // enclosing parameter, so it widens that
                // parameter back to its whole root.
                const auto calleePaths =
                    selectedPaths.find(index);
                const std::set<std::vector<std::string>>
                    wholeInput{{}};
                const std::set<std::vector<std::string>>&
                    suffixes =
                        calleePaths != selectedPaths.end()
                            ? calleePaths->second
                            : wholeInput;
                for (const size_t param : input->sources) {
                    const auto inputPaths =
                        input->paramPaths.find(param);
                    std::optional<
                        std::set<std::vector<std::string>>>
                        composed;
                    if (inputPaths != input->paramPaths.end()) {
                        composed =
                            std::set<std::vector<std::string>>{};
                        for (const auto& prefix :
                             inputPaths->second) {
                            for (const auto& suffix : suffixes) {
                                std::vector<std::string> path =
                                    prefix;
                                path.insert(path.end(),
                                            suffix.begin(),
                                            suffix.end());
                                composed->insert(std::move(path));
                            }
                        }
                    }
                    if (!evaluation.sources.contains(param)) {
                        evaluation.sources.insert(param);
                        if (composed.has_value()) {
                            evaluation.paramPaths[param] =
                                *composed;
                        }
                    } else if (!composed.has_value()) {
                        evaluation.paramPaths.erase(param);
                    } else if (const auto existing =
                                   evaluation.paramPaths.find(param);
                               existing !=
                               evaluation.paramPaths.end()) {
                        existing->second.insert(composed->begin(),
                                                composed->end());
                    }
                }
                // Local-owner paths compose exactly like
                // parameter paths: the input borrows path
                // `q` of a local, the callee borrows path
                // `p` inside its input, so the result
                // borrows `q + p` of that local.
                for (const auto& [key, prefixes] :
                     input->localPaths) {
                    for (const auto& prefix : prefixes) {
                        for (const auto& suffix : suffixes) {
                            std::vector<std::string> path =
                                prefix;
                            path.insert(path.end(),
                                        suffix.begin(),
                                        suffix.end());
                            evaluation.localPaths[key].insert(
                                std::move(path));
                        }
                    }
                }
                if (calleePaths == selectedPaths.end()) {
                    evaluation.selfPaths.insert(
                        input->selfPaths.begin(),
                        input->selfPaths.end());
                }
                evaluation.staticClaims.insert(
                    input->staticClaims.begin(),
                    input->staticClaims.end());
            }
            evaluation.selfPaths.insert(termSelfPaths.begin(),
                                        termSelfPaths.end());
        }
        return evaluation;
    };

    std::optional<ViewSourceEvaluation> result;
    int pass = 0;
    do {
        dirty = false;
        visiting.clear();
        result = evaluateExpr(expr, bindings, assumedBounds,
                              registry);
        ++pass;
    } while (dirty && pass < 256);
    if (stable) {
        *stable = !dirty;
    }
    return result;
}

std::optional<ViewSourceExpr> SemanticAnalyzer::resolveViewSources(
    const Expr* expr) const {
    if (!expr) {
        return std::nullopt;
    }
    // The local place an expression borrows when it is
    // used as a view source (`ref h.xs`, `h.xs.span()`):
    // the local owner's binding key and the place path
    // inside it. Empty for a parameter/static/non-place.
    const auto localPlacePaths =
        [this](const Expr* place) {
            std::map<std::string,
                     std::set<std::vector<std::string>>>
                result;
            const Expr* root = place;
            std::vector<std::string> placePath;
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(root)) {
                    placePath.insert(placePath.begin(),
                                     member->member);
                    root = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<const IndexExpr*>(
                                   root)) {
                    placePath.insert(placePath.begin(), "[]");
                    root = index->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<const BorrowExpr*>(
                                   root)) {
                    root = borrow->target.get();
                } else {
                    break;
                }
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(root)) {
                if (const auto symbol =
                        lookupSymbol(ident->name);
                    symbol &&
                    symbol->kind == SymbolKind::Variable &&
                    symbol->origin !=
                        BindingOrigin::Parameter &&
                    !symbol->isStatic &&
                    !symbol->backendBindingKey.empty() &&
                    // A static-claim handle's owner is the
                    // static root, guarded by the claim
                    // summary that already travels with the
                    // value: naming the local handle would
                    // report a proven claim return as a
                    // local escape.
                    !(symbol->viewSources.has_value() &&
                      (!symbol->viewSources->params.empty() ||
                       !symbol->viewSources->staticClaims
                            .empty()) &&
                      symbol->viewSources->localPaths
                          .empty())) {
                    result[symbol->backendBindingKey].insert(
                        placePath);
                }
            }
            return result;
        };

    if (dynamic_cast<const StringExpr*>(expr)) {
        return ViewSourceExpr{}; // static text borrows no owner
    }

    if (auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
        // `None` carries no borrow payload: like a string
        // literal it borrows no owner, so a function returning
        // `None` on one path and `Some(view)` on another has
        // exactly the view's sources. The same holds for a
        // fn-carrying `Maybe[fn]`: the absent closure borrows
        // no owner, so `return None` beside `return Some(f)`
        // is proven, not an escape.
        if (ident->name == "None") {
            const auto ctor = analysisResult.choiceConstructors.find(expr);
            if (ctor != analysisResult.choiceConstructors.end() &&
                (typeMayCarryBorrow(ctor->second.resultType) ||
                 typeMayCarryFnProvenance(
                     ctor->second.resultType))) {
                return ViewSourceExpr{};
            }
        }
        const auto sym = lookupSymbol(ident->name);
        if (sym && sym->kind == SymbolKind::Variable) {
            if (sym->isStatic) {
                // A static Pool is not a static borrow like
                // static text: naming it in a view claims
                // the one exclusive root, so the equation
                // names that root and callers guard it. A
                // scalar/text static is shared and immutable,
                // so it borrows no owner.
                ViewSourceExpr sources;
                if (canonicalTypeName(sym->type.name) == "Pool") {
                    sources.staticClaims.insert(
                        nominalTypeIdentity(
                            currentModuleName == "<unknown>"
                                ? std::string{}
                                : currentModuleName,
                            ident->name));
                }
                return sources;
            }
            std::optional<ViewSourceExpr> sources =
                sym->viewSources;
            const auto joinStored =
                [&](const ViewSourceExpr& stored) {
                    if (sources.has_value()) {
                        sources = unionViewSources(
                            std::move(*sources), stored);
                    } else {
                        sources = stored;
                    }
                };
            if (!sym->backendBindingKey.empty()) {
                if (const auto local =
                        currentLocalStoreSources.find(
                            sym->backendBindingKey);
                    local != currentLocalStoreSources.end()) {
                    joinStored(local->second);
                }
            }
            if (sym->origin == BindingOrigin::Parameter &&
                sym->viewSources.has_value() &&
                sym->viewSources->params.size() == 1) {
                const size_t place =
                    *sym->viewSources->params.begin();
                if (const auto effect =
                        currentStoreEffectEquations.find(place);
                    effect !=
                        currentStoreEffectEquations.end()) {
                    joinStored(effect->second.sources);
                }
            }
            return sources;
        }
        return std::nullopt;
    }

    // A field/index projection of a place rooted at a
    // parameter confines the borrow to that path:
    // `self.values.span()` borrows `values` of `self`, not
    // the whole receiver, so a disjoint field may mutate
    // while the carrier lives. A projection of a carrier or
    // view-shape value is not a place field (its stored
    // borrow may point anywhere in the owner), so it keeps
    // the whole-root spelling.
    const auto projectSources =
        [&](const Expr* object,
            const std::string& step) -> std::optional<ViewSourceExpr> {
        auto sources = resolveViewSources(object);
        if (!sources.has_value() || sources->unknown) {
            return sources;
        }
        const Expr* root = object;
        while (root) {
            if (const auto* innerMember =
                    dynamic_cast<const MemberExpr*>(root)) {
                root = innerMember->object.get();
            } else if (const auto* innerIndex =
                           dynamic_cast<const IndexExpr*>(root)) {
                root = innerIndex->object.get();
            } else if (const auto* innerBorrow =
                           dynamic_cast<const BorrowExpr*>(root)) {
                root = innerBorrow->target.get();
            } else {
                break;
            }
        }
        const auto* ident = dynamic_cast<const IdentExpr*>(root);
        const auto symbol = ident ? lookupSymbol(ident->name)
                                  : std::shared_ptr<Symbol>{};
        if (!symbol || symbol->kind != SymbolKind::Variable ||
            !symbol->type.scopeName.empty() ||
            !symbol->type.viewScope.empty() ||
            symbol->type.name == "Str" ||
            symbol->type.name == "Span" ||
            symbol->type.name == "Maybe" ||
            symbol->type.name == "Result" ||
            symbol->type.name == "Fn") {
            return sources;
        }
        // Projecting a field/element of a value that may
        // borrow inside itself (`h.fs` where `h`'s stored
        // closure captured `h.xs`): the projected carrier
        // borrows those paths of the root place, named as
        // local/parameter paths of the root, not as paths
        // inside the projected value.
        std::optional<size_t> convertedPlace;
        if (!sources->selfPaths.empty()) {
            if (symbol->origin == BindingOrigin::Parameter &&
                symbol->viewSources.has_value() &&
                symbol->viewSources->params.size() == 1) {
                const size_t place =
                    *symbol->viewSources->params.begin();
                sources->params.insert(place);
                convertedPlace = place;
                sources->paramPaths[place].insert(
                    sources->selfPaths.begin(),
                    sources->selfPaths.end());
            } else if (symbol->origin !=
                           BindingOrigin::Parameter &&
                       !symbol->isStatic &&
                       !symbol->backendBindingKey.empty()) {
                sources->localPaths[symbol->backendBindingKey]
                    .insert(sources->selfPaths.begin(),
                            sources->selfPaths.end());
            }
            sources->selfPaths.clear();
        }
        for (const size_t param : sources->params) {
            if (convertedPlace.has_value() &&
                param == *convertedPlace) {
                continue;
            }
            const auto existing = sources->paramPaths.find(param);
            std::set<std::vector<std::string>> projected;
            if (existing == sources->paramPaths.end()) {
                projected.insert({step});
            } else {
                for (std::vector<std::string> path :
                     existing->second) {
                    path.push_back(step);
                    projected.insert(std::move(path));
                }
            }
            sources->paramPaths[param] = std::move(projected);
        }
        return sources;
    };

    if (auto* member = dynamic_cast<const MemberExpr*>(expr)) {
        return projectSources(member->object.get(), member->member);
    }

    if (auto* index = dynamic_cast<const IndexExpr*>(expr)) {
        return projectSources(index->object.get(), "[]");
    }

    if (auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
        auto sources = resolveViewSources(borrow->target.get());
        // `ref h.xs` borrows the local place itself: name
        // the local owner and path, which no parameter
        // index can. Without this a maker forwarding the
        // borrow into a stored closure looked proven-empty
        // and the guard vanished at the frame boundary.
        const auto placePaths = localPlacePaths(borrow->target.get());
        if (!placePaths.empty()) {
            if (!sources.has_value()) {
                sources = ViewSourceExpr{};
            }
            if (!sources->unknown) {
                for (const auto& [key, paths] : placePaths) {
                    sources->localPaths[key].insert(
                        paths.begin(), paths.end());
                }
            }
        }
        return sources;
    }

    // A view-shape literal carries the union of its fields'
    // sources: `PairView { first: a, second: b }` may borrow
    // both owners, and the return may-set must name both so
    // callers guard each one (scoped workspace regression).
    if (auto* shape = dynamic_cast<const ShapeInitExpr*>(expr)) {
        ViewSourceExpr joined;
        for (const auto& field : shape->fields) {
            const ResolvedType* fieldType =
                lookupExprType(field.value.get());
            if (fieldType &&
                !typeMayCarryFnProvenance(*fieldType)) {
                continue; // owned/plain field borrows no owner
            }
            auto source = resolveViewSources(field.value.get());
            if (!source.has_value()) return std::nullopt;
            // A field value borrowing inside itself borrows
            // that path under the field of this aggregate.
            std::set<std::vector<std::string>> prefixed;
            for (std::vector<std::string> path :
                 source->selfPaths) {
                path.insert(path.begin(), field.name);
                prefixed.insert(std::move(path));
            }
            source->selfPaths = std::move(prefixed);
            joined = unionViewSources(std::move(joined), *source);
        }
        return joined;
    }
    if (auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
        ViewSourceExpr joined;
        for (size_t i = 0; i < tuple->elements.size(); ++i) {
            const auto& element = tuple->elements[i];
            const ResolvedType* elementType =
                lookupExprType(element.get());
            if (elementType &&
                !typeMayCarryFnProvenance(*elementType)) {
                continue;
            }
            auto source = resolveViewSources(element.get());
            if (!source.has_value()) return std::nullopt;
            std::set<std::vector<std::string>> prefixed;
            for (std::vector<std::string> path :
                 source->selfPaths) {
                path.insert(path.begin(), std::to_string(i));
                prefixed.insert(std::move(path));
            }
            source->selfPaths = std::move(prefixed);
            joined = unionViewSources(std::move(joined), *source);
        }
        return joined;
    }
    if (auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
        // Collection literal (`vec[...]`, `set[...]`,
        // `map{k: v}` flattened pairs): the container
        // carries the union of its fn/carrier elements.
        ViewSourceExpr joined;
        for (const auto& element : array->elements) {
            const ResolvedType* elementType =
                lookupExprType(element.get());
            if (elementType &&
                !typeMayCarryFnProvenance(*elementType)) {
                continue;
            }
            auto source = resolveViewSources(element.get());
            if (!source.has_value()) return std::nullopt;
            std::set<std::vector<std::string>> prefixed;
            for (std::vector<std::string> path :
                 source->selfPaths) {
                path.insert(path.begin(), "[]");
                prefixed.insert(std::move(path));
            }
            source->selfPaths = std::move(prefixed);
            joined = unionViewSources(std::move(joined), *source);
        }
        return joined;
    }
    if (auto* closure = dynamic_cast<const ClosureExpr*>(expr)) {
        // Implicit fn provenance: a `move` closure carries
        // exactly the provenance of its carrier/fn captures
        // (owned/plain captures are owned by the heap
        // environment and borrow no outside owner). A
        // borrow closure's environment is a stack slot, so
        // it can never cross a frame: an owned/plain borrow
        // capture makes the value unproven here, and the
        // borrow-store/return rules reject the rest by
        // name. No allocation or copy is introduced.
        ViewSourceExpr joined;
        for (const ClosureCapture& capture : closure->captures) {
            const auto symbol = lookupSymbol(capture.name);
            if (!symbol ||
                symbol->kind != SymbolKind::Variable) {
                return std::nullopt;
            }
            const bool carrierCapture =
                typeMayCarryFnProvenance(symbol->type) ||
                (symbol->viewSources.has_value() &&
                 (!symbol->viewSources->staticClaims.empty() ||
                  !symbol->viewSources->params.empty() ||
                  !symbol->viewSources->selfPaths.empty() ||
                  !symbol->viewSources->localPaths.empty() ||
                  !symbol->viewSources->calls.empty()));
            if (!carrierCapture) {
                if (!closure->isMove) {
                    return std::nullopt;
                }
                continue;
            }
            if (!symbol->viewSources.has_value()) {
                return std::nullopt;
            }
            joined = unionViewSources(
                std::move(joined), *symbol->viewSources);
            if (!symbol->backendBindingKey.empty()) {
                if (const auto local =
                        currentLocalStoreSources.find(
                            symbol->backendBindingKey);
                    local != currentLocalStoreSources.end()) {
                    joined = unionViewSources(
                        std::move(joined), local->second);
                }
            }
        }
        if (joined.unknown) {
            return std::nullopt;
        }
        return joined;
    }

    const auto branchTail = [](const BlockStmt* block) -> const Expr* {
        if (!block || block->statements.empty()) return nullptr;
        const auto* stmt =
            dynamic_cast<const ExprStmt*>(block->statements.back().get());
        return stmt ? stmt->expr.get() : nullptr;
    };

    // Referent type of a receiver/operand expression, with
    // the borrow view stripped: the dispatch receiver
    // pattern (`T`, `Box[T]`, `Holder`) an equation term
    // carries for per-instantiation resolution.
    const auto referentType =
        [this](const Expr* target) -> std::optional<ResolvedType> {
        const ResolvedType* type = lookupExprType(target);
        if (!type) {
            return std::nullopt;
        }
        ResolvedType referent = *type;
        referent.viewKind.clear();
        referent.viewScope.clear();
        if (referent.category == TypeCategory::View) {
            referent.category = TypeCategory::Owned;
        }
        return referent;
    };
    // Type arguments of a generic implementation method at
    // this receiver: match the declaration's receiver
    // pattern (`Box[T]`) against the receiver's actual type
    // (`Box[Holder]`). Empty when any parameter stays
    // unbound; evaluation then keeps the conservative set.
    const auto deriveMethodTypeArgs =
        [this](const FunctionSignature& signature,
               const Expr* receiver) {
        std::vector<ResolvedType> typeArgs;
        if (signature.typeParams.empty() || !receiver) {
            return typeArgs;
        }
        const FunctionSignature* declaration =
            findSignatureByIdentity(signature.identity);
        const std::optional<ResolvedType> pattern =
            declaration && declaration->receiverType.has_value()
                ? declaration->receiverType
                : signature.receiverType;
        const ResolvedType* actual = lookupExprType(receiver);
        if (!pattern.has_value() || !actual) {
            return typeArgs;
        }
        std::unordered_map<std::string, ResolvedType> bound;
        const std::function<bool(const ResolvedType&,
                                 const ResolvedType&)>
            match = [&](const ResolvedType& pat,
                        const ResolvedType& act) -> bool {
            if (pat.isGeneric) {
                bound.emplace(pat.name, act);
                return true;
            }
            if (pat.params.size() != act.params.size()) {
                return false;
            }
            bool matched = true;
            for (size_t i = 0; i < pat.params.size(); ++i) {
                matched =
                    matched && match(pat.params[i], act.params[i]);
            }
            return matched;
        };
        ResolvedType actualBase = *actual;
        actualBase.viewKind.clear();
        actualBase.viewScope.clear();
        if (!match(*pattern, actualBase)) {
            return typeArgs;
        }
        for (const auto& param : signature.typeParams) {
            const auto it = bound.find(param);
            if (it == bound.end()) {
                return std::vector<ResolvedType>{};
            }
            ResolvedType arg = it->second;
            arg.viewKind.clear();
            arg.viewScope.clear();
            typeArgs.push_back(std::move(arg));
        }
        return typeArgs;
    };
    // Contract arguments of the bound that provided a
    // dispatch method, mirroring contractMethodSignature's
    // first-matching-bound choice so the equation term
    // names the same contract instantiation the body was
    // checked against.
    const auto boundContractArgs =
        [this](const ResolvedType& receiver,
               const std::string& contractName,
               const std::string& contractIdentity,
               const std::string& methodName) {
        std::vector<ResolvedType> args;
        if (!receiver.isGeneric) {
            return args;
        }
        for (const auto& bound : currentBounds) {
            if (bound.param != receiver.name) {
                continue;
            }
            const bool sameContract =
                !bound.contractIdentity.empty() &&
                        !contractIdentity.empty()
                    ? bound.contractIdentity == contractIdentity
                    : bound.contract == contractName;
            if (!sameContract) {
                continue;
            }
            const auto contractIt =
                analysisResult.contractsByName.find(bound.contract);
            if (contractIt == analysisResult.contractsByName.end() ||
                !contractIt->second.methods.contains(methodName)) {
                continue;
            }
            return bound.contractArgs;
        }
        return args;
    };

    if (auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
        const auto a = resolveViewSources(branchTail(ifExpr->thenBlock.get()));
        const auto b = resolveViewSources(branchTail(ifExpr->elseBlock.get()));
        if (!a.has_value() || !b.has_value()) return std::nullopt;
        return unionViewSources(*a, *b);
    }
    if (auto* pickExpr = dynamic_cast<const PickExpr*>(expr)) {
        if (pickExpr->branches.empty()) return std::nullopt;
        ViewSourceExpr joined;
        for (const auto& branch : pickExpr->branches) {
            const auto source =
                resolveViewSources(branchTail(branch.body.get()));
            if (!source.has_value()) return std::nullopt;
            joined = unionViewSources(std::move(joined), *source);
        }
        return joined;
    }
    if (auto* call = dynamic_cast<const CallExpr*>(expr)) {
        // `pool.take()` on a static Pool claims the exclusive
        // root: the equation names it, so a downgraded
        // `return ref handle` still guards the root at the
        // caller instead of looking like a static return.
        if (auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get());
            member && member->member == "take") {
            if (auto* objectIdent = dynamic_cast<const IdentExpr*>(
                    member->object.get())) {
                const auto sym = lookupSymbol(objectIdent->name);
                if (sym && sym->kind == SymbolKind::Variable &&
                    sym->isStatic &&
                    canonicalTypeName(sym->type.name) == "Pool") {
                    ViewSourceExpr sources;
                    sources.staticClaims.insert(
                        nominalTypeIdentity(
                            currentModuleName == "<unknown>"
                                ? std::string{}
                                : currentModuleName,
                            objectIdent->name));
                    return sources;
                }
            }
        }
        // Carrier constructors pass the payload's sources
        // through: `Some(self.values.span())` borrows exactly
        // what the span borrows, and `Fail(...)` carries only
        // the owned error, so it borrows no owner. Only the
        // builtin Maybe/Result carriers unwrap; a user choice
        // may not store a borrowed payload at all.
        const auto ctor = analysisResult.choiceConstructors.find(expr);
        if (ctor != analysisResult.choiceConstructors.end() &&
            typeMayCarryFnProvenance(ctor->second.resultType)) {
            if ((ctor->second.variantName == "Some" ||
                 ctor->second.variantName == "Ok") &&
                call->args.size() == 1) {
                return resolveViewSources(call->args.front().get());
            }
            if (ctor->second.variantName == "Fail" ||
                ctor->second.variantName == "None") {
                return ViewSourceExpr{};
            }
            return std::nullopt;
        }

        const FunctionSignature* signature = nullptr;
        std::optional<MethodSignature> methodSignature;
        const Expr* receiverExpr = nullptr;
        std::string memberName;

        if (auto* calleeIdent = dynamic_cast<const IdentExpr*>(call->callee.get())) {
            signature = lookupFunctionSignature(calleeIdent->name);
        } else if (auto* member = dynamic_cast<const MemberExpr*>(call->callee.get())) {
            receiverExpr = member->object.get();
            memberName = member->member;
            if (auto* objectIdent = dynamic_cast<const IdentExpr*>(member->object.get())) {
                const auto sym = lookupSymbol(objectIdent->name);
                if (sym && sym->kind == SymbolKind::Module && sym->moduleInfo) {
                    const auto exported = sym->moduleInfo->exportedItems.find(member->member);
                    if (exported != sym->moduleInfo->exportedItems.end() &&
                        exported->second.kind == SymbolKind::Function &&
                        exported->second.functionSignature.has_value()) {
                        signature = &*exported->second.functionSignature;
                        receiverExpr = nullptr; // qualified fn, no receiver
                    }
                }
            }
            if (!signature) {
                // Static associated function (`Holder.make(...)`):
                // no receiver input, explicit arguments are the
                // source indices.
                if (const FunctionSignature* associated =
                        lookupCallableSignature(call->callee.get());
                    associated &&
                    !associated->receiverType.has_value()) {
                    signature = associated;
                    receiverExpr = nullptr;
                }
            }
            if (!signature) {
                methodSignature = lookupMethodSignature(call->callee.get());
            }
        }

        if (methodSignature.has_value()) {
            if (methodSignature->viewReturnFromReceiver) {
                auto sources = resolveViewSources(receiverExpr);
                // `h.xs.span()` borrows the local place
                // itself, exactly as `ref h.xs` does.
                const auto placePaths =
                    localPlacePaths(receiverExpr);
                if (!placePaths.empty()) {
                    if (!sources.has_value()) {
                        sources = ViewSourceExpr{};
                    }
                    if (!sources->unknown) {
                        for (const auto& [key, paths] :
                             placePaths) {
                            sources->localPaths[key].insert(
                                paths.begin(), paths.end());
                        }
                    }
                }
                return sources;
            }
            // Builtin element move-out: `pop`/`remove`/
            // `replace` hand back an element the receiver
            // held, so a closure element carries exactly the
            // receiver place's implicit provenance;
            // `try_push` hands the argument back on failure.
            // Map `insert` hands the replaced old value
            // back in its `Maybe`, exactly as `replace`
            // hands the old element back, so its payload
            // carries the receiver place's provenance too
            // (integrasi59 residual: `return
            // table.insert(1, Bag { fs: vec[m] })` rejected
            // CAT0202 as an unproven escape where the
            // `replace` and `try_push` returns were exact;
            // a Set `insert` returns `Bool`, which carries
            // no payload provenance). Without this the
            // result provenance was unknown and returning
            // a popped closure was CAT0202 even when the
            // container came from a parameter.
            if (methodSignature->isBuiltin &&
                (methodSignature->name == "pop" ||
                 methodSignature->name == "remove" ||
                 methodSignature->name == "replace" ||
                 (methodSignature->name == "insert" &&
                  methodSignature->receiverType.name ==
                      "Map"))) {
                return resolveViewSources(receiverExpr);
            }
            if (methodSignature->isBuiltin &&
                methodSignature->name == "try_push" &&
                !call->args.empty()) {
                return resolveViewSources(call->args[0].get());
            }
            if (methodSignature->viewReturnSourceArg.has_value()) {
                const size_t sourceIndex =
                    *methodSignature->viewReturnSourceArg;
                if (sourceIndex < call->args.size()) {
                    return resolveViewSources(
                        call->args[sourceIndex].get());
                }
                return std::nullopt;
            }
            signature = &methodSignature->function;
        }

        if (!signature && !methodSignature.has_value()) {
            // Calling a closure value (union integration batch 32):
            // the result may borrow from the closure's own
            // captures and from every provenance-carrying
            // argument, so its implicit provenance is that
            // union -- `wrap(m) { return m() }` borrows
            // from parameter `m`, exactly as returning `m`
            // itself would, and the caller guards `m`'s
            // owner while the result lives. An unproven
            // callee or carrying argument stays unproven:
            // the escape rules reject it by name instead of
            // guessing a source.
            const ResolvedType* resultType =
                lookupExprType(expr);
            const ResolvedType* calleeType =
                lookupExprType(call->callee.get());
            if (!resultType ||
                !typeMayCarryFnProvenance(*resultType) ||
                !calleeType ||
                !typeContainsFnNominal(*calleeType)) {
                return std::nullopt;
            }
            auto joined =
                resolveViewSources(call->callee.get());
            if (!joined.has_value() || joined->unknown) {
                return std::nullopt;
            }
            for (const auto& arg : call->args) {
                const ResolvedType* argType =
                    lookupExprType(arg.get());
                if (!argType ||
                    !typeMayCarryFnProvenance(*argType)) {
                    continue;
                }
                const auto source =
                    resolveViewSources(arg.get());
                if (!source.has_value() || source->unknown) {
                    return std::nullopt;
                }
                joined = unionViewSources(std::move(*joined),
                                          *source);
            }
            return joined;
        }
        if (!signature || signature->externalInfo.has_value() ||
            !typeMayCarryFnProvenance(signature->returnType)) {
            // A foreign result or a non-carrier return: no
            // proven source expression.
            return std::nullopt;
        }
        if (!signature->hasViewReturnSourceSummary() &&
            !signature->scopeReturnSourceParam.has_value() &&
            signature->identity.empty() &&
            !(methodSignature.has_value() &&
              !methodSignature->contractName.empty())) {
            return std::nullopt;
        }
        // A may-carry return (`T`) seeds no conservative
        // summary (see deriveConservativeViewReturnSource),
        // but the call term still names the callee identity
        // so evaluation applies its proven body equation;
        // the fixed fallback below is every may-carry input,
        // the complete conservative set if that equation is
        // unproven.

        // One input expression per callee parameter index:
        // a method's receiver is index 0 and explicit
        // argument k - 1 is index k; a free function's
        // argument k is index k. An input whose own
        // provenance is unknown is recorded unknown and only
        // poisons the result if the callee summary selects
        // it, so forwarding `inner(ref a, local)` stays exact
        // when `inner` never returns its second input.
        ViewSourceExpr::CallTerm term;
        const bool isMethod = methodSignature.has_value();
        const auto termInput =
            [&](const Expr* inputExpr, bool borrowedPlace) {
                auto input = resolveViewSources(inputExpr);
                if (borrowedPlace) {
                    const auto placePaths =
                        localPlacePaths(inputExpr);
                    if (!placePaths.empty()) {
                        if (!input.has_value()) {
                            input = ViewSourceExpr{};
                        }
                        if (!input->unknown) {
                            for (const auto& [key, paths] :
                                 placePaths) {
                                input->localPaths[key].insert(
                                    paths.begin(),
                                    paths.end());
                            }
                        }
                    }
                }
                ViewSourceExpr unknown;
                unknown.unknown = true;
                return input.value_or(unknown);
            };
        if (isMethod) {
            const bool borrowedReceiver =
                signature && signature->receiverType.has_value() &&
                signature->receiverType->isView();
            term.inputs.push_back(
                termInput(receiverExpr, borrowedReceiver));
        }
        for (const auto& arg : call->args) {
            const ResolvedType* argType =
                lookupExprType(arg.get());
            term.inputs.push_back(termInput(
                arg.get(),
                argType && argType->isView()));
        }

        // The term names the callee so evaluation can use
        // its return equation at this instantiation: a
        // local or imported declaration by identity (with
        // the call's type arguments), a contract dispatch
        // through a bound by contract + receiver pattern.
        // The signature's current may-set rides along as
        // the complete conservative fallback for any
        // dispatch evaluation cannot resolve -- a generic
        // receiver in the enclosing definition, an
        // implementation whose equation is unproven, a
        // recursion cap. Narrowing is only ever claimed
        // from the resolved implementation's own equation.
        term.hasFixedSources = true;
        if (signature->hasViewReturnSourceSummary()) {
            const auto sources = signature->viewReturnSources();
            term.fixedSources.assign(sources.begin(), sources.end());
        } else if (!signature->scopeReturnSourceParam.has_value()) {
            const size_t offset =
                signature->receiverType.has_value() ? 1 : 0;
            if (signature->receiverType.has_value() &&
                typeMayCarryFnProvenance(
                    *signature->receiverType)) {
                term.fixedSources.push_back(0);
            }
            for (size_t i = 0; i < signature->paramTypes.size();
                 ++i) {
                if (typeMayCarryFnProvenance(
                        signature->paramTypes[i])) {
                    term.fixedSources.push_back(offset + i);
                }
            }
        } else if (signature->scopeReturnSourceParam.has_value() &&
                   *signature->scopeReturnSourceParam != SIZE_MAX) {
            // Scoped-view return with no carrier summary:
            // the one parameter sharing the scope name
            // (a method's scope index counts explicit
            // arguments, hence the receiver offset).
            term.fixedSources.push_back(
                *signature->scopeReturnSourceParam +
                (isMethod ? 1 : 0));
        }
        const bool isDispatch =
            methodSignature.has_value() &&
            signature->identity.empty() &&
            !methodSignature->contractName.empty();
        if (isDispatch) {
            term.isContractDispatch = true;
            term.contractName = methodSignature->contractName;
            term.contractIdentity =
                methodSignature->contractIdentity;
            term.methodName = memberName;
            term.receiverType = referentType(receiverExpr);
            if (term.receiverType.has_value()) {
                term.contractArgs = boundContractArgs(
                    *term.receiverType, term.contractName,
                    term.contractIdentity, term.methodName);
            }
        } else if (!signature->identity.empty()) {
            term.calleeIdentity = signature->identity;
            if (const auto instantiation =
                    analysisResult.callInstantiations.find(call);
                instantiation !=
                analysisResult.callInstantiations.end()) {
                term.calleeTypeArgs =
                    instantiation->second.typeArgs;
            } else if (isMethod) {
                term.calleeTypeArgs =
                    deriveMethodTypeArgs(*signature, receiverExpr);
            }
        }
        ViewSourceExpr result;
        result.calls.push_back(std::move(term));
        return result;
    }

    if (auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
        // An operator method is a dispatch like any other:
        // `x + other` through a bound contract, or on a
        // generic implementation, returns a carrier whose
        // sources are the resolved implementation's
        // equation applied to the two operands. Without
        // this term the result's provenance was unknown,
        // which rejected every bound-operator return and
        // left a local carrier binding unguarded.
        const FunctionSignature* signature =
            lookupOperatorSignature(expr);
        if (!signature || signature->externalInfo.has_value() ||
            !typeMayCarryFnProvenance(signature->returnType) ||
            !signature->hasViewReturnSourceSummary()) {
            return std::nullopt;
        }
        const std::string methodName =
            binary->op == "+"   ? "add"
            : binary->op == "-" ? "sub"
            : binary->op == "*" ? "mul"
            : binary->op == "/" ? "div"
                                : "";
        if (methodName.empty()) {
            return std::nullopt;
        }
        ViewSourceExpr::CallTerm term;
        for (const Expr* operand :
             {binary->left.get(), binary->right.get()}) {
            const auto input = resolveViewSources(operand);
            ViewSourceExpr unknown;
            unknown.unknown = true;
            term.inputs.push_back(input.value_or(unknown));
        }
        term.hasFixedSources = true;
        const auto sources = signature->viewReturnSources();
        term.fixedSources.assign(sources.begin(), sources.end());
        if (signature->identity.empty() &&
            !signature->contractName.empty()) {
            term.isContractDispatch = true;
            term.contractName = signature->contractName;
            term.contractIdentity = signature->contractIdentity;
            term.methodName = methodName;
            term.receiverType = referentType(binary->left.get());
            if (term.receiverType.has_value()) {
                term.contractArgs = boundContractArgs(
                    *term.receiverType, term.contractName,
                    term.contractIdentity, term.methodName);
            }
        } else if (!signature->identity.empty()) {
            term.calleeIdentity = signature->identity;
            term.calleeTypeArgs = deriveMethodTypeArgs(
                *signature, binary->left.get());
        }
        ViewSourceExpr result;
        result.calls.push_back(std::move(term));
        return result;
    }

    return std::nullopt;
}

} // namespace claw::frontend
