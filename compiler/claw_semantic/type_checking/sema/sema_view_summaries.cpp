#include "claw_semantic/type_checking/sema/sema_internal.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

void SemanticAnalyzer::refineViewReturnSummaries() {
    if (viewReturnEquations.empty() &&
        storeEffectEquations.empty()) {
        return;
    }
    // Attach each proven-shape equation to every recorded
    // copy of its declaration signature first: evaluation
    // of a forwarding equation reads the callee's equation
    // from its signature, and per-call specialization later
    // re-evaluates the same equation at concrete type
    // arguments. An unknown equation (a return already
    // reported at record time) is not attached, so callers
    // keep the conservative summary instead of inheriting
    // the poison and reporting a second escape.
    for (const auto& [identity, equation] : viewReturnEquations) {
        if (!equation.seen || equation.sources.unknown) {
            continue;
        }
        const auto attach = [&](FunctionSignature& signature) {
            if (signature.identity == identity) {
                signature.viewReturnSourceExpr = equation.sources;
            }
        };
        for (auto& [fn, signature] :
             analysisResult.functionSignatures) {
            (void)fn;
            attach(signature);
        }
        for (auto& [name, signature] :
             analysisResult.functionsByName) {
            (void)name;
            attach(signature);
        }
        for (auto& [callee, method] :
             analysisResult.callMethodSignatures) {
            (void)callee;
            attach(method.function);
        }
        for (auto& [expr, signature] :
             analysisResult.callOperatorSignatures) {
            (void)expr;
            attach(signature);
        }
        for (auto& [callee, signature] :
             analysisResult.callFunctionSignatures) {
            (void)callee;
            attach(signature);
        }
    }
    // Implicit fn provenance store effects: evaluate every
    // recorded effect equation to its least fixpoint.
    // Direct stores name parameter sources; forwarding
    // stores compose the callee's effect for the target
    // place over this body's input provenance; a callee
    // with no proven summary (an unproven import) keeps
    // the conservative every-may-carry-input set. Sets
    // only grow, so iteration terminates.
    struct EvaluatedStore {
        std::set<size_t> sources;
        ViewSourcePaths sourcePaths;
        std::set<std::vector<std::string>> selfPaths;
        std::map<std::string,
                 std::set<std::vector<std::string>>>
            localPaths;
        std::set<std::string> staticClaims;
        // Store slots inside the target place; empty set
        // is no store recorded, nullopt is a store whose
        // slot could not be named.
        std::optional<std::set<std::vector<std::string>>>
            placePaths =
                std::set<std::vector<std::string>>{};
        bool unknown = false;
        bool proven = true;
    };
    std::set<const Expr*> specializedStoreCallees;
    std::map<std::string, std::map<size_t, EvaluatedStore>>
        evaluatedEffects;
    std::map<std::string,
             std::unordered_map<std::string, EvaluatedStore>>
        evaluatedLocals;
    const auto declarationBindings =
        [this](const std::string& identity) {
            std::unordered_map<std::string, ResolvedType>
                bindings;
            std::vector<BoundInfo> bounds;
            if (const FunctionSignature* declaration =
                    findSignatureByIdentity(identity)) {
                for (const auto& param :
                     declaration->typeParams) {
                    ResolvedType generic;
                    generic.name = param;
                    generic.category = TypeCategory::Owned;
                    generic.isGeneric = true;
                    bindings[param] = generic;
                }
                bounds = declaration->bounds;
            }
            return std::pair{bindings, bounds};
        };
    const auto evaluateInput =
        [&](const std::string& identity,
            const ViewSourceExpr& expr,
            const std::string& localKey, EvaluatedStore& out,
            const std::set<std::vector<std::string>>& suffixes =
                {{}},
            const std::unordered_map<std::string,
                                     ResolvedType>*
                bindingsOverride = nullptr) {
            const auto [declaredBindings, bounds] =
                declarationBindings(identity);
            const auto& bindings = bindingsOverride
                ? *bindingsOverride
                : declaredBindings;
            bool stable = true;
            const auto evaluated = evaluateViewSourceEquation(
                expr, bindings, bounds, {}, &stable);
            const auto composePaths =
                [&](const std::set<std::vector<std::string>>&
                        prefixes) {
                    std::set<std::vector<std::string>> composed;
                    for (const auto& prefix : prefixes) {
                        for (const auto& suffix : suffixes) {
                            std::vector<std::string> path =
                                prefix;
                            path.insert(path.end(),
                                        suffix.begin(),
                                        suffix.end());
                            composed.insert(std::move(path));
                        }
                    }
                    return composed;
                };
            const auto mergeSource =
                [&](size_t source,
                    const std::optional<
                        std::set<std::vector<std::string>>>&
                        paths) {
                    if (!out.sources.contains(source)) {
                        out.sources.insert(source);
                        if (paths.has_value()) {
                            out.sourcePaths[source] = *paths;
                        }
                    } else if (!paths.has_value()) {
                        out.sourcePaths.erase(source);
                    } else if (const auto existing =
                                   out.sourcePaths.find(source);
                               existing !=
                               out.sourcePaths.end()) {
                        existing->second.insert(
                            paths->begin(), paths->end());
                    }
                };
            if (!stable || !evaluated.has_value()) {
                out.unknown = true;
            } else {
                for (const size_t source : evaluated->sources) {
                    const auto paths =
                        evaluated->paramPaths.find(source);
                    if (paths == evaluated->paramPaths.end()) {
                        mergeSource(source, std::nullopt);
                    } else {
                        mergeSource(
                            source,
                            composePaths(paths->second));
                    }
                }
                for (const auto& [key, prefixes] :
                     evaluated->localPaths) {
                    const auto composed =
                        composePaths(prefixes);
                    out.localPaths[key].insert(
                        composed.begin(), composed.end());
                }
                if (suffixes ==
                    std::set<std::vector<std::string>>{{}}) {
                    out.selfPaths.insert(
                        evaluated->selfPaths.begin(),
                        evaluated->selfPaths.end());
                } else if (!localKey.empty()) {
                    out.localPaths[localKey].insert(
                        evaluated->selfPaths.begin(),
                        evaluated->selfPaths.end());
                }
                out.staticClaims.insert(
                    evaluated->staticClaims.begin(),
                    evaluated->staticClaims.end());
            }
            if (!localKey.empty()) {
                const auto& local =
                    evaluatedLocals[identity][localKey];
                for (const size_t source : local.sources) {
                    const auto paths =
                        local.sourcePaths.find(source);
                    if (paths == local.sourcePaths.end()) {
                        mergeSource(source, std::nullopt);
                    } else {
                        mergeSource(
                            source,
                            composePaths(paths->second));
                    }
                }
                for (const auto& [key, prefixes] :
                     local.localPaths) {
                    const auto composed =
                        composePaths(prefixes);
                    out.localPaths[key].insert(
                        composed.begin(), composed.end());
                }
                if (suffixes ==
                    std::set<std::vector<std::string>>{{}}) {
                    out.selfPaths.insert(local.selfPaths.begin(),
                                         local.selfPaths.end());
                } else {
                    out.localPaths[localKey].insert(
                        local.selfPaths.begin(),
                        local.selfPaths.end());
                }
                out.staticClaims.insert(
                    local.staticClaims.begin(),
                    local.staticClaims.end());
                out.unknown = out.unknown || local.unknown;
            }
        };
    for (int round = 0; round < 256; ++round) {
        bool changed = false;
        // Merge store slots `add` (relative to a callee
        // target place) into `target`, prefixed by the
        // place that target occupies in this frame. An
        // empty add set is no store and merges nothing; a
        // nullopt add or prefix poisons the place to
        // unknown, never guessed.
        const auto mergePlace =
            [](EvaluatedStore& target,
               const std::optional<
                   std::set<std::vector<std::string>>>& add,
               const std::optional<std::vector<std::string>>&
                   prefix) {
                if (add.has_value() && add->empty()) {
                    return;
                }
                if (!add.has_value() || !prefix.has_value()) {
                    target.placePaths = std::nullopt;
                    return;
                }
                if (!target.placePaths.has_value()) {
                    return;
                }
                for (const auto& path : *add) {
                    std::vector<std::string> full = *prefix;
                    full.insert(full.end(), path.begin(),
                                path.end());
                    target.placePaths->insert(
                        std::move(full));
                }
            };
        const auto mergeInto =
            [&](EvaluatedStore& target,
                const EvaluatedStore& add) {
                const EvaluatedStore before = target;
                for (const size_t source : add.sources) {
                    const auto paths =
                        add.sourcePaths.find(source);
                    if (!target.sources.contains(source)) {
                        target.sources.insert(source);
                        if (paths != add.sourcePaths.end()) {
                            target.sourcePaths[source] =
                                paths->second;
                        }
                    } else if (paths ==
                               add.sourcePaths.end()) {
                        target.sourcePaths.erase(source);
                    } else if (const auto existing =
                                   target.sourcePaths.find(
                                       source);
                               existing !=
                               target.sourcePaths.end()) {
                        existing->second.insert(
                            paths->second.begin(),
                            paths->second.end());
                    }
                }
                target.selfPaths.insert(add.selfPaths.begin(),
                                        add.selfPaths.end());
                for (const auto& [key, paths] :
                     add.localPaths) {
                    target.localPaths[key].insert(
                        paths.begin(), paths.end());
                }
                target.staticClaims.insert(
                    add.staticClaims.begin(),
                    add.staticClaims.end());
                mergePlace(target, add.placePaths,
                           std::vector<std::string>{});
                target.unknown = target.unknown || add.unknown;
                target.proven = target.proven && add.proven;
                changed = changed ||
                    target.sources != before.sources ||
                    target.sourcePaths != before.sourcePaths ||
                    target.selfPaths != before.selfPaths ||
                    target.localPaths != before.localPaths ||
                    target.staticClaims !=
                        before.staticClaims ||
                    target.placePaths != before.placePaths ||
                    target.unknown != before.unknown ||
                    target.proven != before.proven;
            };
        // Memoized re-evaluations for this round: a
        // recursive generic impl forwarding through
        // several bound dispatches otherwise re-evaluates
        // exponentially in the depth cap (integrasi43
        // audit). The key carries the chain flag: a
        // per-call specialization re-evaluation may
        // resolve forward chains the generic fixpoint
        // must not (integrasi43 false-reject).
        std::map<std::string, EvaluatedStore> reevalCache;
        std::set<std::string> reevalInProgress;
        // Re-evaluate one declaration's store effect (or
        // local container) at concrete type bindings, for
        // a generic forward chain (`go2[T]` forwarding to
        // `go[T]` forwarding to bound dispatch): the
        // generic fixpoint effect stays conservative, the
        // instantiation resolves every level. Defined
        // below, after evalForward. The chain flag says
        // whether inner forwards may resolve through
        // their recorded instantiation (per-call
        // specialization only); the audit re-evaluation
        // below runs in both contexts but only through
        // the type arguments captured on the forward
        // itself, never the recorded instantiation.
        std::function<EvaluatedStore(
            const std::string&, size_t,
            const std::unordered_map<std::string,
                                     ResolvedType>&,
            int, std::set<std::string>, bool)>
            evalEffectAt;
        std::function<EvaluatedStore(
            const std::string&, const std::string&,
            const std::unordered_map<std::string,
                                     ResolvedType>&,
            int, std::set<std::string>, bool)>
            evalLocalAt;
        const std::function<void(
            const StoreForward&, EvaluatedStore&,
            const std::unordered_map<std::string,
                                     ResolvedType>&,
            const std::string&, int,
            std::set<std::string>, bool)>
            evalForward =
            [&](const StoreForward& forward,
                EvaluatedStore& out,
                const std::unordered_map<
                    std::string, ResolvedType>& bindings,
                const std::string& ownerIdentity, int depth,
                std::set<std::string> visiting, bool chain) {
                // Bound dispatch resolves to the
                // admitted implementation once the
                // receiver pattern is concrete (per-call
                // specialization); in the generic body
                // it stays unproven over every input,
                // self included.
                std::string effectiveIdentity =
                    forward.calleeIdentity;
                if (!forward.contractName.empty() &&
                    forward.receiverType.has_value()) {
                    ResolvedType receiver =
                        substituteType(
                            *forward.receiverType,
                            bindings);
                    receiver.viewKind.clear();
                    if (!receiver.isGeneric &&
                        !receiver.name.empty()) {
                        for (const auto& impl :
                             analysisResult.contractImpls) {
                            const bool contractMatches =
                                impl.contractName ==
                                    forward.contractName ||
                                (!forward.contractIdentity
                                      .empty() &&
                                 impl.contractIdentity ==
                                     forward
                                         .contractIdentity);
                            if (!contractMatches) {
                                continue;
                            }
                            const bool targetMatches =
                                impl.targetName ==
                                    receiver.name ||
                                (!receiver.nominalIdentity.empty() &&
                                 impl.targetIdentity ==
                                     receiver.nominalIdentity);
                            if (!targetMatches) {
                                continue;
                            }
                            const std::string key =
                                receiver.name + "." +
                                forward.methodName;
                            const auto fnIt =
                                analysisResult.functionsByName.find(key);
                            if (fnIt ==
                                analysisResult.functionsByName.end()) {
                                continue;
                            }
                            effectiveIdentity =
                                fnIt->second.identity;
                            break;
                        }
                    }
                }
                const auto calleeRecord =
                    storeEffectEquations.find(
                        effectiveIdentity);
                if (calleeRecord ==
                    storeEffectEquations.end()) {
                    const FunctionSignature* callee =
                        findSignatureByIdentity(
                            effectiveIdentity);
                    if (callee &&
                        callee->storeEffectsProven) {
                        const auto effect =
                            callee->storeEffects.find(
                                forward.targetParam);
                        if (effect !=
                            callee->storeEffects.end()) {
                            out.selfPaths.insert(
                                effect->second.selfPaths
                                    .begin(),
                                effect->second.selfPaths
                                    .end());
                            for (const size_t source :
                                 effect->second.sources) {
                                const auto paths =
                                    effect->second
                                        .sourcePaths.find(
                                            source);
                                const std::set<
                                    std::vector<std::string>>
                                    suffixes =
                                        paths ==
                                                effect->second
                                                    .sourcePaths
                                                    .end()
                                            ? std::set<std::vector<
                                                  std::string>>{
                                                  {}}
                                            : paths->second;
                                if (source ==
                                    forward.targetParam) {
                                    // Self-store: the
                                    // stored value borrows
                                    // the target place
                                    // itself at these
                                    // paths.
                                    out.selfPaths.insert(
                                        suffixes.begin(),
                                        suffixes.end());
                                    continue;
                                }
                                if (source <
                                    forward.inputs.size()) {
                                    evaluateInput(
                                        ownerIdentity,
                                        forward.inputs[source],
                                        source <
                                                forward
                                                    .inputLocalKeys
                                                    .size()
                                            ? forward
                                                  .inputLocalKeys
                                                      [source]
                                            : std::string{},
                                        out, suffixes,
                                        &bindings);
                                }
                            }
                            out.staticClaims.insert(
                                effect->second.staticClaims
                                    .begin(),
                                effect->second.staticClaims
                                    .end());
                            mergePlace(
                                out,
                                effect->second.placePaths,
                                forward.targetPlacePath);
                        }
                        return;
                    }
                    // Unproven callee: it may store any
                    // may-carry input into the target.
                    out.proven = false;
                    out.placePaths = std::nullopt;
                    for (size_t i = 0;
                         i < forward.inputs.size(); ++i) {
                        if (!forward.inputs[i].unknown ||
                            !forward.inputLocalKeys[i]
                                 .empty()) {
                            evaluateInput(
                                ownerIdentity, forward.inputs[i],
                                forward.inputLocalKeys[i],
                                out, {{}}, &bindings);
                        }
                    }
                    return;
                }
                // Re-evaluate a generic callee's equation
                // at concrete bindings instead of reading
                // only its conservative generic effect,
                // which left wrappers unproven (ownership
                // adoption cannot guard an unproven
                // self-store, integrasi43 audit) and lost
                // the instantiation specialization of a
                // forward chain (integrasi43
                // false-reject). Two triggers, one
                // re-evaluation path (evalEffectAt, so
                // locals, store slots, and binding-aware
                // sources stay exact in both):
                //
                // Audit: the forward carries the type
                // arguments captured when its equation
                // was recorded (`run_arm[Holder](h)` in a
                // concrete helper, `run_arm[T](v)` under a
                // concrete specialization of the outer
                // generic). Captured arguments are this
                // call site's own, so this trigger is
                // sound in the generic fixpoint too.
                //
                // False-reject: a per-call specialization
                // chain (`go2[T]` forwarding to `go[T]`
                // forwarding to bound dispatch) composes
                // the forward node's recorded
                // instantiation with this frame's
                // bindings. Only in chain context: the
                // recorded instantiation is whichever
                // concrete call was analyzed last, so
                // chaining in the generic fixpoint would
                // let one instantiation's effect (a
                // storing Stash) contaminate the generic
                // effect every other call reads.
                EvaluatedStore calleeEffect =
                    evaluatedEffects[effectiveIdentity]
                                    [forward.targetParam];
                bool reevaluated = false;
                if (!forward.calleeTypeArgs.empty() &&
                    depth < 16) {
                    std::unordered_map<std::string,
                                       ResolvedType>
                        calleeBindings;
                    if (const FunctionSignature* calleeDecl =
                            findSignatureByIdentity(
                                effectiveIdentity)) {
                        for (size_t i = 0;
                             i <
                                 forward.calleeTypeArgs
                                     .size() &&
                             i < calleeDecl->typeParams.size();
                             ++i) {
                            calleeBindings
                                [calleeDecl->typeParams[i]] =
                                substituteType(
                                    forward.calleeTypeArgs[i],
                                    bindings);
                        }
                    }
                    // Identity bindings re-evaluate to
                    // the generic effect already read
                    // above; only a binding that changes
                    // a parameter (concrete type or a
                    // different parameter) can resolve a
                    // dispatch the generic body could not.
                    bool bindingChanges = false;
                    for (const auto& [param, bound] :
                         calleeBindings) {
                        if (!bound.isGeneric ||
                            bound.name != param) {
                            bindingChanges = true;
                        }
                    }
                    if (bindingChanges) {
                        const std::function<std::string(
                            const ResolvedType&)>
                            serializeType =
                            [&](const ResolvedType& type) {
                                std::string key = type.name;
                                key += type.isGeneric ? "?"
                                                      : "!";
                                key += type.nominalIdentity;
                                key += "<";
                                for (const ResolvedType&
                                         param : type.params) {
                                    key +=
                                        serializeType(param);
                                    key += ",";
                                }
                                key += ">";
                                return key;
                            };
                        std::string reevalKey =
                            effectiveIdentity + "|" +
                            std::to_string(
                                forward.targetParam) +
                            (chain ? "|chain" : "|generic");
                        for (const auto& [param, bound] :
                             calleeBindings) {
                            reevalKey += "|" + param + "=" +
                                serializeType(bound);
                        }
                        if (const auto cached =
                                reevalCache.find(reevalKey);
                            cached != reevalCache.end()) {
                            calleeEffect = cached->second;
                            reevaluated = true;
                        } else if (!reevalInProgress.contains(
                                       reevalKey)) {
                            // A recursive generic impl
                            // (`Pair[T]` dispatching to
                            // its inner `T`) re-entering
                            // the same key keeps the
                            // generic effect,
                            // conservative, instead of
                            // re-evaluating to the depth
                            // cap at every branch.
                            reevalInProgress.insert(reevalKey);
                            // Re-evaluation is a pure read
                            // of the equations: its merges
                            // must not mark the fixpoint
                            // changed every round.
                            const bool changedBefore = changed;
                            calleeEffect = evalEffectAt(
                                effectiveIdentity,
                                forward.targetParam,
                                calleeBindings, depth + 1,
                                visiting, chain);
                            changed = changedBefore;
                            reevalCache[reevalKey] =
                                calleeEffect;
                            reevalInProgress.erase(reevalKey);
                            reevaluated = true;
                        }
                    }
                }
                if (!reevaluated && chain && depth < 16 &&
                    forward.node) {
                    const FunctionSignature* calleeDecl =
                        findSignatureByIdentity(
                            effectiveIdentity);
                    const auto* forwardCall =
                        dynamic_cast<const CallExpr*>(
                            forward.node);
                    const auto instantiation =
                        forwardCall
                            ? analysisResult
                                  .callInstantiations.find(
                                      forwardCall)
                            : analysisResult
                                  .callInstantiations.end();
                    if (calleeDecl &&
                        !calleeDecl->typeParams.empty() &&
                        instantiation !=
                            analysisResult
                                .callInstantiations.end()) {
                        std::unordered_map<
                            std::string, ResolvedType>
                            composed;
                        bool anyConcrete = false;
                        const auto& typeArgs =
                            instantiation->second.typeArgs;
                        for (size_t i = 0;
                             i < calleeDecl->typeParams.size() &&
                             i < typeArgs.size();
                             ++i) {
                            ResolvedType arg =
                                substituteType(typeArgs[i],
                                               bindings);
                            anyConcrete = anyConcrete ||
                                !arg.isGeneric;
                            composed[calleeDecl
                                         ->typeParams[i]] =
                                std::move(arg);
                        }
                        std::string visitKey =
                            effectiveIdentity + ":" +
                            std::to_string(
                                forward.targetParam);
                        for (const auto& [param, arg] :
                             composed) {
                            visitKey += "|" + param + "=" +
                                arg.describeQualified();
                        }
                        if (anyConcrete &&
                            composed.size() ==
                                calleeDecl->typeParams
                                    .size() &&
                            !visiting.contains(visitKey)) {
                            visiting.insert(visitKey);
                            calleeEffect = evalEffectAt(
                                effectiveIdentity,
                                forward.targetParam,
                                composed, depth + 1,
                                visiting, true);
                        }
                    }
                }
                if (calleeEffect.unknown) {
                    out.unknown = true;
                }
                out.proven =
                    out.proven && calleeEffect.proven;
                out.selfPaths.insert(
                    calleeEffect.selfPaths.begin(),
                    calleeEffect.selfPaths.end());
                for (const size_t source :
                     calleeEffect.sources) {
                    const auto paths =
                        calleeEffect.sourcePaths.find(
                            source);
                    const std::set<std::vector<std::string>>
                        suffixes =
                            paths ==
                                    calleeEffect.sourcePaths
                                        .end()
                                ? std::set<std::vector<
                                      std::string>>{{}}
                                : paths->second;
                    if (source == forward.targetParam) {
                        out.selfPaths.insert(
                            suffixes.begin(),
                            suffixes.end());
                        continue;
                    }
                    if (source < forward.inputs.size()) {
                        evaluateInput(
                            ownerIdentity,
                            forward.inputs[source],
                            source <
                                    forward.inputLocalKeys
                                        .size()
                                ? forward.inputLocalKeys[source]
                                : std::string{},
                            out, suffixes, &bindings);
                    }
                }
                out.staticClaims.insert(
                    calleeEffect.staticClaims.begin(),
                    calleeEffect.staticClaims.end());
                mergePlace(out, calleeEffect.placePaths,
                           forward.targetPlacePath);
            };
        evalLocalAt =
            [&](const std::string& identity,
                const std::string& key,
                const std::unordered_map<
                    std::string, ResolvedType>& bindings,
                int depth,
                std::set<std::string> visiting, bool chain)
                -> EvaluatedStore {
            EvaluatedStore out;
            const auto record =
                storeEffectEquations.find(identity);
            if (record == storeEffectEquations.end() ||
                depth >= 16) {
                return evaluatedLocals[identity][key];
            }
            std::string visitKey = identity + ":local:" + key;
            for (const auto& [param, arg] : bindings) {
                visitKey += "|" + param + "=" +
                    arg.describeQualified();
            }
            if (!visiting.insert(visitKey).second) {
                return evaluatedLocals[identity][key];
            }
            if (const auto sources =
                    record->second.localSources.find(key);
                sources !=
                record->second.localSources.end()) {
                evaluateInput(identity, sources->second, "",
                              out, {{}}, &bindings);
            }
            if (const auto places =
                    record->second.localPlacePaths.find(key);
                places !=
                record->second.localPlacePaths.end()) {
                mergePlace(out, places->second,
                           std::vector<std::string>{});
            }
            if (const auto sourceKeys =
                    record->second.localSourceKeys.find(key);
                sourceKeys !=
                record->second.localSourceKeys.end()) {
                for (const std::string& sourceKey :
                     sourceKeys->second) {
                    mergeInto(out,
                              evalLocalAt(identity,
                                          sourceKey,
                                          bindings,
                                          depth + 1,
                                          visiting, chain));
                }
            }
            if (const auto forwards =
                    record->second.localForwards.find(key);
                forwards !=
                record->second.localForwards.end()) {
                for (const StoreForward& forward :
                     forwards->second) {
                    EvaluatedStore add;
                    evalForward(forward, add, bindings,
                                identity, depth, visiting,
                                chain);
                    mergeInto(out, add);
                }
            }
            return out;
        };
        evalEffectAt =
            [&](const std::string& identity, size_t place,
                const std::unordered_map<
                    std::string, ResolvedType>& bindings,
                int depth,
                std::set<std::string> visiting, bool chain)
                -> EvaluatedStore {
            EvaluatedStore out;
            const auto record =
                storeEffectEquations.find(identity);
            if (record == storeEffectEquations.end()) {
                return out;
            }
            const auto equation =
                record->second.effects.find(place);
            if (equation == record->second.effects.end()) {
                return out;
            }
            evaluateInput(identity,
                          equation->second.sources, "",
                          out, {{}}, &bindings);
            mergePlace(out, equation->second.placePaths,
                       std::vector<std::string>{});
            for (const std::string& key :
                 equation->second.sourceLocalKeys) {
                mergeInto(out,
                          evalLocalAt(identity, key,
                                      bindings, depth,
                                      visiting, chain));
            }
            for (const StoreForward& forward :
                 equation->second.forwards) {
                EvaluatedStore add;
                evalForward(forward, add, bindings,
                            identity, depth, visiting,
                            chain);
                mergeInto(out, add);
            }
            return out;
        };
        for (const auto& [identity, record] :
             storeEffectEquations) {
            for (const auto& [key, sources] :
                 record.localSources) {
                EvaluatedStore add;
                evaluateInput(identity, sources, "", add);
                if (const auto places =
                        record.localPlacePaths.find(key);
                    places !=
                    record.localPlacePaths.end()) {
                    mergePlace(add, places->second,
                               std::vector<std::string>{});
                }
                mergeInto(evaluatedLocals[identity][key], add);
            }
            for (const auto& [key, sourceKeys] :
                 record.localSourceKeys) {
                for (const std::string& sourceKey : sourceKeys) {
                    mergeInto(
                        evaluatedLocals[identity][key],
                        evaluatedLocals[identity][sourceKey]);
                }
            }
            for (const auto& [key, forwards] :
                 record.localForwards) {
                for (const StoreForward& forward : forwards) {
                    EvaluatedStore add;
                    evalForward(
                        forward, add,
                        declarationBindings(identity).first,
                        identity, 0, {}, false);
                    mergeInto(evaluatedLocals[identity][key],
                              add);
                }
            }
            for (const auto& [place, equation] :
                 record.effects) {
                EvaluatedStore add;
                evaluateInput(identity, equation.sources, "",
                              add);
                mergePlace(add, equation.placePaths,
                           std::vector<std::string>{});
                for (const std::string& key :
                     equation.sourceLocalKeys) {
                    mergeInto(
                        add, evaluatedLocals[identity][key]);
                }
                for (const StoreForward& forward :
                     equation.forwards) {
                    evalForward(
                        forward, add,
                        declarationBindings(identity).first,
                        identity, 0, {}, false);
                }
                mergeInto(evaluatedEffects[identity][place],
                          add);
            }
        }
        if (!changed) {
            // Per-call store-effect specialization: a generic
            // body forwarding to bound dispatch (`t.arm()`,
            // `t.put(f)`) carries the conservative generic
            // effect above; at a concrete instantiation the
            // admitted implementation is known, so re-evaluate
            // the callee's store equations with the call's type
            // bindings and write the exact effect onto the
            // per-call signature ownership adoption reads. An
            // owned implementation then guards nothing, a
            // self-storing one guards its sibling path exactly
            // (integrasi42 audit2).
            for (const auto& [call, instantiation] :
                 analysisResult.callInstantiations) {
                const Expr* callee = call->callee.get();
                const FunctionSignature* base =
                    lookupCallableSignature(callee);
                if (!base || base->typeParams.empty()) {
                    continue;
                }
                const auto record =
                    storeEffectEquations.find(base->identity);
                if (record == storeEffectEquations.end()) {
                    continue;
                }
                const auto bindings = buildTypeBindings(
                    base->typeParams, instantiation.typeArgs);
                if (bindings.size() != base->typeParams.size()) {
                    continue;
                }
                std::map<size_t, FunctionSignature::StoreEffect>
                    specialized;
                bool proven = true;
                for (const auto& [place, equation] :
                     record->second.effects) {
                    (void)equation;
                    EvaluatedStore out = evalEffectAt(
                        base->identity, place, bindings, 0,
                        {}, true);
                    if (!out.localPaths.empty()) {
                        proven = false;
                    }
                    FunctionSignature::StoreEffect effect;
                    effect.sources = out.sources;
                    effect.sourcePaths = out.sourcePaths;
                    effect.selfPaths = out.selfPaths;
                    effect.staticClaims = out.staticClaims;
                    effect.placePaths = out.placePaths;
                    specialized[place] = std::move(effect);
                    proven = proven && out.proven && !out.unknown;
                }
                auto& slot =
                    analysisResult.callFunctionSignatures[callee];
                if (slot.identity.empty()) {
                    slot = *base;
                }
                slot.storeEffects = std::move(specialized);
                slot.storeEffectsProven = proven;
            specializedStoreCallees.insert(callee);
            }
            break;
        }
    }
    // A local container whose stored closure borrows a
    // place of that same local is self-referential: spell
    // it as self-paths of the local, so returning it (or
    // storing it onward) guards those paths of the
    // receiving place. A borrow of any other local stays
    // named and escapes at the frame boundary below.
    for (auto& [identity, locals] : evaluatedLocals) {
        (void)identity;
        for (auto& [key, local] : locals) {
            const auto own = local.localPaths.find(key);
            if (own != local.localPaths.end()) {
                local.selfPaths.insert(own->second.begin(),
                                       own->second.end());
                local.localPaths.erase(own);
            }
        }
    }
    // A stored closure borrowing a local owner through a
    // parameter place escapes its owner: the caller could
    // call it after that local is gone.
    for (const auto& [identity, record] :
         storeEffectEquations) {
        for (const auto& [place, equation] : record.effects) {
            const auto& evaluated =
                evaluatedEffects[identity][place];
            if (!evaluated.localPaths.empty()) {
                reportError(
                    equation.node,
                    "This closure cannot be stored through a "
                    "parameter: it captures a borrowed value "
                    "whose owner is a local that will be gone "
                    "when it is called. Hint: capture the "
                    "owning value with `move` instead of a "
                    "view of it, or derive the closure from "
                    "one of this function's parameters.",
                    "CAT0202");
            }
        }
    }
    // A returned local container carries whatever was
    // stored into it, including through a forwarding
    // helper declared later: union its evaluated sources
    // into the return equation before evaluation.
    for (auto& [identity, equation] : viewReturnEquations) {
        const auto record = storeEffectEquations.find(identity);
        if (record == storeEffectEquations.end() ||
            equation.sources.unknown) {
            continue;
        }
        for (const std::string& key :
             record->second.returnedLocalKeys) {
            const EvaluatedStore& local =
                evaluatedLocals[identity][key];
            ViewSourceExpr stored;
            stored.params = local.sources;
            stored.paramPaths = local.sourcePaths;
            stored.selfPaths = local.selfPaths;
            stored.localPaths = local.localPaths;
            stored.staticClaims = local.staticClaims;
            stored.unknown = local.unknown;
            equation.sources = unionViewSources(
                std::move(equation.sources), stored);
        }
        if (equation.sources.unknown) {
            const FunctionSignature* declaration =
                findSignatureByIdentity(identity);
            if (declaration &&
                typeContainsFnNominal(declaration->returnType)) {
                reportError(
                    equation.node,
                    "This closure escapes its owner: it holds a view of a source the compiler cannot prove which parameter it borrows from, so its owner could be gone when it is called. Hint: capture the owning value itself with `move`, or derive the closure from one of this function's parameters.",
                    "CAT0202");
            }
        }
    }
    // Attach the evaluated store effects to every recorded
    // copy of each local declaration signature. A local
    // declaration with no recorded effect is proven to
    // store nothing through its parameters.
    {
        const auto attachEffects =
            [&](FunctionSignature& signature) {
                if (signature.identity.empty() ||
                    !storeEffectEquations.contains(
                        signature.identity)) {
                    return;
                }
                signature.storeEffects.clear();
                signature.storeEffectsProven = true;
                for (const auto& [place, evaluated] :
                     evaluatedEffects[signature.identity]) {
                    FunctionSignature::StoreEffect effect;
                    effect.sources = evaluated.sources;
                    effect.sourcePaths =
                        evaluated.sourcePaths;
                    effect.selfPaths = evaluated.selfPaths;
                    effect.staticClaims =
                        evaluated.staticClaims;
                    effect.placePaths = evaluated.placePaths;
                    signature.storeEffects[place] =
                        std::move(effect);
                    signature.storeEffectsProven =
                        signature.storeEffectsProven &&
                        evaluated.proven && !evaluated.unknown &&
                        evaluated.localPaths.empty();
                }
            };
        for (auto& [fn, signature] :
             analysisResult.functionSignatures) {
            (void)fn;
            attachEffects(signature);
        }
        for (auto& [name, signature] :
             analysisResult.functionsByName) {
            (void)name;
            attachEffects(signature);
        }
        for (auto& [callee, method] :
             analysisResult.callMethodSignatures) {
            (void)callee;
            attachEffects(method.function);
        }
        for (auto& [expr, signature] :
             analysisResult.callOperatorSignatures) {
            (void)expr;
            attachEffects(signature);
        }
        for (auto& [callee, signature] :
             analysisResult.callFunctionSignatures) {
            if (specializedStoreCallees.contains(callee)) {
                continue;
            }
            attachEffects(signature);
        }
    }
    // Evaluate each equation at its own declaration: type
    // parameters stay generic, so a bound dispatch inside
    // keeps the complete conservative set (the definition
    // must hold for every admitted implementation), while
    // a concrete forward (`grab[Holder]`) resolves the one
    // implementation and narrows exactly. Recursion is the
    // evaluator's least fixpoint: only parameters some base
    // return reaches enter the may-set.
    for (const auto& [identity, equation] : viewReturnEquations) {
        if (!equation.seen || equation.sources.unknown) {
            continue;
        }
        const FunctionSignature* declaration =
            findSignatureByIdentity(identity);
        std::unordered_map<std::string, ResolvedType> bindings;
        std::vector<BoundInfo> assumedBounds;
        if (declaration) {
            for (const auto& param : declaration->typeParams) {
                ResolvedType generic;
                generic.name = param;
                generic.category = TypeCategory::Owned;
                generic.isGeneric = true;
                bindings[param] = generic;
            }
            assumedBounds = declaration->bounds;
        }
        bool stable = true;
        const auto evaluated = evaluateViewSourceEquation(
            equation.sources, bindings, assumedBounds, {}, &stable);
        if (!stable) {
            // Backstop cap: keep the conservative summary
            // rather than claiming exactness or an escape.
            continue;
        }
        if (!evaluated.has_value()) {
            // A selected call input is unproven: the returned
            // carrier may borrow a local owner forwarded
            // through the callee, which escapes here. A
            // pending temporary-borrow check at the same
            // return reports the precise temporary message
            // after specialization, so do not duplicate it.
            const bool pendingHere = std::any_of(
                pendingTemporaryBorrows.begin(),
                pendingTemporaryBorrows.end(),
                [&](const PendingTemporaryBorrow& pending) {
                    return pending.suppressNode == equation.node ||
                        pending.node == equation.node;
                });
            if (!pendingHere && declaration &&
                typeContainsFnNominal(declaration->returnType)) {
                reportError(
                    equation.node,
                    "This closure escapes its owner: it holds a view of a source the compiler cannot prove which parameter it borrows from, so its owner could be gone when it is called. Hint: capture the owning value itself with `move`, or derive the closure from one of this function's parameters.",
                    "CAT0202");
            } else if (!pendingHere && declaration &&
                       typeCarriesBorrow(
                           declaration->returnType)) {
                reportError(
                    equation.node,
                    "Returned ref value must come from one of the function's ref parameters. Hint: return a view derived from a ref parameter, or return an owned `String` copy (`view.to_string()`) instead.",
                    "CAT0114");
            }
            if (declaration &&
                !typeCarriesBorrow(declaration->returnType) &&
                !typeContainsFnNominal(declaration->returnType)) {
                // A may-carry return (`Set[T]`, `Maybe[T]`)
                // whose equation is unproven keeps no summary:
                // the conservative signature derivation would
                // guard every generic input at the call site,
                // rejecting owned instantiations whose result
                // borrows nothing (`collect("a".to_string(),
                // ...)`), while a carrier instantiation is
                // already guarded by the caller's candidate
                // set (and container storage of a carrier is
                // rejected at the instantiation). A proven
                // equation still narrows exactly above.
                const auto clearCopy = [&](FunctionSignature& signature) {
                    if (signature.identity == identity) {
                        signature.viewReturnSourceParams.clear();
                        signature.viewReturnSourceProven = false;
                        signature.viewReturnSourceParam.reset();
                        signature.viewReturnSourceExpr.reset();
                        signature.viewReturnStaticClaims.clear();
                        signature.viewReturnSourcePaths.clear();
                        signature.viewReturnSelfPaths.clear();
                    }
                };
                for (auto& [fn, signature] :
                     analysisResult.functionSignatures) {
                    (void)fn;
                    clearCopy(signature);
                }
                for (auto& [name, signature] :
                     analysisResult.functionsByName) {
                    (void)name;
                    clearCopy(signature);
                }
                for (auto& [callee, method] :
                     analysisResult.callMethodSignatures) {
                    (void)callee;
                    clearCopy(method.function);
                }
                for (auto& [expr, signature] :
                     analysisResult.callOperatorSignatures) {
                    (void)expr;
                    clearCopy(signature);
                }
                for (auto& [callee, signature] :
                     analysisResult.callFunctionSignatures) {
                    (void)callee;
                    clearCopy(signature);
                }
            }
            continue;
        }
        // Self-referential return paths, plus local-owner
        // paths naming the returned local itself. A borrow
        // of any other local escapes its owner at return.
        std::set<std::vector<std::string>> returnSelfPaths =
            evaluated->selfPaths;
        bool localEscape = false;
        for (const auto& [key, paths] :
             evaluated->localPaths) {
            const auto record =
                storeEffectEquations.find(identity);
            const bool returnedLocal =
                record != storeEffectEquations.end() &&
                std::find(record->second.returnedLocalKeys
                              .begin(),
                          record->second.returnedLocalKeys
                              .end(),
                          key) !=
                    record->second.returnedLocalKeys.end();
            if (returnedLocal) {
                returnSelfPaths.insert(paths.begin(),
                                       paths.end());
            } else {
                localEscape = true;
            }
        }
        if (localEscape) {
            if (declaration &&
                typeContainsFnNominal(
                    declaration->returnType)) {
                reportError(
                    equation.node,
                    "This closure escapes its owner: it holds a view of a local value that will be gone when it is called. Hint: capture the owning value itself with `move`, or derive the closure from one of this function's parameters.",
                    "CAT0202");
            } else if (declaration &&
                       typeCarriesBorrow(
                           declaration->returnType)) {
                reportError(
                    equation.node,
                    "Returned ref value must come from one of the function's ref parameters. Hint: return a view derived from a ref parameter, or return an owned `String` copy (`view.to_string()`) instead.",
                    "CAT0114");
            }
            continue;
        }
        const auto refineCopy = [&](FunctionSignature& signature) {
            if (signature.identity == identity) {
                signature.setViewReturnSources(
                    evaluated->sources, true);
                signature.viewReturnStaticClaims =
                    evaluated->staticClaims;
                signature.viewReturnSourcePaths =
                    evaluated->paramPaths;
                signature.viewReturnSelfPaths =
                    returnSelfPaths;
            }
        };
        for (auto& [fn, signature] :
             analysisResult.functionSignatures) {
            (void)fn;
            refineCopy(signature);
        }
        for (auto& [name, signature] :
             analysisResult.functionsByName) {
            (void)name;
            refineCopy(signature);
        }
        // Method/operator signatures recorded during analysis
        // carry the conservative set; ownership and MIR read
        // those copies, so refine them too.
        for (auto& [callee, method] :
             analysisResult.callMethodSignatures) {
            (void)callee;
            refineCopy(method.function);
        }
        for (auto& [expr, signature] :
             analysisResult.callOperatorSignatures) {
            (void)expr;
            refineCopy(signature);
        }
        for (auto& [callee, signature] :
             analysisResult.callFunctionSignatures) {
            (void)callee;
            refineCopy(signature);
        }
    }
}

void SemanticAnalyzer::specializeCallReturnSources() {
    // Re-evaluate a carrier return equation at one call's
    // instantiation. The result is a complete may-set for
    // that instantiation: dispatch to a concrete receiver
    // resolves the one admitted implementation (overlap
    // rule) and evaluates its equation, so a parameter no
    // resolved implementation returns drops out and its
    // owner may be mutated while the carrier lives. Any
    // unresolved dispatch keeps its complete conservative
    // set inside the evaluation, so the specialized set is
    // never narrower than the proof.
    const auto specialize =
        [this](const FunctionSignature& base,
               const std::unordered_map<std::string, ResolvedType>&
                   bindings,
               const std::vector<BoundInfo>& enclosingBounds = {})
        -> std::optional<ViewSourceEvaluation> {
        if (!base.viewReturnSourceExpr.has_value() ||
            !typeMayCarryFnProvenance(base.returnType)) {
            return std::nullopt;
        }
        std::vector<BoundInfo> assumedBounds = enclosingBounds;
        assumedBounds.insert(assumedBounds.end(),
                             base.enclosingBounds.begin(),
                             base.enclosingBounds.end());
        for (BoundInfo bound : base.bounds) {
            const auto actual = bindings.find(bound.param);
            if (actual != bindings.end()) {
                if (!actual->second.isGeneric) {
                    continue;
                }
                bound.param = actual->second.name;
            }
            for (auto& arg : bound.contractArgs) {
                arg = substituteType(arg, bindings);
            }
            assumedBounds.push_back(std::move(bound));
        }
        bool stable = true;
        auto evaluated = evaluateViewSourceEquation(
            *base.viewReturnSourceExpr, bindings, assumedBounds,
            base.viewReturnCalleeEquations, &stable);
        if (!stable) {
            return std::nullopt;
        }
        return evaluated;
    };
    const auto receiverBindings =
        [this](const FunctionSignature& signature,
               const ResolvedType& actualReceiver)
        -> std::optional<
            std::unordered_map<std::string, ResolvedType>> {
        const FunctionSignature* declaration =
            findSignatureByIdentity(signature.identity);
        const std::optional<ResolvedType> pattern =
            declaration && declaration->receiverType.has_value()
                ? declaration->receiverType
                : signature.receiverType;
        if (!pattern.has_value()) {
            return std::nullopt;
        }
        std::unordered_map<std::string, ResolvedType> bound;
        const std::function<bool(const ResolvedType&,
                                 const ResolvedType&)>
            match = [&](const ResolvedType& pat,
                        const ResolvedType& act) -> bool {
            if (pat.isGeneric) {
                const auto it = bound.find(pat.name);
                if (it == bound.end()) {
                    ResolvedType value = act;
                    // `Str`'s `ref` is intrinsic, not a borrow
                    // wrapper: bind `T = Str` exactly, as
                    // generic call inference does, or the
                    // specialized signature carries an owned
                    // `Str` no real argument matches.
                    if (!(value.name == "Str" &&
                          value.viewKind == "ref")) {
                        value.viewKind.clear();
                        value.viewScope.clear();
                    }
                    bound[pat.name] = value;
                    return true;
                }
                return sameType(it->second, act);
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
        ResolvedType actual = actualReceiver;
        if (!(actual.name == "Str" && actual.viewKind == "ref")) {
            actual.viewKind.clear();
            actual.viewScope.clear();
        }
        if (!match(*pattern, actual)) {
            return std::nullopt;
        }
        for (const auto& param : signature.typeParams) {
            if (!bound.contains(param)) {
                return std::nullopt;
            }
        }
        return bound;
    };

    // Generic free-function (and qualified) calls: the
    // recorded instantiation names the type arguments.
    for (const auto& [call, instantiation] :
         analysisResult.callInstantiations) {
        const Expr* callee = call->callee.get();
        const FunctionSignature* base =
            lookupCallableSignature(callee);
        if (!base || base->typeParams.empty()) {
            continue;
        }
        const FunctionSignature baseCopy = *base;
        const auto bindings = buildTypeBindings(
            baseCopy.typeParams, instantiation.typeArgs);
        if (bindings.size() != baseCopy.typeParams.size()) {
            continue;
        }
        if (const auto evaluated = specialize(
                baseCopy, bindings, instantiation.enclosingBounds)) {
            FunctionSignature specialized = baseCopy;
            specialized.setViewReturnSources(
                evaluated->sources, true);
            specialized.viewReturnStaticClaims =
                evaluated->staticClaims;
            specialized.viewReturnSourcePaths =
                evaluated->paramPaths;
            specialized.viewReturnSelfPaths =
                evaluated->selfPaths;
            // Keep the per-call store-effect
            // specialization refine already wrote.
            const auto existing =
                analysisResult.callFunctionSignatures.find(
                    callee);
            if (existing !=
                analysisResult.callFunctionSignatures.end()) {
                specialized.storeEffects =
                    existing->second.storeEffects;
                specialized.storeEffectsProven =
                    existing->second.storeEffectsProven;
            }
            analysisResult.callFunctionSignatures[callee] =
                std::move(specialized);
        }
    }
    // Recorded concrete calls to an imported declaration
    // whose equation forwards to a dispatch this module
    // can resolve: evaluate with no type bindings.
    for (auto& [callee, signature] :
         analysisResult.callFunctionSignatures) {
        (void)callee;
        if (!signature.typeParams.empty()) {
            continue; // generic loop above owns these
        }
        if (const auto evaluated = specialize(signature, {})) {
            signature.setViewReturnSources(
                evaluated->sources, true);
            signature.viewReturnStaticClaims =
                evaluated->staticClaims;
            signature.viewReturnSourcePaths =
                evaluated->paramPaths;
            signature.viewReturnSelfPaths =
                evaluated->selfPaths;
        }
    }
    // Implementation methods (`Box[Holder].view`, and a
    // concrete imported method forwarding to a dispatch):
    // the recorded receiver type names the instantiation.
    for (auto& [callee, method] :
         analysisResult.callMethodSignatures) {
        (void)callee;
        if (!method.function.viewReturnSourceExpr.has_value()) {
            continue;
        }
        std::unordered_map<std::string, ResolvedType> bindings;
        if (!method.function.typeParams.empty()) {
            const auto derived = receiverBindings(
                method.function, method.receiverType);
            if (!derived.has_value()) {
                continue;
            }
            bindings = *derived;
        }
        if (const auto evaluated =
                specialize(method.function, bindings)) {
            method.function.setViewReturnSources(
                evaluated->sources, true);
            method.function.viewReturnStaticClaims =
                evaluated->staticClaims;
            method.function.viewReturnSourcePaths =
                evaluated->paramPaths;
            method.function.viewReturnSelfPaths =
                evaluated->selfPaths;
        }
    }
    // Implementation operators (`box + other`).
    for (auto& [expr, signature] :
         analysisResult.callOperatorSignatures) {
        if (!signature.viewReturnSourceExpr.has_value()) {
            continue;
        }
        std::unordered_map<std::string, ResolvedType> bindings;
        if (!signature.typeParams.empty()) {
            const auto* binary =
                dynamic_cast<const BinaryExpr*>(expr);
            const ResolvedType* leftType =
                binary ? lookupExprType(binary->left.get()) : nullptr;
            if (!leftType) {
                continue;
            }
            const auto derived =
                receiverBindings(signature, *leftType);
            if (!derived.has_value()) {
                continue;
            }
            bindings = *derived;
        }
        if (const auto evaluated =
                specialize(signature, bindings)) {
            signature.setViewReturnSources(
                evaluated->sources, true);
            signature.viewReturnStaticClaims =
                evaluated->staticClaims;
            signature.viewReturnSourcePaths =
                evaluated->paramPaths;
            signature.viewReturnSelfPaths =
                evaluated->selfPaths;
        }
    }
}

} // namespace claw::frontend
