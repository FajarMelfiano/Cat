#include "claw_ownership/ownership_claim_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cstdint>

namespace claw::frontend {

using namespace ownership_detail;

namespace ownership_detail {

// True when merging a loop body changed an entry that
// existed before the loop. Only those entries can make a
// second iteration read a different summary than the
// first: a body-local binding is redefined by its own
// declaration every iteration, and reading it before that
// declaration is not a legal program. The loop two-pass
// below therefore re-runs only on a baseline change --
// unconditional re-running made nested loops exponential
// (2^depth; depth 24 hung `claw check`). Only keys the
// merge actually touched can have changed, so the test
// reads those instead of scanning every baseline entry
// at every nesting level.
bool claimEnvBaselineChanged(
    const ClaimEnv& before, const ClaimEnv& after,
    const std::vector<size_t>& changedValues,
    const std::vector<size_t>& changedViews) {
    for (const size_t slot : changedValues) {
        const auto* beforeValue = before.values.findSlot(slot);
        if (!beforeValue) {
            continue;
        }
        const auto* afterValue = after.values.findSlot(slot);
        if (!afterValue || *afterValue != *beforeValue) {
            return true;
        }
    }
    for (const size_t slot : changedViews) {
        const auto* beforeValue = before.views.findSlot(slot);
        if (!beforeValue) {
            continue;
        }
        const auto* afterValue = after.views.findSlot(slot);
        if (!afterValue || *afterValue != *beforeValue) {
            return true;
        }
    }
    return false;
}

// Merge a fork into its parent by trie union (see
// PersistentEnvMap::unionFrom), returning the slots
// whose parent entry changed in values/views when
// the caller reads them (the loop two-pass test;
// other callers ignore the result, and a slot the
// merge left unchanged cannot flip that test: the
// parent entry then still equals its pre-loop value,
// as the parent is not mutated while a fork is
// alive -- every fork here is created from the
// parent, filled by one recursive block walk, and
// merged straight back).
std::pair<std::vector<size_t>, std::vector<size_t>>
mergeEnvInto(ClaimEnv& target, const ClaimEnv& source,
             bool needChanged) {
    std::pair<std::vector<size_t>, std::vector<size_t>>
        changed;
    // One case the union's equality guard would
    // flatten: a values slot the fork touched and
    // left unknown (nullopt) over a parent entry
    // that is also unknown. The old per-slot merge
    // still rewrote it to an empty summary flagged
    // unknown, which downstream reads differently
    // from a plain unknown entry, so collect those
    // slots before the union (a slot the parent does
    // not hold at all just adopts the unknown entry,
    // as before) and apply the rewrite after it.
    std::vector<size_t> unknownTouched;
    for (const size_t slot : source.values.dirtySlots()) {
        const auto* value = source.values.findSlot(slot);
        const auto* existing =
            target.values.findSlot(slot);
        if (value && existing && !value->has_value() &&
            !existing->has_value()) {
            unknownTouched.push_back(slot);
        }
    }
    changed.first = target.values.unionFrom(
        source.values,
        [](const std::optional<Summary>& existing,
           const std::optional<Summary>& value) {
            if (!existing.has_value() ||
                !value.has_value()) {
                // One side unknown: keep the other
                // side's proven claims under the
                // unknown flag instead of erasing them.
                Summary kept = existing.has_value()
                    ? *existing
                    : (value.has_value() ? *value
                                         : Summary{});
                kept.unknown = true;
                return std::optional<Summary>(
                    std::move(kept));
            }
            Summary merged = *existing;
            unionClaimSummary(merged, *value);
            return std::optional<Summary>(
                std::move(merged));
        },
        needChanged);
    for (const size_t slot : unknownTouched) {
        Summary kept;
        kept.unknown = true;
        target.values.setSlot(
            slot,
            std::optional<Summary>(std::move(kept)));
        if (needChanged &&
            std::find(changed.first.begin(),
                      changed.first.end(),
                      slot) == changed.first.end()) {
            changed.first.push_back(slot);
        }
    }
    changed.second = target.views.unionFrom(
        source.views,
        [](const std::optional<std::set<std::string>>&
               existing,
           const std::optional<std::set<std::string>>&
               value) {
            if (!existing.has_value() ||
                !value.has_value()) {
                return std::optional<
                    std::set<std::string>>(std::nullopt);
            }
            std::set<std::string> merged = *existing;
            merged.insert(value->begin(), value->end());
            return std::optional<std::set<std::string>>(
                std::move(merged));
        },
        needChanged);
    target.aliases.unionFrom(
        source.aliases,
        [](const std::set<
               std::pair<std::string, std::string>>&
               existing,
           const std::set<
               std::pair<std::string, std::string>>&
               places) {
            std::set<std::pair<std::string, std::string>>
                merged = existing;
            merged.insert(places.begin(), places.end());
            return merged;
        },
        false);
    return changed;
}

const Expr* claimBranchTail(const BlockStmt* block) {
    if (!block || block->statements.empty()) {
        return nullptr;
    }
    const auto* stmt =
        dynamic_cast<const ExprStmt*>(block->statements.back().get());
    return stmt ? stmt->expr.get() : nullptr;
}

ResolvedType stripClaimView(ResolvedType type) {
    if (!(type.name == "Str" && type.viewKind == "ref")) {
        type.viewKind.clear();
        type.viewScope.clear();
    }
    if (type.category == TypeCategory::View) {
        type.category = TypeCategory::Owned;
    }
    return type;
}

// Match a declaration pattern against an actual type,
// binding generic parameters. View wrappers on the
// actual are stripped unless the pattern is itself a
// view of a generic (`ref T` binds the referent).
bool matchClaimPattern(
    const ResolvedType& pattern, const ResolvedType& actual,
    std::unordered_map<std::string, ResolvedType>& bindings) {
    if (pattern.isGeneric) {
        const ResolvedType value = stripClaimView(actual);
        const auto found = bindings.find(pattern.name);
        if (found == bindings.end()) {
            bindings[pattern.name] = value;
            return true;
        }
        return sameType(found->second, value);
    }
    const ResolvedType patternBase = stripClaimView(pattern);
    const ResolvedType actualBase = stripClaimView(actual);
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
    if (patternBase.params.size() != actualBase.params.size()) {
        return false;
    }
    bool matched = true;
    for (size_t i = 0; i < patternBase.params.size(); ++i) {
        matched = matchClaimPattern(patternBase.params[i],
                                    actualBase.params[i],
                                    bindings) &&
            matched;
    }
    return matched;
}

// Keep only the claims at one call depth (a dispatch
// term selected at a single depth), rebasing a
// wildcard parameter dependency to that depth.
Summary filterClaimDepth(const Summary& source, size_t depth) {
    Summary result;
    result.unknown = source.unknown;
    for (const auto& [path, byDepth] : source.claims) {
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            result.claims[path][depth] = found->second;
        }
    }
    for (const auto& [path, byDepth] : source.paramDeps) {
        std::set<Summary::ClaimDep> deps;
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (const auto found = byDepth.find(0);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (!deps.empty()) {
            result.paramDeps[path][depth] = deps;
        }
    }
    for (const auto& [path, byDepth] : source.callDeps) {
        std::set<Summary::ClaimDep> deps;
        if (const auto found = byDepth.find(depth);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (const auto found = byDepth.find(0);
            found != byDepth.end()) {
            deps.insert(found->second.begin(), found->second.end());
        }
        if (!deps.empty()) {
            result.callDeps[path][depth] = deps;
        }
    }
    for (auto term : source.dispatches) {
        if (term.onlyDepth == 0 || term.onlyDepth == depth) {
            term.onlyDepth = depth;
            result.dispatches.push_back(std::move(term));
        }
    }
    return result;
}

// The claim event of calling a value with summary
// `applied` once at `depth` with `callArgs`: its
// depth-`depth` claims and parameter dependencies, plus
// its call dependencies composed with the actual
// arguments. This is what a dispatch term with
// `callArgs` contributes once resolved to the admitted
// implementation's returned-value summary.
Summary composeDispatchCallEvent(
    const Summary& applied, size_t depth,
    const std::vector<Summary>& callArgs) {
    Summary result;
    result.unknown = applied.unknown;
    if (const auto pathIt = applied.claims.find("");
        pathIt != applied.claims.end()) {
        for (const size_t claimDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(claimDepth);
                found != pathIt->second.end()) {
                result.claims[""][depth].insert(
                    found->second.begin(), found->second.end());
            }
        }
    }
    if (const auto pathIt = applied.paramDeps.find("");
        pathIt != applied.paramDeps.end()) {
        for (const size_t depDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(depDepth);
                found != pathIt->second.end()) {
                result.paramDeps[""][depth].insert(
                    found->second.begin(), found->second.end());
            }
        }
    }
    if (const auto pathIt = applied.callDeps.find("");
        pathIt != applied.callDeps.end()) {
        std::set<Summary::ClaimDep> deps;
        for (const size_t depDepth : {size_t{0}, depth}) {
            if (const auto found =
                    pathIt->second.find(depDepth);
                found != pathIt->second.end()) {
                deps.insert(found->second.begin(),
                            found->second.end());
            }
        }
        if (!deps.empty()) {
            const Summary composed =
                applyClaimCallDeps(deps, callArgs);
            if (composed.unknown) {
                result.unknown = true;
            }
            // applyClaimCallDeps reports the event at
            // depth 1; this call sits at `depth`.
            if (const auto composedIt =
                    composed.claims.find("");
                composedIt != composed.claims.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.claims[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            if (const auto composedIt =
                    composed.paramDeps.find("");
                composedIt != composed.paramDeps.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.paramDeps[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            if (const auto composedIt =
                    composed.callDeps.find("");
                composedIt != composed.callDeps.end()) {
                if (const auto found =
                        composedIt->second.find(1);
                    found != composedIt->second.end()) {
                    result.callDeps[""][depth].insert(
                        found->second.begin(),
                        found->second.end());
                }
            }
            for (auto term : composed.dispatches) {
                if (term.onlyDepth == 1) {
                    term.onlyDepth = depth;
                    term.depthDelta +=
                        static_cast<int>(depth) - 1;
                }
                result.dispatches.push_back(
                    std::move(term));
            }
        }
    }
    for (auto term : applied.dispatches) {
        if (!term.path.empty() ||
            !term.resultPath.empty()) {
            continue;
        }
        if (term.onlyDepth == 0 ||
            term.onlyDepth == depth) {
            term.onlyDepth = depth;
            if (!term.callArgs.has_value()) {
                term.callArgs = callArgs;
            }
            result.dispatches.push_back(std::move(term));
        }
    }
    return result;
}

std::set<std::string> rootsAtClaimDepth(const Summary& summary,
                                        size_t depth) {
    std::set<std::string> roots;
    if (const auto pathIt = summary.claims.find("");
        pathIt != summary.claims.end()) {
        if (const auto depthIt = pathIt->second.find(depth);
            depthIt != pathIt->second.end()) {
            roots = depthIt->second;
        }
    }
    return roots;
}

} // namespace ownership_detail


std::unordered_map<std::string, ResolvedType>
OwnershipChecker::claimCallTypeBindings(
    const CallExpr* call, const FunctionSignature* sig,
    const std::optional<MethodSignature>& methodSignature) const {
    std::unordered_map<std::string, ResolvedType> bindings;
    if (!call || !sig || sig->typeParams.empty()) {
        return bindings;
    }
    if (methodSignature.has_value() &&
        sig->receiverType.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            matchClaimPattern(*sig->receiverType,
                              typeOfExpr(member->object.get()),
                              bindings);
        }
    }
    for (size_t i = 0; i < sig->paramTypes.size() &&
                       i < call->args.size();
         ++i) {
        matchClaimPattern(sig->paramTypes[i],
                          typeOfExpr(call->args[i].get()), bindings);
    }
    // A return-only parameter binds from the
    // instantiated return type sema proved at this
    // call (`make[Bag]()` returns `Bag`, so the
    // bound `T.default()` inside names Bag's
    // implementation; integrasi45 audit). Inside a
    // generic caller the return type is still the
    // parameter itself, so the term stays symbolic
    // rather than guessed.
    matchClaimPattern(sig->returnType, typeOfExpr(call),
                      bindings);
    return bindings;
}

// Resolve bound-dispatch terms to the one admitted
// implementation's summary. The overlap rule admits at
// most one implementation per receiver and contract;
// sema already proved the bound at the call site, so a
// unique signature whose contract and receiver pattern
// match is that implementation. Anything else with a
// concrete receiver is unproven and poisons.
Summary OwnershipChecker::resolveClaimDispatches(
    Summary summary, int depth) const {
    if (summary.dispatches.empty()) {
        return summary;
    }
    if (depth > 16 || !semantic) {
        Summary preserved = summary;
        preserved.unknown = true;
        return preserved;
    }
    Summary result;
    result.unknown = summary.unknown;
    result.claims = summary.claims;
    result.paramDeps = summary.paramDeps;
    result.callDeps = summary.callDeps;
    // Substitute first, then drop duplicate terms:
    // resolving one term and unioning its result is
    // idempotent, so a duplicate contributes nothing
    // the first copy did not. Without this a derived
    // implementation over a branching shape
    // (`Pair[T] { a: T, b: T }` deriving Show)
    // synthesizes two identical field terms per
    // nesting level and resolution expands 2^depth
    // terms -- depth 32 timed out the robustness
    // suite in both CI builds (integrasi44), while
    // the distinct terms are one per level. Summary
    // union already deduplicates dispatch terms;
    // the synthesized terms below bypassed it.
    std::vector<Summary::DispatchTerm> terms;
    for (auto term : summary.dispatches) {
        term.receiverType =
            substituteType(term.receiverType, claimTypeBindings);
        for (ResolvedType& arg : term.contractArgs) {
            arg = substituteType(arg, claimTypeBindings);
        }
        for (Summary& input : term.inputs) {
            input = substituteClaimSummaryTypes(
                std::move(input), claimTypeBindings);
        }
        if (std::find(terms.begin(), terms.end(), term) ==
            terms.end()) {
            terms.push_back(std::move(term));
        }
    }
    for (auto& termRef : terms) {
        auto term = std::move(termRef);
        if (term.receiverType.isGeneric ||
            term.receiverType.isUnknown()) {
            result.dispatches.push_back(std::move(term));
            continue;
        }
        const ResolvedType receiver =
            stripClaimView(term.receiverType);
        const std::string suffix = "." + term.methodName;
        std::map<std::string,
                 std::pair<const FunctionSignature*,
                           std::unordered_map<std::string,
                                              ResolvedType>>>
            matches;
        for (const auto& [key, signature] :
             semantic->result().functionsByName) {
            if (signature.identity.empty() ||
                key.size() <= suffix.size() ||
                key.compare(key.size() - suffix.size(),
                            suffix.size(), suffix) != 0) {
                continue;
            }
            // A `Default` implementation has no self
            // parameter, so its signature carries no
            // receiver type; the implementing type is
            // its return type (`fn default() -> Bag`).
            // Matching on the receiver alone left every
            // synthesized Default dispatch unproven
            // (integrasi45 audit).
            const ResolvedType* pattern =
                signature.receiverType.has_value()
                    ? &*signature.receiverType
                    : term.contractName == "Default"
                          ? &signature.returnType
                          : nullptr;
            if (!pattern) {
                continue;
            }
            const bool sameContract =
                !term.contractIdentity.empty() &&
                        !signature.contractIdentity.empty()
                    ? term.contractIdentity ==
                          signature.contractIdentity
                    : term.contractName == signature.contractName;
            if (!sameContract) {
                continue;
            }
            std::unordered_map<std::string, ResolvedType> bound;
            if (!matchClaimPattern(*pattern, receiver,
                                   bound)) {
                continue;
            }
            matches.emplace(signature.identity,
                            std::make_pair(&signature, bound));
        }
        if (matches.empty() && term.effect) {
            // A derived or builtin implementation has
            // no declaration whose summary could travel:
            // `@derive(Show)` on a shape runs each
            // field's Show, a container Show runs the
            // element Show, and a scalar/text Show,
            // Hash, or Equal claims nothing. Synthesize
            // the field/element dispatch terms the
            // generated implementation performs, or the
            // claim inside a field implementation is
            // lost (integrasi44 audit: derived
            // `outer.show()` beside a live handle
            // panicked `already taken`).
            Summary synth;
            bool synthesized = false;
            const auto addTerm = [&](
                const std::string& contractName,
                const std::string& contractIdentity,
                const std::string& methodName,
                const ResolvedType& receiverType,
                std::vector<Summary> inputs) {
                Summary::DispatchTerm fieldTerm;
                fieldTerm.contractName = contractName;
                fieldTerm.contractIdentity =
                    contractIdentity;
                fieldTerm.methodName = methodName;
                fieldTerm.receiverType = receiverType;
                fieldTerm.inputs = std::move(inputs);
                fieldTerm.effect = true;
                fieldTerm.onlyDepth = 1;
                synth.dispatches.push_back(
                    std::move(fieldTerm));
            };
            static const std::unordered_set<std::string>
                claimFree = {
                    "Int8", "Int16", "Int32", "Int64",
                    "Int128", "UInt8", "UInt16", "UInt32",
                    "UInt64", "UInt128", "USize", "ISize",
                    "Float32", "Float64", "Float128",
                    "Bool", "Char", "Unit", "Str",
                    "String"};
            const Summary selfInput =
                term.inputs.empty() ? Summary{}
                                    : term.inputs[0];
            if (claimFree.contains(receiver.name)) {
                synthesized = true;
            } else if (term.contractName == "Show" &&
                       (receiver.name == "Vec" ||
                        receiver.name == "Array" ||
                        receiver.name == "Span" ||
                        receiver.name == "Maybe" ||
                        receiver.name == "Anchor") &&
                       receiver.params.size() == 1) {
                synthesized = true;
                addTerm(
                    "Show", "builtin::Show", "show",
                    receiver.params[0],
                    {claimSummaryAtPath(selfInput, "[]")});
            } else if (term.contractName == "Show" &&
                       receiver.name == "Result" &&
                       receiver.params.size() == 2) {
                synthesized = true;
                for (const ResolvedType& payload :
                     receiver.params) {
                    addTerm(
                        "Show", "builtin::Show", "show",
                        payload,
                        {claimSummaryAtPath(
                            selfInput, "[]")});
                }
            } else if (term.contractName == "Show" &&
                       receiver.name == "Tuple") {
                synthesized = true;
                for (size_t i = 0;
                     i < receiver.params.size(); ++i) {
                    addTerm(
                        "Show", "builtin::Show", "show",
                        receiver.params[i],
                        {claimSummaryAtPath(
                            selfInput,
                            "." + std::to_string(i))});
                }
            } else if (term.contractName == "Default" &&
                       receiver.name == "Array" &&
                       receiver.params.size() == 2) {
                // Every element is default-constructed.
                synthesized = true;
                addTerm(
                    "Default", "builtin::Default",
                    "default", receiver.params[0], {});
            } else if (term.contractName == "Default" &&
                       receiver.name == "Tuple") {
                synthesized = true;
                for (const ResolvedType& param :
                     receiver.params) {
                    addTerm(
                        "Default", "builtin::Default",
                        "default", param, {});
                }
            } else if (term.contractName == "Default" &&
                       (receiver.name == "Vec" ||
                        receiver.name == "Set" ||
                        receiver.name == "Map" ||
                        receiver.name == "Queue" ||
                        receiver.name == "Maybe")) {
                // The empty container / `None` default
                // runs no element implementation.
                synthesized = true;
            } else if (const ShapeInfo* shape =
                           semantic->lookupShapeForType(
                               receiver);
                       shape &&
                       std::find(
                           shape->derivedContracts.begin(),
                           shape->derivedContracts.end(),
                           term.contractName) !=
                           shape->derivedContracts.end()) {
                synthesized = true;
                std::unordered_map<std::string,
                                   ResolvedType>
                    bindings;
                for (size_t i = 0;
                     i < shape->typeParams.size() &&
                     i < receiver.params.size();
                     ++i) {
                    bindings[shape->typeParams[i]] =
                        receiver.params[i];
                }
                for (const std::string& fieldName :
                     shape->fieldOrder) {
                    const auto field =
                        shape->fields.find(fieldName);
                    if (field == shape->fields.end()) {
                        continue;
                    }
                    std::vector<Summary> inputs;
                    if (term.contractName != "Default") {
                        inputs.push_back(
                            claimSummaryAtPath(
                                selfInput,
                                "." + fieldName));
                        if (term.inputs.size() > 1) {
                            inputs.push_back(
                                claimSummaryAtPath(
                                    term.inputs[1],
                                    "." + fieldName));
                        }
                    }
                    addTerm(
                        term.contractName,
                        term.contractIdentity,
                        term.methodName,
                        substituteType(field->second,
                                       bindings),
                        std::move(inputs));
                }
            } else if (const ChoiceInfo* choice =
                           semantic->lookupChoiceForType(
                               receiver);
                       choice &&
                       std::find(
                           choice->derivedContracts.begin(),
                           choice->derivedContracts.end(),
                           term.contractName) !=
                           choice->derivedContracts.end()) {
                synthesized = true;
                std::unordered_map<std::string,
                                   ResolvedType>
                    bindings;
                for (size_t i = 0;
                     i < choice->typeParams.size() &&
                     i < receiver.params.size();
                     ++i) {
                    bindings[choice->typeParams[i]] =
                        receiver.params[i];
                }
                for (const std::string& variantName :
                     choice->variantOrder) {
                    const auto variant =
                        choice->variants.find(variantName);
                    if (variant == choice->variants.end()) {
                        continue;
                    }
                    for (const ResolvedType& payload :
                         variant->second.payloadTypes) {
                        std::vector<Summary> inputs;
                        if (term.contractName !=
                            "Default") {
                            inputs.push_back(
                                claimSummaryAtPath(
                                    selfInput, "[]"));
                            if (term.inputs.size() > 1) {
                                inputs.push_back(
                                    claimSummaryAtPath(
                                        term.inputs[1],
                                        "[]"));
                            }
                        }
                        addTerm(
                            term.contractName,
                            term.contractIdentity,
                            term.methodName,
                            substituteType(payload,
                                           bindings),
                            std::move(inputs));
                    }
                }
            }
            if (synthesized) {
                Summary applied = resolveClaimDispatches(
                    std::move(synth), depth + 1);
                applied = prefixedClaimSummary(
                    applied, term.path);
                unionClaimSummary(result, applied);
                continue;
            }
        }
        if (matches.size() != 1) {
            result.unknown = true;
            continue;
        }
        const auto& [signature, bound] = matches.begin()->second;
        if (term.effect) {
            // The claim obtaining the dispatch result
            // makes, from the implementation's effects
            // (or its proven static-claim return when no
            // effect summary travels with it).
            Summary applied;
            bool proven = false;
            if (!signature->viewReturnStaticClaims.empty()) {
                applied.claims[""][1] =
                    signature->viewReturnStaticClaims;
                proven = true;
            }
            if (signature->claimEffects.has_value() &&
                !signature->claimEffects->unknown) {
                proven = true;
                for (const auto& [root, liveMax] :
                     signature->claimEffects->rootLiveMax) {
                    (void)liveMax;
                    applied.claims[""][1].insert(root);
                }
                for (const auto& [dep, liveMax] :
                     signature->claimEffects->paramLiveMax) {
                    (void)liveMax;
                    const auto& [path, input, delta] = dep;
                    if (input < term.inputs.size()) {
                        const Summary place = claimSummaryAtPath(
                            resolveClaimDispatches(
                                term.inputs[input], depth + 1),
                            path);
                        for (const std::string& root :
                             rootsAtClaimDepth(
                                 place,
                                 static_cast<size_t>(delta))) {
                            applied.claims[""][1].insert(root);
                        }
                        if (const auto pathIt =
                                place.paramDeps.find("");
                            pathIt != place.paramDeps.end()) {
                            for (const size_t depDepth :
                                 {size_t{0},
                                  static_cast<size_t>(delta)}) {
                                if (const auto found =
                                        pathIt->second.find(
                                            depDepth);
                                    found != pathIt->second.end()) {
                                    for (auto innerDep :
                                         found->second) {
                                        innerDep.delta +=
                                            delta - 1;
                                        applied.paramDeps[""][1]
                                            .insert(
                                                std::move(
                                                    innerDep));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if (const auto found =
                    fnClaimEventSummaries.find(
                        signature->identity);
                found != fnClaimEventSummaries.end()) {
                if (found->second.unknown) {
                    applied.unknown = true;
                }
                proven = true;
                unionClaimSummary(
                    applied,
                    applyClaimSummary(found->second,
                                      term.inputs, &bound));
            }
            if (const auto found =
                    fnClaimRoots.find(signature->identity);
                found != fnClaimRoots.end() &&
                !found->second.empty()) {
                proven = true;
                applied.claims[""][1].insert(
                    found->second.begin(), found->second.end());
            }
            if (!proven) {
                result.unknown = true;
                continue;
            }
            applied = resolveClaimDispatches(std::move(applied),
                                             depth + 1);
            if (term.onlyDepth > 0) {
                const long implDepth =
                    static_cast<long>(term.onlyDepth) -
                    term.depthDelta;
                if (implDepth < 1) {
                    continue;
                }
                applied = filterClaimDepth(
                    applied, static_cast<size_t>(implDepth));
            }
            if (term.depthDelta > 0) {
                for (int i = 0; i < term.depthDelta; ++i) {
                    applied = shiftedUpClaimSummary(applied);
                }
            } else {
                for (int i = 0; i < -term.depthDelta; ++i) {
                    applied = shiftedDownClaimSummary(applied);
                }
            }
            applied = claimSummaryAtPath(applied, term.resultPath);
            if (term.callArgs.has_value()) {
                applied = composeDispatchCallEvent(
                    applied,
                    term.onlyDepth > 0 ? term.onlyDepth
                                       : size_t{1},
                    *term.callArgs);
            }
            applied = prefixedClaimSummary(applied, term.path);
            unionClaimSummary(result, applied);
            continue;
        }
        std::optional<Summary> implSummary;
        if (term.storeTarget >= 0) {
            // What the implementation may have stored
            // into that input place, from its store
            // summary: an implementation creating and
            // storing a claimer itself names it there,
            // where no argument summary could
            // (integrasi43 audit). A proven store map
            // with no entry for the place stored
            // nothing claim-carrying there.
            if (const auto stores =
                    storeClaimSummariesForSignature(signature);
                stores.has_value()) {
                const auto found = stores->find(
                    static_cast<size_t>(term.storeTarget));
                implSummary =
                    found != stores->end()
                        ? found->second
                        : Summary{};
            }
        } else if (const auto found =
                       fnClaimSummaries.find(
                           signature->identity);
                   found != fnClaimSummaries.end()) {
            implSummary = found->second;
        } else if (signature->nestedClaimSummary.has_value()) {
            implSummary = signature->nestedClaimSummary;
        }
        if (!implSummary.has_value()) {
            result.unknown = true;
            continue;
        }
        Summary applied =
            applyClaimSummary(*implSummary, term.inputs, &bound);
        applied = resolveClaimDispatches(std::move(applied),
                                         depth + 1);
        if (term.onlyDepth > 0) {
            const long implDepth =
                static_cast<long>(term.onlyDepth) - term.depthDelta;
            if (implDepth < 1) {
                continue;
            }
            applied = filterClaimDepth(
                applied, static_cast<size_t>(implDepth));
        }
        if (term.depthDelta > 0) {
            for (int i = 0; i < term.depthDelta; ++i) {
                applied = shiftedUpClaimSummary(applied);
            }
        } else {
            for (int i = 0; i < -term.depthDelta; ++i) {
                applied = shiftedDownClaimSummary(applied);
            }
        }
        applied = claimSummaryAtPath(applied, term.resultPath);
        if (term.callArgs.has_value()) {
            applied = composeDispatchCallEvent(
                applied,
                term.onlyDepth > 0 ? term.onlyDepth : size_t{1},
                *term.callArgs);
        }
        applied = prefixedClaimSummary(applied, term.path);
        unionClaimSummary(result, applied);
    }
    return result;
}

std::optional<Summary> OwnershipChecker::claimSummaryForSignature(
    const FunctionSignature* sig) const {
    if (!sig) {
        return std::nullopt;
    }
    if (const auto found = fnClaimSummaries.find(sig->identity);
        found != fnClaimSummaries.end()) {
        return found->second;
    }
    return sig->nestedClaimSummary;
}

std::optional<std::map<size_t, Summary>>
OwnershipChecker::storeClaimSummariesForSignature(
    const FunctionSignature* sig) const {
    if (!sig) {
        return std::nullopt;
    }
    if (const auto found =
            fnStoreClaimSummaries.find(sig->identity);
        found != fnStoreClaimSummaries.end()) {
        return found->second;
    }
    if (sig->storeClaimSummariesProven) {
        return sig->storeClaimSummaries;
    }
    return std::nullopt;
}

std::vector<Summary> OwnershipChecker::claimCallInputs(
    const CallExpr* call,
    const std::optional<MethodSignature>& methodSignature,
    const ClaimEnv& env, size_t depth) const {
    std::vector<Summary> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            inputs.push_back(
                claimSummaryIn(member->object.get(), env, depth));
        }
    }
    for (const auto& arg : call->args) {
        inputs.push_back(claimSummaryIn(arg.get(), env, depth));
    }
    return inputs;
}

namespace ownership_detail {

// A bound dispatch with no proven implementation
// summary yet, as a summary term the instantiation
// resolves. Nullopt when the call is not a contract
// dispatch the summary can name.
std::optional<Summary> dispatchSummaryForCall(
    const CallExpr* call,
    const FunctionSignature* sig,
    const std::optional<MethodSignature>& methodSignature,
    const std::vector<Summary>& inputs,
    const ResolvedType& receiverType) {
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member || !methodSignature.has_value() ||
        (sig->contractIdentity.empty() &&
         sig->contractName.empty())) {
        return std::nullopt;
    }
    Summary summary;
    Summary::DispatchTerm term;
    term.contractName = sig->contractName;
    term.contractIdentity = sig->contractIdentity;
    term.methodName = member->member;
    term.receiverType = receiverType;
    term.inputs = inputs;
    summary.dispatches.push_back(std::move(term));
    return summary;
}

} // namespace ownership_detail
} // namespace claw::frontend
