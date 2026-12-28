#include "claw_driver/workspace/workspace_borrow_provenance_internal.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <functional>
#include <limits>
#include <set>
#include <unordered_set>
#include <utility>

namespace claw::workspace {

using namespace claw::frontend;

namespace workspace_detail {

std::string summaryEncode(const FnClaimSummary& summary, int depth) {
    if (depth > 512) {
        return "<deep>";
    }
    std::string key = summary.unknown ? "U" : "K";
    for (const auto& [path, byDepth] : summary.claims) {
        for (const auto& [claimDepth, roots] : byDepth) {
            key += "|" + path + ":" + std::to_string(claimDepth) +
                ":";
            for (const std::string& root : roots) {
                key += root + ",";
            }
        }
    }
    for (const auto& [path, byDepth] : summary.paramDeps) {
        for (const auto& [claimDepth, deps] : byDepth) {
            key += "|@" + path + ":" +
                std::to_string(claimDepth) + ":";
            for (const auto& dep : deps) {
                key += dep.path + ":" +
                    std::to_string(dep.input) + "+" +
                    std::to_string(dep.delta) + ":" +
                    dep.placeholderId;
                for (const FnClaimSummary& arg : dep.args) {
                    key += "[" +
                        summaryEncode(arg, depth + 1) + "]";
                }
                key += ",";
            }
        }
    }
    for (const auto& [path, byDepth] : summary.callDeps) {
        for (const auto& [claimDepth, deps] : byDepth) {
            key += "|#" + path + ":" +
                std::to_string(claimDepth) + ":";
            for (const auto& dep : deps) {
                key += dep.path + ":" +
                    std::to_string(dep.input) + "+" +
                    std::to_string(dep.delta) + ":" +
                    dep.placeholderId;
                for (const FnClaimSummary& arg : dep.args) {
                    key += "[" +
                        summaryEncode(arg, depth + 1) + "]";
                }
                key += ",";
            }
        }
    }
    for (const auto& term : summary.dispatches) {
        key += "|D" + term.path + ":" + term.resultPath + ":" +
            std::to_string(term.depthDelta) + ":" +
            std::to_string(term.onlyDepth) +
            (term.effect ? "E" : "V") + ":" +
            term.contractIdentity + ":" + term.methodName + ":" +
            term.receiverType.describeQualified();
        for (const FnClaimSummary& input : term.inputs) {
            key += "[" + summaryEncode(input, depth + 1) + "]";
        }
        if (term.callArgs.has_value()) {
            key += "C";
            for (const FnClaimSummary& arg : *term.callArgs) {
                key += "[" + summaryEncode(arg, depth + 1) + "]";
            }
        }
    }
    return key;
}

std::string EffectKey::encode() const {
    if (kind == Kind::Root) {
        return "R:" + root;
    }
    if (kind == Kind::Param) {
        const auto& [path, input, delta] = dep;
        std::string result = "P:" + path + ":" +
            std::to_string(input) + ":" +
            std::to_string(delta);
        if (argsRecorded) {
            result += "A";
        }
        for (const FnClaimSummary& arg : args) {
            result += "[" + summaryEncode(arg, 0) + "]";
        }
        return result;
    }
    FnClaimSummary summary;
    summary.dispatches.push_back(dispatch.term);
    return "D:" + summaryEncode(summary, 0) + ":" +
        std::to_string(dispatch.depth);
}


bool operator<(const EffectKey& left, const EffectKey& right) {
    return left.encode() < right.encode();
}

ClaimEffectSummary::Key effectKeyToSummaryKey(
    const EffectKey& key) {
    ClaimEffectSummary::Key result;
    result.kind =
        key.kind == EffectKey::Kind::Root
            ? ClaimEffectSummary::Key::Kind::Root
            : key.kind == EffectKey::Kind::Param
                  ? ClaimEffectSummary::Key::Kind::Param
                  : ClaimEffectSummary::Key::Kind::Dispatch;
    result.root = key.root;
    result.dep = key.dep;
    result.args = key.args;
    result.argsRecorded = key.argsRecorded;
    result.dispatch = key.dispatch;
    result.dispatch.liveMax = 1;
    return result;
}

EffectKey summaryKeyToEffectKey(
    const ClaimEffectSummary::Key& key) {
    EffectKey result;
    result.kind =
        key.kind == ClaimEffectSummary::Key::Kind::Root
            ? EffectKey::Kind::Root
            : key.kind == ClaimEffectSummary::Key::Kind::Param
                  ? EffectKey::Kind::Param
                  : EffectKey::Kind::Dispatch;
    result.root = key.root;
    result.dep = key.dep;
    result.args = key.args;
    result.argsRecorded = key.argsRecorded;
    result.dispatch = key.dispatch;
    return result;
}

// Record one normalized simultaneity pair of distinct
// keys; the same key twice is the per-key maximum's
// business, not a pair.
void addLivePair(
    std::set<std::pair<ClaimEffectSummary::Key,
                       ClaimEffectSummary::Key>>& pairs,
    const EffectKey& left, const EffectKey& right) {
    if (left.encode() == right.encode()) {
        return;
    }
    ClaimEffectSummary::Key a = effectKeyToSummaryKey(left);
    ClaimEffectSummary::Key b = effectKeyToSummaryKey(right);
    if (b < a) {
        std::swap(a, b);
    }
    pairs.insert({a, b});
}

void addEventCount(Provenance& prov, const EffectKey& key,
                   size_t count) {
    const std::string encoded = key.encode();
    prov.eventKeys[encoded] = key;
    size_t& stored = prov.eventCounts[encoded];
    stored = std::max(stored, count);
}

Provenance joinProvenance(Provenance left, const Provenance& right,
                          bool sumEventCounts) {
    left.unknown = left.unknown || right.unknown;
    left.sources.insert(right.sources.begin(), right.sources.end());
    left.staticClaims.insert(right.staticClaims.begin(),
                             right.staticClaims.end());
    if (left.exprKnown && right.exprKnown) {
        left.expr = unionViewSources(std::move(left.expr), right.expr);
    } else {
        // The equation is unknown, but the named
        // self/local paths are a sound may-set on their
        // own: dropping them lost the self-referential
        // return paths of an exported maker whose local
        // started from a shape literal.
        ViewSourceExpr paths;
        paths.selfPaths = left.expr.selfPaths;
        paths.selfPaths.insert(right.expr.selfPaths.begin(),
                               right.expr.selfPaths.end());
        paths.localPaths = left.expr.localPaths;
        for (const auto& [key, keyPaths] :
             right.expr.localPaths) {
            paths.localPaths[key].insert(keyPaths.begin(),
                                         keyPaths.end());
        }
        left.exprKnown = false;
        left.expr = std::move(paths);
        left.expr.unknown = true;
    }
    unionClaimSummary(left.claim, right.claim);
    unionClaimSummary(left.event, right.event);
    left.eventPairs.insert(right.eventPairs.begin(),
                           right.eventPairs.end());
    for (const auto& [key, count] : right.eventCounts) {
        const auto found = right.eventKeys.find(key);
        if (found != right.eventKeys.end()) {
            left.eventKeys[key] = found->second;
        }
        size_t& stored = left.eventCounts[key];
        stored = sumEventCounts ? stored + count
                                : std::max(stored, count);
    }
    return left;
}

Provenance unknownProvenance() {
    Provenance value;
    value.unknown = true;
    value.exprKnown = false;
    value.claim = unknownClaimSummary();
    value.event = unknownClaimSummary();
    return value;
}



// Structural equality for the loop/scan two-pass below:
// the second pass re-runs only when the first changed an
// entry that existed before the loop, because only those
// entries can make a later iteration read different
// provenance than the first (a body-local binding is
// redefined by its declaration every iteration).
// Unconditional re-running made nested loops/scans in an
// exported function exponential (2^depth).
bool viewSourceExprEqual(const ViewSourceExpr& left,
                         const ViewSourceExpr& right) {
    if (left.unknown != right.unknown ||
        left.params != right.params ||
        left.paramPaths != right.paramPaths ||
        left.staticClaims != right.staticClaims ||
        left.calls.size() != right.calls.size()) {
        return false;
    }
    for (size_t i = 0; i < left.calls.size(); ++i) {
        const auto& a = left.calls[i];
        const auto& b = right.calls[i];
        if (a.calleeIdentity != b.calleeIdentity ||
            a.fixedSources != b.fixedSources ||
            a.hasFixedSources != b.hasFixedSources ||
            a.isContractDispatch != b.isContractDispatch ||
            a.contractName != b.contractName ||
            a.contractIdentity != b.contractIdentity ||
            a.methodName != b.methodName ||
            a.inputs.size() != b.inputs.size() ||
            a.calleeTypeArgs.size() != b.calleeTypeArgs.size() ||
            a.contractArgs.size() != b.contractArgs.size() ||
            a.receiverType.has_value() !=
                b.receiverType.has_value()) {
            return false;
        }
        if (a.receiverType.has_value() &&
            !sameType(*a.receiverType, *b.receiverType)) {
            return false;
        }
        for (size_t j = 0; j < a.inputs.size(); ++j) {
            if (!viewSourceExprEqual(a.inputs[j], b.inputs[j])) {
                return false;
            }
        }
        for (size_t j = 0; j < a.calleeTypeArgs.size(); ++j) {
            if (!sameType(a.calleeTypeArgs[j], b.calleeTypeArgs[j])) {
                return false;
            }
        }
        for (size_t j = 0; j < a.contractArgs.size(); ++j) {
            if (!sameType(a.contractArgs[j], b.contractArgs[j])) {
                return false;
            }
        }
    }
    return true;
}

bool effectKeyEqual(const EffectKey& left, const EffectKey& right) {
    if (left.kind != right.kind || left.root != right.root ||
        left.dep != right.dep ||
        left.dispatch.depth != right.dispatch.depth ||
        left.dispatch.liveMax != right.dispatch.liveMax) {
        return false;
    }
    FnClaimSummary a;
    a.dispatches.push_back(left.dispatch.term);
    FnClaimSummary b;
    b.dispatches.push_back(right.dispatch.term);
    return a == b;
}

bool provenanceEqual(const Provenance& left,
                     const Provenance& right) {
    if (left.unknown != right.unknown ||
        left.sources != right.sources ||
        left.staticClaims != right.staticClaims ||
        left.exprKnown != right.exprKnown ||
        !viewSourceExprEqual(left.expr, right.expr) ||
        left.claim != right.claim || left.event != right.event ||
        left.eventCounts != right.eventCounts ||
        left.eventKeys.size() != right.eventKeys.size()) {
        return false;
    }
    for (const auto& [key, value] : left.eventKeys) {
        const auto found = right.eventKeys.find(key);
        if (found == right.eventKeys.end() ||
            !effectKeyEqual(value, found->second)) {
            return false;
        }
    }
    const auto pairKeys = [](const Provenance& prov) {
        std::set<std::pair<std::string, std::string>> keys;
        for (const auto& [a, b] : prov.eventPairs) {
            keys.insert({a.encode(), b.encode()});
        }
        return keys;
    };
    return pairKeys(left) == pairKeys(right);
}

bool envValueEqual(const EnvValue& left, const EnvValue& right) {
    if (!provenanceEqual(left.prov, right.prov) ||
        left.paramIndex != right.paramIndex ||
        left.typeHead != right.typeHead ||
        left.elemHead != right.elemHead ||
        left.liveClaims != right.liveClaims ||
        left.liveClaimKeys.size() != right.liveClaimKeys.size() ||
        left.typePattern.has_value() !=
            right.typePattern.has_value()) {
        return false;
    }
    if (left.typePattern.has_value() &&
        !sameType(*left.typePattern, *right.typePattern)) {
        return false;
    }
    for (const auto& [key, value] : left.liveClaimKeys) {
        const auto found = right.liveClaimKeys.find(key);
        if (found == right.liveClaimKeys.end() ||
            !effectKeyEqual(value, found->second)) {
            return false;
        }
    }
    return true;
}

bool provenanceBaselineChanged(const ProvenanceEnv& before,
                               const ProvenanceEnv& after) {
    for (const auto& [name, value] : before) {
        const auto found = after.find(name);
        if (found == after.end() ||
            !envValueEqual(value, found->second)) {
            return true;
        }
    }
    return false;
}

void setEnvPattern(EnvValue& value,
                   std::optional<ResolvedType> pattern) {
    value.typePattern = pattern;
    if (pattern.has_value()) {
        value.typeHead = pattern->name;
        value.elemHead = pattern->params.empty()
            ? std::string{}
            : pattern->params.front().name;
    } else {
        value.typeHead.clear();
        value.elemHead.clear();
    }
}

// Builtin type names are case-insensitive on the surface;
// canonicalize so `vec[Int32]` and `Vec[Int32]` agree.
std::string canonicalHead(std::string name) {
    return canonicalTypeName(name);
}

ResolvedType stripPatternView(ResolvedType pattern) {
    pattern.viewKind.clear();
    pattern.viewScope.clear();
    if (pattern.category == TypeCategory::View) {
        pattern.category = TypeCategory::Owned;
    }
    return pattern;
}

bool patternCarriesBorrow(const ResolvedType& pattern) {
    // Implicit fn provenance (ratified design decision, 2026-12-26): a value
    // containing `fn` may borrow its capture sources exactly
    // like a carrier, so containers/payloads of `fn` are
    // candidate sources beside views and Spans. Nominal
    // shape fields are expanded by BodyProvenance, which
    // owns the shape registry.
    return typeMayCarryProvenance(pattern) ||
        !pattern.scopeName.empty() || !pattern.viewScope.empty();
}

bool summaryHasFnDeepClaim(const FnClaimSummary& summary) {
    // Unknown provenance alone is not evidence of a
    // fn-deep claim: a plain element read patterns
    // unknown here, and treating it as claiming would
    // poison every effect summary that prints it.
    // Callers that know the value may hold a closure
    // check the pattern themselves.
    for (const auto& [path, byDepth] : summary.claims) {
        (void)path;
        for (const auto& [depth, roots] : byDepth) {
            if (depth >= 1 && !roots.empty()) {
                return true;
            }
        }
    }
    for (const auto& [path, byDepth] : summary.paramDeps) {
        (void)path;
        for (const auto& [depth, deps] : byDepth) {
            if (depth >= 1 && !deps.empty()) {
                return true;
            }
        }
    }
    return !summary.dispatches.empty();
}

bool patternMayHoldFnIn(const ResolvedType& pattern,
                        const BorrowWalkContext& context,
                        int depth) {
    if (pattern.name == "Fn" || pattern.isGeneric) {
        return true;
    }
    for (const ResolvedType& param : pattern.params) {
        if (patternMayHoldFnIn(param, context, depth + 1)) {
            return true;
        }
    }
    if (depth > 32) {
        return false;
    }
    const BorrowShapeInfo* shape = nullptr;
    if (!pattern.nominalIdentity.empty()) {
        const auto found = context.shapes.find(pattern.nominalIdentity);
        if (found != context.shapes.end()) {
            shape = &found->second;
        }
    }
    if (!shape) {
        const auto found = context.shapes.find(pattern.name);
        if (found != context.shapes.end()) {
            shape = &found->second;
        }
    }
    if (shape) {
        const auto bindings =
            buildTypeBindings(shape->typeParams, pattern.params);
        for (const auto& [fieldName, fieldType] : shape->fields) {
            (void)fieldName;
            if (patternMayHoldFnIn(
                    substituteType(fieldType, bindings), context,
                    depth + 1)) {
                return true;
            }
        }
        return false;
    }
    const BorrowChoiceInfo* choice = nullptr;
    if (!pattern.nominalIdentity.empty()) {
        const auto found =
            context.choices.find(pattern.nominalIdentity);
        if (found != context.choices.end()) {
            choice = &found->second;
        }
    }
    if (!choice) {
        const auto found = context.choices.find(pattern.name);
        if (found != context.choices.end()) {
            choice = &found->second;
        }
    }
    if (choice) {
        const auto bindings =
            buildTypeBindings(choice->typeParams, pattern.params);
        for (const auto& variant : choice->variants) {
            for (const ResolvedType& payload : variant) {
                if (patternMayHoldFnIn(
                        substituteType(payload, bindings), context,
                        depth + 1)) {
                    return true;
                }
            }
        }
        return false;
    }
    static const std::unordered_set<std::string> plainHeads = {
        "Int8", "Int16", "Int32", "Int64", "Int128",
        "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
        "Float16", "Float32", "Float64", "Float128",
        "USize", "ISize",
        "Bool", "Char", "String", "Str", "Unit",
        "Pool", "Arena", "Id", "Span", "Vec", "Array",
        "Set", "Map", "Queue", "Maybe", "Result", "Tuple",
        "Anchor", "ArenaError"};
    // An unknown nominal head may hold a closure in a
    // field this walk cannot see: conservative.
    return !plainHeads.contains(canonicalHead(pattern.name));
}


void deriveExportedViewReturnSource(
    FunctionSignature& signature, const FnDecl* fn,
    const std::string& selfType,
    const BorrowWalkContext& context) {
    // Implicit fn provenance (ratified design decision, 2026-12-26): the export
    // summary also covers returns containing `fn` (a closure
    // capturing a carrier parameter, a container/field of
    // closures) and store effects into `ref mut`
    // fn-container parameters, even when the return itself
    // carries nothing. The walk proves the exact source
    // parameter set; only an unproven walk falls back to
    // the conservative signature derivation.
    if (fn && fn->body) {
        ExportedSummaryWalk summaryWalk{context};
        summaryWalk.returnPattern = signature.returnType;
        summaryWalk.bounds = signature.bounds;
        size_t paramIndex = 0;
        for (const FnParam& param : fn->params) {
            if (param.isSelf) {
                if (signature.receiverType.has_value()) {
                    summaryWalk.inputs[param.name] =
                        *signature.receiverType;
                }
            } else if (paramIndex <
                       signature.paramTypes.size()) {
                summaryWalk.inputs[param.name] =
                    signature.paramTypes[paramIndex++];
            }
        }
        // A contract implementation spelled
        // `-> ref mut Span[T]` keeps the proof its
        // spelling carries (2026-12-27, option A): the
        // defining module's ownership check rejects an
        // unproven body, so the walk classifying a
        // forwarding form it cannot see must not
        // downgrade the exported signature.
        signature.viewReturnProvenWritableSpan =
            signature.contractRefMutSpanReturn ||
            summaryWalk.provenWritableSpan(fn);
        signature.tupleReturnProvenIndependent =
            summaryWalk.provenIndependentTuple(fn);
    }
    // A nominal return whose fields hold closures
    // (`make_holder() -> Holder`) carries provenance
    // through its fields even though the pattern alone
    // names no fn: the walk must run so the
    // self-referential return paths travel.
    const bool returnCarries =
        typeMayCarryProvenance(signature.returnType) ||
        patternMayHoldFnIn(signature.returnType, context, 0);
    bool hasStoreTarget = false;
    if (signature.receiverType.has_value() &&
        signature.receiverType->viewKind == "ref mut" &&
        typeMayCarryProvenance(*signature.receiverType)) {
        hasStoreTarget = true;
    }
    for (const auto& param : signature.paramTypes) {
        if (param.viewKind == "ref mut" &&
            typeMayCarryProvenance(param)) {
            hasStoreTarget = true;
        }
    }
    // Nested claim summary and claim effects travel in
    // every exported signature with a body, whatever it
    // returns: an imported maker stamps its claim root
    // at the importer exactly as a local maker does, and
    // a proven-empty effect summary is distinct from an
    // absent (unknown) one. Contract declarations
    // without a body keep both absent; dispatch terms
    // resolve them at instantiation.
    if (fn && fn->body) {
        BodyProvenance walk(context);
        walk.ensureClaimSummaries();
        const auto summaryIt =
            context.claimSummariesByDecl.find(fn);
        const auto effectsIt =
            context.claimEffectsByDecl.find(fn);
        if (summaryIt != context.claimSummariesByDecl.end() &&
            effectsIt != context.claimEffectsByDecl.end()) {
            signature.claimEffects = effectsIt->second;
            if (patternMayHoldFnIn(signature.returnType,
                                   context, 0)) {
                signature.nestedClaimSummary = summaryIt->second;
            }
        } else {
            const auto proven =
                walk.proveExported(*fn, selfType, signature);
            signature.claimEffects = proven.effects;
            if (patternMayHoldFnIn(signature.returnType,
                                   context, 0)) {
                signature.nestedClaimSummary = proven.claim;
            }
        }
    }
    // A carrier return always walks, even with a return
    // summary already present: the self-referential
    // return paths (a maker whose stored closure borrows
    // its own sibling field) travel only from this walk.
    if (!returnCarries && !hasStoreTarget) {
        return;
    }
    if (fn && fn->body) {
        // The walk always runs for a body: the plain-`fn`
        // conflict pairs and the store effects travel
        // even when the return carries nothing and a
        // return summary already exists (a `stash_len`
        // store effect was lost to that early return).
        BodyProvenance walk(context);
        const auto proven =
            walk.proveExported(*fn, selfType, signature);
        // Union with the defining module's sema store
        // effects instead of replacing them: sema
        // re-evaluates a forwarded generic dispatch at
        // its concrete instantiation (a concrete helper
        // around `run_arm[Holder]`), which this walk
        // cannot see through the bound, so replacing
        // dropped the self-store guard at the importer
        // and `go` read the stale buffer (integrasi43
        // audit). The union of a proven complete set
        // with a partial one stays sound and proven;
        // extra entries only guard more.
        for (const auto& [target, effect] :
             proven.storeEffects) {
            auto& merged = signature.storeEffects[target];
            merged.sources.insert(effect.sources.begin(),
                                  effect.sources.end());
            for (const auto& [source, paths] :
                 effect.sourcePaths) {
                merged.sourcePaths[source].insert(
                    paths.begin(), paths.end());
            }
            merged.selfPaths.insert(effect.selfPaths.begin(),
                                    effect.selfPaths.end());
            merged.staticClaims.insert(
                effect.staticClaims.begin(),
                effect.staticClaims.end());
        }
        signature.storeEffectsProven =
            signature.storeEffectsProven ||
            proven.storeEffectsProven;
        signature.storeClaimSummaries =
            proven.storeClaimSummaries;
        signature.storeClaimSummariesProven =
            proven.storeClaimSummariesProven;
        // The conflict pairs travel with the store
        // effects: without them an imported `ok_last`
        // (call the closure, then change the owner)
        // decided conservatively at the importer and
        // rejected the exact last-use alias.
        signature.fnConflictPairs = proven.fnConflictPairs;
        signature.fnMutatedPaths = proven.fnMutatedPaths;
        signature.fnConflictProven = proven.fnConflictProven;
        signature.viewReturnSelfPaths = proven.selfPaths;
        if (!returnCarries ||
            signature.hasViewReturnSourceSummary()) {
            return;
        }
        signature.viewReturnStaticClaims = proven.staticClaims;
        if (proven.sources.has_value()) {
            signature.setViewReturnSources(*proven.sources, true);
        } else {
            deriveConservativeViewReturnSource(signature);
        }
        if (proven.expr.has_value()) {
            signature.viewReturnSourceExpr = *proven.expr;
            // Collect the equations of every sibling/imported
            // declaration the equation references, recursively:
            // a private generic helper is not nameable by the
            // importer, so its equation travels in the registry
            // keyed by identity. An identity naming two
            // different equations (an inherent and a contract
            // method sharing `Type.method`) is dropped rather
            // than guessed; evaluation then keeps the term's
            // conservative set.
            std::unordered_set<std::string> ambiguous;
            const std::function<void(const ViewSourceExpr&)>
                collect = [&](const ViewSourceExpr& expr) {
                for (const auto& term : expr.calls) {
                    for (const auto& input : term.inputs) {
                        collect(input);
                    }
                    if (term.calleeIdentity.empty() ||
                        ambiguous.contains(term.calleeIdentity)) {
                        continue;
                    }
                    const BorrowSibling* sibling = nullptr;
                    for (const auto& [name, siblings] :
                         context.functions) {
                        (void)name;
                        for (const auto& candidate : siblings) {
                            if (candidate.identity ==
                                term.calleeIdentity) {
                                if (sibling &&
                                    sibling->fn != candidate.fn) {
                                    ambiguous.insert(
                                        term.calleeIdentity);
                                    signature
                                        .viewReturnCalleeEquations
                                        .erase(term.calleeIdentity);
                                    sibling = nullptr;
                                } else {
                                    sibling = &candidate;
                                }
                            }
                        }
                    }
                    for (const auto& [name, siblings] :
                         context.methods) {
                        (void)name;
                        for (const auto& candidate : siblings) {
                            if (candidate.identity ==
                                term.calleeIdentity) {
                                if (sibling &&
                                    sibling->fn != candidate.fn) {
                                    ambiguous.insert(
                                        term.calleeIdentity);
                                    signature
                                        .viewReturnCalleeEquations
                                        .erase(term.calleeIdentity);
                                    sibling = nullptr;
                                } else {
                                    sibling = &candidate;
                                }
                            }
                        }
                    }
                    if (ambiguous.contains(term.calleeIdentity)) {
                        continue;
                    }
                    if (sibling) {
                        if (signature.viewReturnCalleeEquations
                                .contains(term.calleeIdentity)) {
                            continue;
                        }
                        BodyProvenance siblingWalk(context);
                        const auto siblingProven =
                            siblingWalk.proveSibling(*sibling);
                        if (!siblingProven.expr.has_value()) {
                            continue;
                        }
                        ViewReturnEquationInfo info;
                        info.typeParams = sibling->typeParams;
                        info.bounds = sibling->bounds;
                        info.sources = *siblingProven.expr;
                        if (siblingProven.sources.has_value()) {
                            info.fallbackSources.assign(
                                siblingProven.sources->begin(),
                                siblingProven.sources->end());
                        } else {
                            info.fallbackSources =
                                BodyProvenance::conservativeSources(
                                    !sibling->fn->params.empty() &&
                                        sibling->fn->params.front()
                                            .isSelf,
                                    sibling->receiverPattern,
                                    sibling->paramPatterns);
                        }
                        signature.viewReturnCalleeEquations
                            [term.calleeIdentity] = info;
                        collect(info.sources);
                        continue;
                    }
                    // Imported callee: its equation and registry
                    // travel too, since the importer of this
                    // module may not import that declaration.
                    const FunctionSignature* imported = nullptr;
                    for (const auto& [name, candidate] :
                         context.importedFunctions) {
                        (void)name;
                        if (candidate.identity ==
                            term.calleeIdentity) {
                            imported = &candidate;
                        }
                    }
                    for (const auto& candidate :
                         context.importedMethods) {
                        if (candidate.identity ==
                            term.calleeIdentity) {
                            imported = &candidate;
                        }
                    }
                    for (const auto& [alias, items] :
                         context.moduleFunctions) {
                        (void)alias;
                        for (const auto& [name, candidate] : items) {
                            (void)name;
                            if (candidate.identity ==
                                term.calleeIdentity) {
                                imported = &candidate;
                            }
                        }
                    }
                    if (imported &&
                        imported->viewReturnSourceExpr.has_value() &&
                        !signature.viewReturnCalleeEquations.contains(
                            term.calleeIdentity)) {
                        ViewReturnEquationInfo info;
                        info.typeParams = imported->typeParams;
                        info.bounds = imported->bounds;
                        info.sources =
                            *imported->viewReturnSourceExpr;
                        const auto sources =
                            imported->viewReturnSources();
                        info.fallbackSources.assign(sources.begin(),
                                                    sources.end());
                        signature.viewReturnCalleeEquations
                            [term.calleeIdentity] = info;
                        for (const auto& [key, entry] :
                             imported->viewReturnCalleeEquations) {
                            signature.viewReturnCalleeEquations
                                .emplace(key, entry);
                        }
                        collect(info.sources);
                    }
                }
            };
            collect(*proven.expr);
        }
        return;
    }
    // No body to walk (a contract method): every `ref mut`
    // fn-container target may receive a value borrowing
    // from every provenance-carrying input. Unproven, so
    // call sites keep the whole candidate set guarded.
    {
        std::vector<std::optional<ResolvedType>> inputs;
        if (signature.receiverType.has_value()) {
            inputs.push_back(signature.receiverType);
        }
        for (const auto& param : signature.paramTypes) {
            inputs.push_back(param);
        }
        std::set<size_t> sources;
        for (size_t i = 0; i < inputs.size(); ++i) {
            if (inputs[i].has_value() &&
                typeMayCarryProvenance(*inputs[i])) {
                sources.insert(i);
            }
        }
        for (size_t i = 0; i < inputs.size(); ++i) {
            if (inputs[i].has_value() &&
                inputs[i]->viewKind == "ref mut" &&
                typeMayCarryProvenance(*inputs[i])) {
                FunctionSignature::StoreEffect effect;
                effect.sources = sources;
                effect.sources.erase(i);
                signature.storeEffects[i] = effect;
            }
        }
        signature.storeEffectsProven = false;
        // No body: every closure-carrying input may be
        // called after every changeable input changes.
        // Unproven, so call sites reject the alias
        // conservatively; the pairs spell the same set.
        for (size_t source = 0; source < inputs.size();
             ++source) {
            if (!inputs[source].has_value() ||
                !patternMayHoldFn(*inputs[source], context)) {
                continue;
            }
            for (size_t mutated = 0; mutated < inputs.size();
                 ++mutated) {
                if (!inputs[mutated].has_value()) {
                    continue;
                }
                const ResolvedType& pattern = *inputs[mutated];
                static const std::unordered_set<std::string>
                    plain = {
                        "Int8", "Int16", "Int32", "Int64",
                        "Int128", "UInt8", "UInt16", "UInt32",
                        "UInt64", "UInt128", "Float16",
                        "Float32", "Float64", "Float128",
                        "USize", "ISize", "Bool", "Char",
                        "Unit"};
                const bool changeable =
                    pattern.viewKind == "ref mut" ||
                    pattern.isGeneric ||
                    (pattern.viewKind.empty() &&
                     !(plain.contains(pattern.name) &&
                       pattern.params.empty()));
                if (!changeable) {
                    continue;
                }
                FunctionSignature::FnConflictPair pair;
                pair.source = source;
                pair.mutated = mutated;
                signature.fnConflictPairs.insert(pair);
                signature.fnMutatedPaths[mutated].insert({});
            }
        }
        signature.fnConflictProven = false;
    }
    if (returnCarries &&
        !signature.hasViewReturnSourceSummary()) {
        deriveConservativeViewReturnSource(signature);
    }
}

bool patternMayHoldFn(const ResolvedType& pattern,
                      const BorrowWalkContext& context) {
    return patternMayHoldFnIn(pattern, context, 0);
}

} // namespace workspace_detail

} // namespace claw::workspace
