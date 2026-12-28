#include "claw_driver/workspace/workspace_internal.h"

#include "claw_frontend/ast/ast.h"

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

namespace {

// Borrow provenance of a value inside a defining body, in
// two parallel forms: the collapsed set of parameter
// indices (counting `self` as 0 for a method) the value may
// borrow from at the declaration's own type parameters,
// and the symbolic source expression the importer
// re-evaluates per instantiation. An empty known set is a
// static value borrowing no owner; `unknown` means the
// collapsed walk cannot prove the set and the caller must
// stay conservative. `exprKnown` false means no equation
// could be recorded (a closure capture, an unnameable
// source); the collapsed set alone then decides, exactly
// as before equations travelled.
// One claim-effect key: a concrete root, a symbolic
// input claim, or a bound dispatch claimed through.
// The encoded form keys the live-claim maps; the
// structured form rebuilds the exported effect summary.
struct EffectKey {
    enum class Kind { Root, Param, Dispatch };
    Kind kind = Kind::Root;
    std::string root;
    std::tuple<std::string, size_t, int> dep{"", 0, 0};
    std::vector<FnClaimSummary> args;
    bool argsRecorded = false;
    ClaimEffectSummary::DispatchEffect dispatch;
    std::string encode() const;
};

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

struct Provenance {
    bool unknown = false;
    std::set<size_t> sources;
    // Static Pool roots this value may exclusively claim
    // (ViewSourceExpr::staticClaims), carried beside the
    // equation so the collapsed summary names them even
    // when no equation could be recorded.
    std::set<std::string> staticClaims;
    ViewSourceExpr expr;
    bool exprKnown = true;
    // Nested claim summary of this value (what calling
    // it, or a closure inside it, claims), and the claim
    // obtaining this value made, spelled at depth 1
    // with its live multiplicity per effect key. The
    // export walk derives both from the defining body
    // so they travel in the exported signature.
    FnClaimSummary claim;
    FnClaimSummary event;
    std::map<std::string, size_t> eventCounts;
    std::map<std::string, EffectKey> eventKeys;
    // Simultaneity pairs a call obtaining this value
    // already proved inside the callee (its exported
    // livePairs, resolved against these inputs): the
    // claim event recording this value adds them to
    // the enclosing body's effect summary unchanged.
    std::set<std::pair<EffectKey, EffectKey>> eventPairs;
};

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
                          bool sumEventCounts = false) {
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

// One tracked binding: its provenance plus its type pattern
// when the walk knows it. The pattern decides whose method
// a call resolves to and what dispatch term it records: a
// same-named method on an imported or generic receiver must
// never be proven from a local sibling's body, and a bound
// dispatch must name the contract that provided it.
struct EnvValue {
    Provenance prov;
    // Parameter index (self is 0) when this binding is a
    // parameter of the declaration being proven: a store
    // into its place is a store effect of the export.
    std::optional<size_t> paramIndex;
    std::string typeHead;
    std::string elemHead;
    std::optional<ResolvedType> typePattern;
    // Claim effects this binding's value holds live
    // (the event that created it), by encoded effect
    // key, released at the binding's last use.
    std::map<std::string, size_t> liveClaims;
    std::map<std::string, EffectKey> liveClaimKeys;
};

using ProvenanceEnv = std::unordered_map<std::string, EnvValue>;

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

// Syntactic body walk proving which parameters a carrier
// return may borrow from, so an exported signature can
// carry the exact may-set (`view_of` borrows its argument,
// a branch merge borrows both parameters, `label` borrows
// nothing) instead of the conservative signature derivation
// that keeps every borrow-typed input borrowed, plus the
// symbolic equation behind that set. Anything the walk
// cannot classify is `unknown` collapsed and falls back to
// the conservative derivation; it never guesses a source.
// In particular a method call is only proven from a sibling
// body when the receiver's nominal type is known to be
// that sibling's impl type, a bound dispatch records the
// contract identity that provided the method, and a
// builtin view constructor is only receiver-sourced when
// the receiver type is the builtin one; every other call
// joins all candidate owners, which is a complete equation
// for a safe callee (it may only return a borrow of a
// borrow-typed input or a static).
class BodyProvenance {
public:
    explicit BodyProvenance(const BorrowWalkContext& context)
        : context(context), statics(context.statics),
          staticPools(context.staticPools),
          methods(context.methods), functions(context.functions) {}

    struct ProveResult {
        std::optional<std::set<size_t>> sources;
        std::set<std::vector<std::string>> selfPaths;
        std::set<std::string> staticClaims;
        std::optional<ViewSourceExpr> expr;
        std::map<size_t, FunctionSignature::StoreEffect>
            storeEffects;
        bool storeEffectsProven = false;
        FnClaimSummary claim;
        ClaimEffectSummary effects;
        // Plain-`fn` provenance conflict pairs and changed
        // owner places (integration batch 34), derived
        // from the same body walk.
        std::set<FunctionSignature::FnConflictPair>
            fnConflictPairs;
        std::map<size_t, std::set<std::vector<std::string>>>
            fnMutatedPaths;
        bool fnConflictProven = false;
        std::map<size_t, FnClaimSummary> storeClaimSummaries;
        bool storeClaimSummariesProven = false;
    };

    // Deterministic least fixpoint of nested claim
    // summaries and claim effects over every sibling
    // body in this module, so an exported maker's
    // summary travels in its signature exactly as a
    // local maker's summary is derived. Siblings are
    // visited in identity order; summaries union and
    // effects take elementwise maxima, so the result
    // does not depend on registry iteration order.
    void ensureClaimSummaries() {
        if (context.claimSummariesComputed ||
            context.claimSummariesComputing) {
            return;
        }
        context.claimSummariesComputing = true;
        std::vector<BorrowSibling> siblings;
        std::unordered_set<const FnDecl*> seen;
        for (const auto& [name, group] : context.functions) {
            (void)name;
            for (const BorrowSibling& sibling : group) {
                if (sibling.fn && sibling.fn->body &&
                    seen.insert(sibling.fn).second) {
                    siblings.push_back(sibling);
                }
            }
        }
        for (const auto& [name, group] : context.methods) {
            (void)name;
            for (const BorrowSibling& sibling : group) {
                if (sibling.fn && sibling.fn->body &&
                    seen.insert(sibling.fn).second) {
                    siblings.push_back(sibling);
                }
            }
        }
        std::sort(siblings.begin(), siblings.end(),
                  [](const BorrowSibling& a,
                     const BorrowSibling& b) {
                      if (a.identity != b.identity) {
                          return a.identity < b.identity;
                      }
                      if (a.contractIdentity !=
                          b.contractIdentity) {
                          return a.contractIdentity <
                              b.contractIdentity;
                      }
                      if (a.implType != b.implType) {
                          return a.implType < b.implType;
                      }
                      return a.fn < b.fn;
                  });
        for (const BorrowSibling& sibling : siblings) {
            context.claimSummariesByDecl.try_emplace(sibling.fn);
            context.claimEffectsByDecl.try_emplace(sibling.fn);
        }
        for (int pass = 0; pass < 32; ++pass) {
            bool changed = false;
            for (const BorrowSibling& sibling : siblings) {
                BodyProvenance walk(context);
                const ProveResult proven =
                    walk.proveSibling(sibling);
                FnClaimSummary& summary =
                    context.claimSummariesByDecl[sibling.fn];
                FnClaimSummary merged = summary;
                unionClaimSummary(merged, proven.claim);
                if (!(merged == summary)) {
                    summary = merged;
                    changed = true;
                }
                ClaimEffectSummary& effects =
                    context.claimEffectsByDecl[sibling.fn];
                ClaimEffectSummary mergedEffects = effects;
                mergeClaimEffects(mergedEffects, proven.effects);
                if (!(mergedEffects == effects)) {
                    effects = mergedEffects;
                    changed = true;
                }
            }
            if (!changed) {
                break;
            }
        }
        context.claimSummariesComputing = false;
        context.claimSummariesComputed = true;
    }

    static void mergeClaimEffects(ClaimEffectSummary& into,
                                  const ClaimEffectSummary& from) {
        into.unknown = into.unknown || from.unknown;
        for (const auto& [root, liveMax] : from.rootLiveMax) {
            size_t& stored = into.rootLiveMax[root];
            stored = std::max(stored, liveMax);
        }
        for (const auto& [dep, liveMax] : from.paramLiveMax) {
            size_t& stored = into.paramLiveMax[dep];
            stored = std::max(stored, liveMax);
        }
        for (const auto& [dep, argLists] : from.paramArgs) {
            auto& stored = into.paramArgs[dep];
            for (const auto& argList : argLists) {
                bool found = false;
                for (const auto& existing : stored) {
                    if (existing.size() == argList.size() &&
                        std::equal(existing.begin(),
                                   existing.end(),
                                   argList.begin())) {
                        found = true;
                        break;
                    }
                }
                if (!found) {
                    stored.push_back(argList);
                }
            }
        }
        into.livePairs.insert(from.livePairs.begin(),
                              from.livePairs.end());
        for (const auto& effect : from.dispatches) {
            EffectKey key;
            key.kind = EffectKey::Kind::Dispatch;
            key.dispatch = effect;
            const std::string encoded = key.encode();
            bool found = false;
            for (auto& existing : into.dispatches) {
                EffectKey existingKey;
                existingKey.kind = EffectKey::Kind::Dispatch;
                existingKey.dispatch = existing;
                if (existingKey.encode() == encoded) {
                    existing.liveMax = std::max(
                        existing.liveMax, effect.liveMax);
                    found = true;
                    break;
                }
            }
            if (!found) {
                into.dispatches.push_back(effect);
            }
        }
        std::sort(into.dispatches.begin(), into.dispatches.end(),
                  [](const ClaimEffectSummary::DispatchEffect& a,
                     const ClaimEffectSummary::DispatchEffect& b) {
                      EffectKey ka;
                      ka.kind = EffectKey::Kind::Dispatch;
                      ka.dispatch = a;
                      EffectKey kb;
                      kb.kind = EffectKey::Kind::Dispatch;
                      kb.dispatch = b;
                      return ka.encode() < kb.encode();
                  });
    }

    ProveResult proveExported(const FnDecl& fn,
                              const std::string& selfType,
                              const FunctionSignature& signature) {
        Frame frame;
        frame.typeParams = signature.typeParams;
        frame.bounds = signature.bounds;
        frame.selfType = selfType;
        if (signature.receiverType.has_value()) {
            frame.selfPattern =
                stripPatternView(*signature.receiverType);
        }
        return prove(fn, frame, signature.paramTypes);
    }

    ProveResult proveSibling(const BorrowSibling& sibling) {
        Frame frame;
        frame.typeParams = sibling.typeParams;
        frame.bounds = sibling.bounds;
        frame.selfType = sibling.implType;
        if (sibling.receiverPattern.has_value()) {
            frame.selfPattern =
                stripPatternView(*sibling.receiverPattern);
        }
        return prove(*sibling.fn, frame, sibling.paramPatterns);
    }

    // A sibling generic forwarded at a concrete
    // instantiation (`helper` calling `run_arm(h)` with
    // `h: Holder`): re-prove its body with the type
    // parameters bound from the call's actual patterns,
    // so the bound dispatch inside resolves to the
    // admitted implementation exactly as sema
    // re-evaluates the forwarded equation. Proving
    // only the generic body left the dispatch store
    // unrecorded in the exported summary, and an
    // imported maker/helper pair let `go` read the
    // stale buffer / a claimer panic beside a live
    // handle (integrasi43 audit). Bindings that stay
    // generic keep the bound, remapped to the caller's
    // parameter name.
    ProveResult proveSiblingAt(
        const BorrowSibling& sibling,
        const std::optional<ResolvedType>& receiverPattern,
        const std::vector<std::optional<ResolvedType>>&
            argPatterns) {
        if (sibling.typeParams.empty()) {
            return proveSibling(sibling);
        }
        std::unordered_map<std::string, ResolvedType>
            bindings;
        const std::function<void(const ResolvedType&,
                                 const ResolvedType&)>
            unify = [&](const ResolvedType& pattern,
                        const ResolvedType& actual) {
                if (pattern.isGeneric &&
                    std::find(sibling.typeParams.begin(),
                              sibling.typeParams.end(),
                              pattern.name) !=
                        sibling.typeParams.end()) {
                    bindings.try_emplace(
                        pattern.name, stripPatternView(actual));
                    return;
                }
                const size_t count = std::min(
                    pattern.params.size(), actual.params.size());
                for (size_t i = 0; i < count; ++i) {
                    unify(pattern.params[i], actual.params[i]);
                }
            };
        if (sibling.receiverPattern.has_value() &&
            receiverPattern.has_value()) {
            unify(*sibling.receiverPattern, *receiverPattern);
        }
        for (size_t i = 0;
             i < sibling.paramPatterns.size() &&
             i < argPatterns.size();
             ++i) {
            if (argPatterns[i].has_value()) {
                unify(sibling.paramPatterns[i],
                      *argPatterns[i]);
            }
        }
        if (bindings.empty()) {
            return proveSibling(sibling);
        }
        Frame frame;
        for (const std::string& param : sibling.typeParams) {
            const auto found = bindings.find(param);
            if (found == bindings.end()) {
                frame.typeParams.push_back(param);
            } else if (found->second.isGeneric) {
                frame.typeParams.push_back(found->second.name);
            }
        }
        for (BoundInfo bound : sibling.bounds) {
            const auto found = bindings.find(bound.param);
            if (found != bindings.end()) {
                if (!found->second.isGeneric) {
                    continue;
                }
                bound.param = found->second.name;
            }
            for (ResolvedType& arg : bound.contractArgs) {
                arg = substituteType(arg, bindings);
            }
            frame.bounds.push_back(std::move(bound));
        }
        frame.selfType = sibling.implType;
        if (sibling.receiverPattern.has_value()) {
            frame.selfPattern = stripPatternView(
                substituteType(*sibling.receiverPattern,
                               bindings));
            if (!frame.selfPattern->isGeneric) {
                frame.selfType = frame.selfPattern->name;
            }
        }
        std::vector<ResolvedType> patterns;
        for (const ResolvedType& pattern :
             sibling.paramPatterns) {
            patterns.push_back(
                substituteType(pattern, bindings));
        }
        return prove(*sibling.fn, frame, patterns);
    }

private:
    struct Frame {
        std::vector<std::string> typeParams;
        std::vector<BoundInfo> bounds;
        std::string selfType;
        std::optional<ResolvedType> selfPattern;
        std::optional<ResolvedType> returnPattern;
        std::vector<std::string> paramNames;
    };

    const BorrowWalkContext& context;
    const std::unordered_set<std::string>& statics;
    const std::unordered_set<std::string>& staticPools;
    const BorrowSiblingRegistry& methods;
    const BorrowSiblingRegistry& functions;
    std::unordered_set<const FnDecl*> visiting;
    // Previous fixpoint iteration's set per declaration,
    // read when a recursive sibling call closes a cycle.
    std::unordered_map<const FnDecl*, std::set<size_t>> cycleCache;
    std::vector<Frame> frames;
    int provingDepth = 0;
    // Store effects accumulated for the declaration whose
    // body compute() is walking; saved/restored around
    // nested sibling proofs.
    std::map<size_t, FunctionSignature::StoreEffect>
        currentStoreEffects;
    bool currentStoreUnknown = false;

    // Claim-effect tracking for the body being walked:
    // the maximum simultaneously live claims per effect
    // key, plus claims stored into a place that escapes
    // the frame (live for the rest of the body). One
    // tracker per compute() frame, so a sibling body
    // walked for its borrow equation never leaks its
    // effects into the caller except through its own
    // effect summary applied at the call.
    struct EffectTracker {
        ClaimEffectSummary effects;
        std::map<std::string, size_t> escapingLive;
        std::map<std::string, EffectKey> escapingKeys;
    };
    std::vector<EffectTracker> effectStack;
    int suppressEffects = 0;
    // Claim roots a closure body claims when called,
    // collected while its summary is derived (effects
    // suppressed): a scalar-returning claimer claims at
    // depth 1 exactly as a handle-returning one does,
    // including a discarded claim statement in a block
    // body. Each sink records only at its own suppress
    // level, so a nested closure's claim stays the
    // nested closure's.
    struct ClosureClaimSink {
        int level = 0;
        std::set<std::string> roots;
    };
    std::vector<ClosureClaimSink> closureClaimSinks;
    // Plain-`fn` provenance pair events for the body
    // being walked: a closure value may be called
    // (use), may leave the frame (escape), or its owner
    // place may change (mutation), each with the branch
    // path and loop nesting it sits in. A mutation
    // before a compatible use, in a shared loop, or
    // anywhere compatible with an escape is a conflict
    // pair of the exported signature.
    struct PairEvent {
        enum class Kind { Use, Escape, Mutation };
        Kind kind = Kind::Use;
        std::set<size_t> sources;
        bool unknownSource = false;
        size_t mutated = 0;
        std::vector<std::string> path;
        size_t sequence = 0;
        std::vector<std::tuple<const void*, size_t,
                               std::vector<const void*>>>
            branches;
        std::vector<const void*> loops;
    };
    struct PairTracker {
        std::vector<PairEvent> events;
        std::set<FunctionSignature::FnConflictPair> direct;
        std::map<size_t, std::set<std::vector<std::string>>>
            mutatedPaths;
        bool unknown = false;
        size_t sequence = 0;
    };
    std::vector<PairTracker> pairStack;
    std::vector<std::tuple<const void*, size_t,
                           std::vector<const void*>>>
        pairBranches;
    std::vector<const void*> pairLoops;

    bool pairActive() const {
        return !pairStack.empty() && suppressEffects == 0;
    }
    void recordPairEvent(PairEvent event) {
        if (!pairActive()) {
            return;
        }
        event.sequence = pairStack.back().sequence++;
        event.branches = pairBranches;
        event.loops = pairLoops;
        pairStack.back().events.push_back(std::move(event));
    }
    bool pairValueMayHoldFn(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern) const {
        // A scalar result of calling a closure carries
        // the closure's sources in its provenance, but
        // it is not a closure value: returning it does
        // not escape the closure. The pattern decides
        // when it is known.
        if (pattern.has_value()) {
            return patternMayHoldFn(*pattern);
        }
        return !prov.sources.empty() || prov.unknown;
    }
    void recordPairUse(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern) {
        if (!pairActive() || !pairValueMayHoldFn(prov, pattern)) {
            return;
        }
        PairEvent event;
        event.kind = PairEvent::Kind::Use;
        event.sources = prov.sources;
        event.unknownSource = prov.unknown &&
            prov.sources.empty() &&
            (!pattern.has_value() || patternMayHoldFn(*pattern));
        recordPairEvent(std::move(event));
    }
    void recordPairEscape(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern) {
        if (!pairActive() || !pairValueMayHoldFn(prov, pattern)) {
            return;
        }
        PairEvent event;
        event.kind = PairEvent::Kind::Escape;
        event.sources = prov.sources;
        event.unknownSource = prov.unknown &&
            prov.sources.empty() &&
            (!pattern.has_value() || patternMayHoldFn(*pattern));
        recordPairEvent(std::move(event));
    }
    static std::vector<std::string> placePathOf(
        const Expr* expr) {
        std::vector<std::string> reversed;
        while (expr) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(expr)) {
                reversed.push_back(member->member);
                expr = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(expr)) {
                reversed.push_back("[]");
                expr = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(expr)) {
                expr = borrow->target.get();
            } else {
                break;
            }
        }
        return {reversed.rbegin(), reversed.rend()};
    }
    void recordPairMutationPlace(
        const Expr* place, ProvenanceEnv& env,
        const std::vector<std::string>& extraPath = {}) {
        if (!pairActive() || !place) {
            return;
        }
        const std::string root = placeRootName(place);
        const auto found = env.find(root);
        if (root.empty() || found == env.end() ||
            !found->second.paramIndex.has_value()) {
            return;
        }
        PairEvent event;
        event.kind = PairEvent::Kind::Mutation;
        event.mutated = *found->second.paramIndex;
        event.path = placePathOf(place);
        event.path.insert(event.path.end(), extraPath.begin(),
                          extraPath.end());
        pairStack.back().mutatedPaths[event.mutated].insert(
            event.path);
        recordPairEvent(std::move(event));
    }
    void recordPairDirect(
        const Provenance& sourceProv,
        const std::optional<ResolvedType>& sourcePattern,
        const Expr* mutatedPlace, ProvenanceEnv& env,
        const std::vector<std::string>& extraPath = {}) {
        if (!pairActive() || !mutatedPlace) {
            return;
        }
        const std::string root = placeRootName(mutatedPlace);
        const auto found = env.find(root);
        if (root.empty() || found == env.end() ||
            !found->second.paramIndex.has_value()) {
            return;
        }
        if (sourceProv.unknown && sourceProv.sources.empty() &&
            pairValueMayHoldFn(sourceProv, sourcePattern)) {
            pairStack.back().unknown = true;
        }
        std::vector<std::string> path = placePathOf(mutatedPlace);
        path.insert(path.end(), extraPath.begin(),
                    extraPath.end());
        for (const size_t source : sourceProv.sources) {
            FunctionSignature::FnConflictPair pair;
            pair.source = source;
            pair.mutated = *found->second.paramIndex;
            pair.mutatedPath = path;
            pairStack.back().direct.insert(pair);
        }
    }
    static bool pairPatternChangeable(
        const std::optional<ResolvedType>& pattern) {
        if (!pattern.has_value()) {
            return true;
        }
        if (pattern->viewKind == "ref mut" ||
            pattern->isGeneric) {
            return true;
        }
        if (!pattern->viewKind.empty()) {
            return false;
        }
        static const std::unordered_set<std::string> plain = {
            "Int8", "Int16", "Int32", "Int64", "Int128",
            "UInt8", "UInt16", "UInt32", "UInt64", "UInt128",
            "Float16", "Float32", "Float64", "Float128",
            "USize", "ISize", "Bool", "Char", "Unit"};
        return !(plain.contains(pattern->name) &&
                 pattern->params.empty());
    }
    // A callee with a proven pair summary: compose its
    // pairs and changed places over this call's inputs.
    void recordPairProvenCall(
        const std::set<FunctionSignature::FnConflictPair>& pairs,
        const std::map<size_t,
                       std::set<std::vector<std::string>>>&
            mutatedPaths,
        const std::vector<Provenance>& inputs,
        const std::vector<const Expr*>& places,
        const std::vector<std::optional<ResolvedType>>& patterns,
        ProvenanceEnv& env) {
        if (!pairActive()) {
            return;
        }
        for (const auto& pair : pairs) {
            if (pair.source >= inputs.size() ||
                pair.mutated >= places.size()) {
                pairStack.back().unknown = true;
                continue;
            }
            recordPairDirect(
                inputs[pair.source],
                pair.source < patterns.size()
                    ? patterns[pair.source]
                    : std::nullopt,
                places[pair.mutated], env, pair.mutatedPath);
        }
        for (const auto& [input, paths] : mutatedPaths) {
            if (input >= places.size()) {
                pairStack.back().unknown = true;
                continue;
            }
            for (const auto& path : paths) {
                recordPairMutationPlace(places[input], env, path);
            }
        }
        for (size_t i = 0; i < inputs.size(); ++i) {
            recordPairUse(inputs[i],
                          i < patterns.size() ? patterns[i]
                                              : std::nullopt);
        }
    }
    // A callee with no proven summary (contract dispatch,
    // closure value, foreign, unproven import): it may
    // call or keep every closure input and change every
    // changeable input.
    void recordPairUnknownCall(
        const std::vector<Provenance>& inputs,
        const std::vector<const Expr*>& places,
        const std::vector<std::optional<ResolvedType>>& patterns,
        ProvenanceEnv& env, size_t escapeFrom = 0) {
        if (!pairActive()) {
            return;
        }
        for (size_t s = 0; s < inputs.size(); ++s) {
            const auto pattern =
                s < patterns.size() ? patterns[s] : std::nullopt;
            if (!pairValueMayHoldFn(inputs[s], pattern)) {
                continue;
            }
            recordPairUse(inputs[s], pattern);
            // A closure callee (input 0 of a closure call)
            // is called, not kept: only argument inputs
            // may escape into an unknown callee.
            if (s >= escapeFrom) {
                recordPairEscape(inputs[s], pattern);
            }
            for (size_t m = 0; m < inputs.size(); ++m) {
                const auto mutatedPattern =
                    m < patterns.size() ? patterns[m]
                                        : std::nullopt;
                if (m < places.size() && places[m] &&
                    pairPatternChangeable(mutatedPattern)) {
                    recordPairDirect(inputs[s], pattern,
                                     places[m], env);
                }
            }
        }
        for (size_t m = 0; m < inputs.size(); ++m) {
            const auto pattern =
                m < patterns.size() ? patterns[m] : std::nullopt;
            if (m < places.size() && places[m] &&
                pairPatternChangeable(pattern)) {
                recordPairMutationPlace(places[m], env);
            }
        }
    }
    void finalizePairTracker(ProveResult& result) {
        if (pairStack.empty()) {
            return;
        }
        PairTracker tracker = std::move(pairStack.back());
        pairStack.pop_back();
        result.fnMutatedPaths = tracker.mutatedPaths;
        result.fnConflictPairs = tracker.direct;
        bool unknown = tracker.unknown;
        const auto branchCompatible =
            [](const PairEvent& left, const PairEvent& right) {
                std::set<const void*> sharedLoops;
                for (const void* loop : left.loops) {
                    if (std::find(right.loops.begin(),
                                  right.loops.end(),
                                  loop) != right.loops.end()) {
                        sharedLoops.insert(loop);
                    }
                }
                for (const auto& [group, branch, loops] :
                     left.branches) {
                    for (const auto& [otherGroup, otherBranch,
                                       otherLoops] :
                         right.branches) {
                        (void)otherLoops;
                        if (group != otherGroup ||
                            branch == otherBranch) {
                            continue;
                        }
                        bool insideSharedLoop = false;
                        for (const void* loop : loops) {
                            insideSharedLoop =
                                insideSharedLoop ||
                                sharedLoops.contains(loop);
                        }
                        if (!insideSharedLoop) {
                            return false;
                        }
                    }
                }
                return true;
            };
        for (const PairEvent& mutation : tracker.events) {
            if (mutation.kind != PairEvent::Kind::Mutation) {
                continue;
            }
            for (const PairEvent& other : tracker.events) {
                if (other.kind == PairEvent::Kind::Mutation) {
                    continue;
                }
                if (!branchCompatible(mutation, other)) {
                    continue;
                }
                bool sharedLoop = false;
                for (const void* loop : mutation.loops) {
                    sharedLoop = sharedLoop ||
                        std::find(other.loops.begin(),
                                  other.loops.end(), loop) !=
                            other.loops.end();
                }
                const bool ordered =
                    other.kind == PairEvent::Kind::Escape ||
                    mutation.sequence < other.sequence ||
                    sharedLoop;
                if (!ordered) {
                    continue;
                }
                if (other.unknownSource) {
                    unknown = true;
                    continue;
                }
                for (const size_t source : other.sources) {
                    FunctionSignature::FnConflictPair pair;
                    pair.source = source;
                    pair.mutated = mutation.mutated;
                    pair.mutatedPath = mutation.path;
                    result.fnConflictPairs.insert(pair);
                }
            }
        }
        for (const PairEvent& e : tracker.events) {
        }
        result.fnConflictProven = !unknown;
    }
    std::vector<int> suppressStack;
    int closureReturnDepth = 0;
    // Textual statement ordinals and last-use ordinal
    // per name in the body being walked, for releasing
    // a claim binding at its last use exactly as the
    // ownership checker's dataflow release does.
    std::unordered_map<const Stmt*, size_t> stmtOrdinals;
    std::unordered_map<std::string, size_t> lastUseOrdinals;
    size_t currentOrdinal = 0;
    std::vector<size_t> ordinalStack;
    std::vector<std::unordered_map<const Stmt*, size_t>>
        stmtOrdinalStack;
    std::vector<std::unordered_map<std::string, size_t>>
        lastUseOrdinalStack;

    const Frame& currentFrame() const {
        static const Frame empty;
        return frames.empty() ? empty : frames.back();
    }

    bool patternMayHoldFn(const ResolvedType& pattern) const {
        return patternMayHoldFnIn(pattern, context, 0);
    }

    FnClaimSummary siblingClaimSummary(
        const BorrowSibling& sibling) const {
        if (!context.claimSummariesComputed &&
            !context.claimSummariesComputing) {
            const_cast<BodyProvenance*>(this)
                ->ensureClaimSummaries();
        }
        const auto found =
            context.claimSummariesByDecl.find(sibling.fn);
        return found != context.claimSummariesByDecl.end()
            ? found->second
            : FnClaimSummary{};
    }

    ClaimEffectSummary siblingClaimEffects(
        const BorrowSibling& sibling) const {
        if (!context.claimSummariesComputed &&
            !context.claimSummariesComputing) {
            const_cast<BodyProvenance*>(this)
                ->ensureClaimSummaries();
        }
        const auto found =
            context.claimEffectsByDecl.find(sibling.fn);
        return found != context.claimEffectsByDecl.end()
            ? found->second
            : ClaimEffectSummary{};
    }

    // The claim obtaining a value with this summary
    // makes when called once, as event counts: concrete
    // roots, symbolic input claims, dispatch terms.
    static void eventFromSummary(
        const FnClaimSummary& summary, Provenance& prov,
        const std::vector<FnClaimSummary>& inputs = {}) {
        prov.event = FnClaimSummary{};
        if (summary.unknown) {
            prov.event = unknownClaimSummary();
            return;
        }
        if (const auto pathIt = summary.claims.find("");
            pathIt != summary.claims.end()) {
            if (const auto depthIt = pathIt->second.find(1);
                depthIt != pathIt->second.end() &&
                !depthIt->second.empty()) {
                prov.event.claims[""][1] = depthIt->second;
                for (const std::string& root : depthIt->second) {
                    EffectKey key;
                    key.kind = EffectKey::Kind::Root;
                    key.root = root;
                    addEventCount(prov, key, 1);
                }
            }
        }
        if (const auto pathIt = summary.paramDeps.find("");
            pathIt != summary.paramDeps.end()) {
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                const auto found = pathIt->second.find(depDepth);
                if (found == pathIt->second.end()) {
                    continue;
                }
                for (auto dep : found->second) {
                    if (depDepth == 0 &&
                        !dep.placeholderId.empty() &&
                        dep.args.empty() && dep.delta == 0) {
                        dep.identityPlaceholder = false;
                        dep.args = inputs;
                    }
                    prov.event.paramDeps[""][1].insert(dep);
                    EffectKey key;
                    key.kind = EffectKey::Kind::Param;
                    key.dep = {dep.path, dep.input,
                               dep.delta + 1};
                    key.args = dep.args;
                    key.argsRecorded = dep.delta + 1 >= 1;
                    addEventCount(prov, key, 1);
                }
            }
        }
        if (const auto pathIt = summary.callDeps.find("");
            pathIt != summary.callDeps.end()) {
            std::set<FnClaimSummary::ClaimDep> deps;
            for (const size_t depDepth : {size_t{0}, size_t{1}}) {
                if (const auto found =
                        pathIt->second.find(depDepth);
                    found != pathIt->second.end()) {
                    deps.insert(found->second.begin(),
                                found->second.end());
                }
            }
            if (!deps.empty()) {
                const FnClaimSummary composed =
                    applyClaimCallDeps(deps, inputs);
                if (composed.unknown) {
                    prov.event.unknown = true;
                }
                unionClaimSummary(prov.event, composed);
                if (const auto composedIt =
                        composed.claims.find("");
                    composedIt != composed.claims.end()) {
                    if (const auto depthIt =
                            composedIt->second.find(1);
                        depthIt != composedIt->second.end()) {
                        for (const std::string& root :
                             depthIt->second) {
                            EffectKey key;
                            key.kind = EffectKey::Kind::Root;
                            key.root = root;
                            addEventCount(prov, key, 1);
                        }
                    }
                }
                if (const auto composedIt =
                        composed.paramDeps.find("");
                    composedIt != composed.paramDeps.end()) {
                    if (const auto depthIt =
                            composedIt->second.find(1);
                        depthIt != composedIt->second.end()) {
                        for (const auto& dep :
                             depthIt->second) {
                            EffectKey key;
                            key.kind =
                                EffectKey::Kind::Param;
                            key.dep = {dep.path, dep.input,
                                       dep.delta + 1};
                            addEventCount(prov, key, 1);
                        }
                    }
                }
            }
        }
        for (auto term : summary.dispatches) {
            if (term.onlyDepth == 0 || term.onlyDepth == 1) {
                term.onlyDepth = 1;
                // This call is the dispatch result's
                // invocation: record its arguments so
                // the importer's resolution composes
                // the returned value's call
                // dependencies with them. The callee
                // place was already extracted, so the
                // term's value path is spent.
                term.path.clear();
                if (!term.callArgs.has_value()) {
                    term.callArgs = inputs;
                }
                prov.event.dispatches.push_back(term);
                EffectKey key;
                key.kind = EffectKey::Kind::Dispatch;
                key.dispatch.term = term;
                key.dispatch.depth = 1;
                key.dispatch.liveMax = 1;
                addEventCount(prov, key, 1);
            }
        }
    }

    // The claim a call with these effects makes, applied
    // to the actual input summaries: concrete roots,
    // input claims resolved to roots or symbolic deps,
    // and dispatch effects, each with its live maximum.
    void eventFromEffects(const ClaimEffectSummary& effects,
                          const std::vector<Provenance>& inputs,
                          const std::unordered_map<
                              std::string, ResolvedType>& bindings,
                          Provenance& prov) const {
        prov.event = FnClaimSummary{};
        if (effects.unknown) {
            prov.event = unknownClaimSummary();
            return;
        }
        for (const auto& [root, liveMax] : effects.rootLiveMax) {
            prov.event.claims[""][1].insert(root);
            EffectKey key;
            key.kind = EffectKey::Kind::Root;
            key.root = root;
            addEventCount(prov, key, liveMax);
        }
        for (const auto& [dep, liveMax] : effects.paramLiveMax) {
            const auto& [path, input, delta] = dep;
            if (input >= inputs.size()) {
                prov.event.unknown = true;
                continue;
            }
            const FnClaimSummary place =
                claimSummaryAtPath(inputs[input].claim, path);
            if (place.unknown) {
                prov.event.unknown = true;
            }
            bool resolvedAny = false;
            if (const auto pathIt = place.claims.find("");
                pathIt != place.claims.end()) {
                if (const auto depthIt = pathIt->second.find(
                        static_cast<size_t>(delta));
                    depthIt != pathIt->second.end()) {
                    for (const std::string& root : depthIt->second) {
                        resolvedAny = true;
                        prov.event.claims[""][1].insert(root);
                        EffectKey key;
                        key.kind = EffectKey::Kind::Root;
                        key.root = root;
                        addEventCount(prov, key, liveMax);
                    }
                }
            }
            if (const auto pathIt = place.paramDeps.find("");
                pathIt != place.paramDeps.end()) {
                for (const size_t depDepth :
                     {size_t{0}, static_cast<size_t>(delta)}) {
                    const auto found = pathIt->second.find(depDepth);
                    if (found == pathIt->second.end()) {
                        continue;
                    }
                    for (auto innerDep : found->second) {
                        resolvedAny = true;
                        const std::string innerPath =
                            innerDep.path;
                        const size_t inner = innerDep.input;
                        const int innerDelta = innerDep.delta;
                        innerDep.delta =
                            delta + innerDelta - 1;
                        EffectKey key;
                        key.kind = EffectKey::Kind::Param;
                        key.dep = {innerPath, inner,
                                   delta + innerDelta};
                        if (innerDep.args.empty() &&
                            innerDep.identityPlaceholder) {
                            // The input is a parameter seed
                            // itself (`call_with2(g, f)`
                            // forwarding to
                            // `call_with(g, f)`, or a method
                            // forwarding its dispatch
                            // parameter, whose seed index is
                            // shifted by `self`): invoking
                            // it with the recorded
                            // arguments is invoking the
                            // seed with them, substituted
                            // into this namespace, whatever
                            // index the seed carries here.
                            // Dropping them exported a
                            // dispatch invoked with nothing.
                            const auto argsIt =
                                effects.paramArgs.find(dep);
                            if (argsIt !=
                                    effects.paramArgs.end() &&
                                !argsIt->second.empty()) {
                                std::vector<FnClaimSummary>
                                    inputSummaries;
                                for (const Provenance& inputProv :
                                     inputs) {
                                    inputSummaries.push_back(
                                        inputProv.claim);
                                }
                                for (const FnClaimSummary& arg :
                                     argsIt->second.front()) {
                                    innerDep.args.push_back(
                                        applyClaimSummary(
                                            arg, inputSummaries,
                                            &bindings));
                                }
                                key.args = innerDep.args;
                                key.argsRecorded = true;
                            }
                        }
                        prov.event.paramDeps[""][1].insert(
                            std::move(innerDep));
                        addEventCount(prov, key, liveMax);
                    }
                }
            }
            if (const auto pathIt = place.callDeps.find("");
                pathIt != place.callDeps.end()) {
                // The input value claims through its own
                // call arguments (`call_with(g, f)`
                // invoking the dispatch input with the
                // claiming input): compose with the
                // invocation arguments recorded on the
                // effect dependency, substituted with
                // the actual inputs.
                std::set<FnClaimSummary::ClaimDep> deps;
                for (const size_t depDepth :
                     {size_t{0}, static_cast<size_t>(delta)}) {
                    if (const auto found =
                            pathIt->second.find(depDepth);
                        found != pathIt->second.end()) {
                        deps.insert(found->second.begin(),
                                    found->second.end());
                    }
                }
                const auto argsIt = effects.paramArgs.find(dep);
                if (!deps.empty() &&
                    argsIt != effects.paramArgs.end()) {
                    std::vector<FnClaimSummary> inputSummaries;
                    for (const Provenance& inputProv : inputs) {
                        inputSummaries.push_back(
                            inputProv.claim);
                    }
                    for (const auto& argList : argsIt->second) {
                        std::vector<FnClaimSummary>
                            invocationArgs;
                        for (const FnClaimSummary& arg :
                             argList) {
                            invocationArgs.push_back(
                                applyClaimSummary(
                                    arg, inputSummaries,
                                    &bindings));
                        }
                        const FnClaimSummary composed =
                            applyClaimCallDeps(
                                deps, invocationArgs);
                        if (composed.unknown) {
                            prov.event.unknown = true;
                        }
                        resolvedAny = true;
                        unionClaimSummary(prov.event, composed);
                        if (const auto composedIt =
                                composed.claims.find("");
                            composedIt !=
                            composed.claims.end()) {
                            if (const auto depthIt =
                                    composedIt->second.find(1);
                                depthIt !=
                                composedIt->second.end()) {
                                for (const std::string& root :
                                     depthIt->second) {
                                    EffectKey key;
                                    key.kind =
                                        EffectKey::Kind::Root;
                                    key.root = root;
                                    addEventCount(prov, key,
                                                  liveMax);
                                }
                            }
                        }
                        if (const auto composedIt =
                                composed.paramDeps.find("");
                            composedIt !=
                            composed.paramDeps.end()) {
                            if (const auto depthIt =
                                    composedIt->second.find(1);
                                depthIt !=
                                composedIt->second.end()) {
                                for (const auto& innerDep :
                                     depthIt->second) {
                                    EffectKey key;
                                    key.kind =
                                        EffectKey::Kind::Param;
                                    key.dep = {innerDep.path,
                                               innerDep.input,
                                               innerDep.delta +
                                                   1};
                                    key.args = innerDep.args;
                                    key.argsRecorded = true;
                                    addEventCount(prov, key,
                                                  liveMax);
                                }
                            }
                        }
                        for (const auto& term :
                             composed.dispatches) {
                            EffectKey key;
                            key.kind =
                                EffectKey::Kind::Dispatch;
                            key.dispatch.term = term;
                            key.dispatch.depth = 1;
                            key.dispatch.liveMax = liveMax;
                            addEventCount(prov, key, liveMax);
                        }
                    }
                }
            }
            for (auto term : place.dispatches) {
                if (!term.path.empty()) {
                    continue;
                }
                if (term.onlyDepth == 0 ||
                    term.onlyDepth ==
                        static_cast<size_t>(delta)) {
                    resolvedAny = true;
                    term.onlyDepth = 1;
                    term.depthDelta += 1 - delta;
                    term.path.clear();
                    if (!term.callArgs.has_value()) {
                        const auto argsIt =
                            effects.paramArgs.find(dep);
                        if (argsIt != effects.paramArgs.end() &&
                            !argsIt->second.empty()) {
                            std::vector<FnClaimSummary>
                                inputSummaries;
                            for (const Provenance& inputProv :
                                 inputs) {
                                inputSummaries.push_back(
                                    inputProv.claim);
                            }
                            std::vector<FnClaimSummary>
                                invocationArgs;
                            for (const FnClaimSummary& arg :
                                 argsIt->second.front()) {
                                invocationArgs.push_back(
                                    applyClaimSummary(
                                        arg, inputSummaries,
                                        &bindings));
                            }
                            term.callArgs =
                                std::move(invocationArgs);
                        }
                    }
                    prov.event.dispatches.push_back(term);
                    EffectKey key;
                    key.kind = EffectKey::Kind::Dispatch;
                    key.dispatch.term = term;
                    key.dispatch.depth = 1;
                    key.dispatch.liveMax = liveMax;
                    addEventCount(prov, key, liveMax);
                }
            }
            if (!resolvedAny && place.hasClaims()) {
                prov.event.unknown = true;
            }
        }
        std::vector<FnClaimSummary> inputSummaries;
        for (const Provenance& input : inputs) {
            inputSummaries.push_back(input.claim);
        }
        for (const auto& effect : effects.dispatches) {
            auto term = effect.term;
            for (FnClaimSummary& input : term.inputs) {
                input = applyClaimSummary(input, inputSummaries,
                                          &bindings);
            }
            term.receiverType =
                substituteType(term.receiverType, bindings);
            for (ResolvedType& arg : term.contractArgs) {
                arg = substituteType(arg, bindings);
            }
            EffectKey key;
            key.kind = EffectKey::Kind::Dispatch;
            key.dispatch.term = term;
            key.dispatch.depth = effect.depth;
            key.dispatch.liveMax = effect.liveMax;
            addEventCount(prov, key, effect.liveMax);
            if (effect.depth == 0) {
                // The immediate claim obtaining the
                // dispatch result.
                term.path.clear();
                term.onlyDepth = 1;
                term.depthDelta = 0;
                term.effect = true;
                prov.event.dispatches.push_back(std::move(term));
            }
        }
        // Simultaneity pairs resolve against the actual
        // inputs exactly as the maxima above do: a held
        // input key (depth delta 0) names the claim
        // obtaining that argument value, an input claim
        // names its roots/dependencies/dispatches, and
        // two distinct callee keys resolving to one key
        // here are two simultaneous claims of it.
        const auto resolveKey =
            [&](const ClaimEffectSummary::Key& summaryKey) {
                std::vector<EffectKey> resolved;
                if (summaryKey.kind ==
                    ClaimEffectSummary::Key::Kind::Root) {
                    EffectKey key;
                    key.kind = EffectKey::Kind::Root;
                    key.root = summaryKey.root;
                    resolved.push_back(key);
                    return resolved;
                }
                if (summaryKey.kind ==
                    ClaimEffectSummary::Key::Kind::Dispatch) {
                    auto term = summaryKey.dispatch.term;
                    for (FnClaimSummary& input : term.inputs) {
                        input = applyClaimSummary(
                            input, inputSummaries, &bindings);
                    }
                    term.receiverType = substituteType(
                        term.receiverType, bindings);
                    for (ResolvedType& arg :
                         term.contractArgs) {
                        arg = substituteType(arg, bindings);
                    }
                    EffectKey key;
                    key.kind = EffectKey::Kind::Dispatch;
                    key.dispatch.term = term;
                    key.dispatch.depth =
                        summaryKey.dispatch.depth;
                    key.dispatch.liveMax = 1;
                    resolved.push_back(key);
                    return resolved;
                }
                const auto& [path, input, delta] =
                    summaryKey.dep;
                if (input >= inputs.size() || delta < 0) {
                    return resolved;
                }
                if (delta == 0) {
                    for (const auto& [encoded, key] :
                         inputs[input].eventKeys) {
                        (void)encoded;
                        resolved.push_back(key);
                    }
                    return resolved;
                }
                const FnClaimSummary place =
                    claimSummaryAtPath(inputs[input].claim,
                                       path);
                if (place.unknown) {
                    return resolved;
                }
                if (const auto pathIt = place.claims.find("");
                    pathIt != place.claims.end()) {
                    if (const auto depthIt =
                            pathIt->second.find(
                                static_cast<size_t>(delta));
                        depthIt != pathIt->second.end()) {
                        for (const std::string& root :
                             depthIt->second) {
                            EffectKey key;
                            key.kind = EffectKey::Kind::Root;
                            key.root = root;
                            resolved.push_back(key);
                        }
                    }
                }
                if (const auto pathIt =
                        place.paramDeps.find("");
                    pathIt != place.paramDeps.end()) {
                    for (const size_t depDepth :
                         {size_t{0},
                          static_cast<size_t>(delta)}) {
                        const auto found =
                            pathIt->second.find(depDepth);
                        if (found == pathIt->second.end()) {
                            continue;
                        }
                        for (const auto& innerDep :
                             found->second) {
                            EffectKey key;
                            key.kind = EffectKey::Kind::Param;
                            key.dep = {innerDep.path,
                                       innerDep.input,
                                       delta + innerDep.delta};
                            resolved.push_back(key);
                        }
                    }
                }
                for (auto term : place.dispatches) {
                    if (!term.path.empty() ||
                        !term.resultPath.empty()) {
                        continue;
                    }
                    if (term.onlyDepth == 0 ||
                        term.onlyDepth ==
                            static_cast<size_t>(delta)) {
                        term.onlyDepth = 1;
                        term.depthDelta += 1 - delta;
                        EffectKey key;
                        key.kind = EffectKey::Kind::Dispatch;
                        key.dispatch.term = term;
                        key.dispatch.depth = 1;
                        key.dispatch.liveMax = 1;
                        resolved.push_back(key);
                    }
                }
                return resolved;
            };
        for (const auto& [left, right] : effects.livePairs) {
            for (const EffectKey& a : resolveKey(left)) {
                for (const EffectKey& b : resolveKey(right)) {
                    if (a.encode() == b.encode()) {
                        addEventCount(prov, a, 2);
                    } else if (b.encode() < a.encode()) {
                        prov.eventPairs.insert({b, a});
                    } else {
                        prov.eventPairs.insert({a, b});
                    }
                }
            }
        }
    }

    // Record one claim event in the current body: the
    // candidate live maximum is what the environment
    // already holds live plus this event's multiplicity.
    void recordClaimEvent(const Provenance& prov,
                          const ProvenanceEnv& env) {
        if (suppressEffects > 0) {
            if (!closureClaimSinks.empty() &&
                closureClaimSinks.back().level ==
                    suppressEffects) {
                const auto pathIt = prov.event.claims.find("");
                if (pathIt != prov.event.claims.end()) {
                    const auto depthIt = pathIt->second.find(1);
                    if (depthIt != pathIt->second.end()) {
                        closureClaimSinks.back().roots.insert(
                            depthIt->second.begin(),
                            depthIt->second.end());
                    }
                }
            }
            return;
        }
        if (effectStack.empty()) {
            return;
        }
        EffectTracker& tracker = effectStack.back();
        if (prov.event.unknown) {
            tracker.effects.unknown = true;
            return;
        }
        // Pairs a callee already proved ride along even
        // when this call itself claims nothing (two
        // held handles used together inside it).
        for (const auto& [left, right] : prov.eventPairs) {
            addLivePair(tracker.effects.livePairs, left, right);
        }
        if (prov.eventCounts.empty()) {
            return;
        }
        std::map<std::string, size_t> live =
            tracker.escapingLive;
        std::map<std::string, EffectKey> liveKeys =
            tracker.escapingKeys;
        for (const auto& [name, value] : env) {
            // A binding never read, or read for the last
            // time before this statement, holds nothing
            // live here: a sequential claim after its
            // last use compiles and panics by the
            // take-once contract, exactly as in one body.
            const auto lastUse = lastUseOrdinals.find(name);
            if (lastUse == lastUseOrdinals.end() ||
                lastUse->second < currentOrdinal) {
                continue;
            }
            for (const auto& [key, count] : value.liveClaims) {
                live[key] += count;
                const auto found = value.liveClaimKeys.find(key);
                if (found != value.liveClaimKeys.end()) {
                    liveKeys[key] = found->second;
                }
            }
        }
        for (const auto& [encoded, count] : prov.eventCounts) {
            const auto keyIt = prov.eventKeys.find(encoded);
            if (keyIt == prov.eventKeys.end()) {
                continue;
            }
            const EffectKey& key = keyIt->second;
            const size_t candidate = live[encoded] + count;
            // A held input claim (depth delta 0) is not
            // a claim event: carrying the handle into a
            // tuple/shape claims nothing new, and
            // counting it beside the parameter's own
            // live entry would name one handle twice.
            // Its simultaneity with a real claim is the
            // pair below.
            const bool heldKey =
                key.kind == EffectKey::Kind::Param &&
                std::get<2>(key.dep) == 0;
            if (heldKey) {
                // pairs only, recorded below
            } else if (key.kind == EffectKey::Kind::Root) {
                size_t& stored =
                    tracker.effects.rootLiveMax[key.root];
                stored = std::max(stored, candidate);
            } else if (key.kind == EffectKey::Kind::Param) {
                size_t& stored =
                    tracker.effects.paramLiveMax[key.dep];
                stored = std::max(stored, candidate);
                if (key.argsRecorded) {
                    auto& argLists =
                        tracker.effects.paramArgs[key.dep];
                    bool found = false;
                    for (const auto& existing : argLists) {
                        if (existing.size() ==
                                key.args.size() &&
                            std::equal(existing.begin(),
                                       existing.end(),
                                       key.args.begin())) {
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        argLists.push_back(key.args);
                    }
                }
            } else {
                bool found = false;
                for (auto& effect : tracker.effects.dispatches) {
                    EffectKey existing;
                    existing.kind = EffectKey::Kind::Dispatch;
                    existing.dispatch = effect;
                    if (existing.encode() == encoded) {
                        effect.liveMax =
                            std::max(effect.liveMax, candidate);
                        found = true;
                    }
                }
                if (!found) {
                    auto effect = key.dispatch;
                    effect.liveMax = candidate;
                    tracker.effects.dispatches.push_back(
                        std::move(effect));
                }
            }
            // Simultaneity the per-key maximum cannot
            // name: this claim beside every other claim
            // already live (a held handle parameter, an
            // earlier claim result, an escaped store)
            // and beside the other claims this same
            // value makes. The importer resolves both
            // keys and rejects only when they name one
            // root, so a different pool stays legal.
            for (const auto& [liveEncoded, liveKey] : liveKeys) {
                if (liveEncoded != encoded &&
                    live[liveEncoded] >= 1) {
                    addLivePair(tracker.effects.livePairs, key,
                                liveKey);
                }
            }
            for (const auto& [otherEncoded, otherKey] :
                 prov.eventKeys) {
                if (otherEncoded != encoded) {
                    addLivePair(tracker.effects.livePairs, key,
                                otherKey);
                }
            }
        }
    }

    void noteEscapingClaim(const Provenance& prov) {
        if (effectStack.empty() || suppressEffects > 0) {
            return;
        }
        EffectTracker& tracker = effectStack.back();
        for (const auto& [encoded, count] : prov.eventCounts) {
            size_t& stored = tracker.escapingLive[encoded];
            stored = std::max(stored, count);
            const auto found = prov.eventKeys.find(encoded);
            if (found != prov.eventKeys.end()) {
                tracker.escapingKeys[encoded] = found->second;
            }
        }
    }

    // Textual statement ordinals and the last use of
    // each name, for claim-effect liveness. Name-based
    // on purpose: a shadowed same-name use only keeps a
    // claim alive longer, never releases it early.
    void scanLastUses(const BlockStmt* block) {
        stmtOrdinals.clear();
        lastUseOrdinals.clear();
        size_t counter = 0;
        const std::function<void(const Expr*, size_t)> scanExpr =
            [&](const Expr* expr, size_t ordinal) {
            if (!expr) {
                return;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(expr)) {
                size_t& stored = lastUseOrdinals[ident->name];
                stored = std::max(stored, ordinal);
                return;
            }
            if (const auto* closure =
                    dynamic_cast<const ClosureExpr*>(expr)) {
                // A capture is used when the closure is
                // created, for liveness of the claim it
                // holds; the body itself is a later call.
                std::function<void(const BlockStmt*)> scanBody =
                    [&](const BlockStmt* body) {
                    if (!body) {
                        return;
                    }
                    for (const auto& stmt : body->statements) {
                        if (const auto* binding =
                                dynamic_cast<const BindingStmt*>(
                                    stmt.get())) {
                            scanExpr(binding->value.get(), ordinal);
                        } else if (const auto* assign =
                                       dynamic_cast<
                                           const AssignStmt*>(
                                           stmt.get())) {
                            scanExpr(assign->target.get(), ordinal);
                            scanExpr(assign->value.get(), ordinal);
                        } else if (const auto* ret =
                                       dynamic_cast<
                                           const ReturnStmt*>(
                                           stmt.get())) {
                            scanExpr(ret->value.get(), ordinal);
                        } else if (const auto* exprStmt =
                                       dynamic_cast<
                                           const ExprStmt*>(
                                           stmt.get())) {
                            scanExpr(exprStmt->expr.get(), ordinal);
                        } else if (const auto* nested =
                                       dynamic_cast<
                                           const BlockStmt*>(
                                           stmt.get())) {
                            scanBody(nested);
                        } else if (const auto* ifStmt =
                                       dynamic_cast<const IfStmt*>(
                                           stmt.get())) {
                            scanExpr(ifStmt->condition.get(),
                                     ordinal);
                            scanBody(ifStmt->thenBlock.get());
                            scanBody(ifStmt->elseBlock.get());
                        } else if (const auto* loop =
                                       dynamic_cast<const LoopStmt*>(
                                           stmt.get())) {
                            scanExpr(loop->condition.get(), ordinal);
                            scanBody(loop->body.get());
                        } else if (const auto* pick =
                                       dynamic_cast<const PickStmt*>(
                                           stmt.get())) {
                            scanExpr(pick->value.get(), ordinal);
                            for (const PickBranch& branch :
                                 pick->branches) {
                                scanBody(branch.body.get());
                            }
                        }
                    }
                };
                scanExpr(closure->bodyExpr.get(), ordinal);
                scanBody(closure->bodyBlock.get());
                return;
            }
            if (const auto* binary =
                    dynamic_cast<const BinaryExpr*>(expr)) {
                scanExpr(binary->left.get(), ordinal);
                scanExpr(binary->right.get(), ordinal);
            } else if (const auto* unary =
                           dynamic_cast<const UnaryExpr*>(expr)) {
                scanExpr(unary->operand.get(), ordinal);
            } else if (const auto* call =
                           dynamic_cast<const CallExpr*>(expr)) {
                scanExpr(call->callee.get(), ordinal);
                for (const auto& arg : call->args) {
                    scanExpr(arg.get(), ordinal);
                }
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(expr)) {
                scanExpr(member->object.get(), ordinal);
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(expr)) {
                scanExpr(index->object.get(), ordinal);
                scanExpr(index->index.get(), ordinal);
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(expr)) {
                scanExpr(borrow->target.get(), ordinal);
            } else if (const auto* tuple =
                           dynamic_cast<const TupleExpr*>(expr)) {
                for (const auto& element : tuple->elements) {
                    scanExpr(element.get(), ordinal);
                }
            } else if (const auto* array =
                           dynamic_cast<const ArrayExpr*>(expr)) {
                for (const auto& element : array->elements) {
                    scanExpr(element.get(), ordinal);
                }
            } else if (const auto* shape =
                           dynamic_cast<const ShapeInitExpr*>(expr)) {
                for (const auto& field : shape->fields) {
                    scanExpr(field.value.get(), ordinal);
                }
            } else if (const auto* fstring =
                           dynamic_cast<const FStringExpr*>(expr)) {
                for (const auto& part : fstring->parts) {
                    scanExpr(part.expr.get(), ordinal);
                }
            }
            // If/pick expressions: their blocks get
            // ordinals through the statement scan below
            // when they appear as statement values; a
            // claim binding used only inside one keeps
            // the enclosing statement's ordinal, which
            // only ever holds it live longer.
        };
        const std::function<void(const BlockStmt*)> scanBlock =
            [&](const BlockStmt* body) {
            if (!body) {
                return;
            }
            for (const auto& stmtPtr : body->statements) {
                const Stmt* stmt = stmtPtr.get();
                const size_t ordinal = ++counter;
                stmtOrdinals[stmt] = ordinal;
                if (const auto* binding =
                        dynamic_cast<const BindingStmt*>(stmt)) {
                    scanExpr(binding->value.get(), ordinal);
                } else if (const auto* assign =
                               dynamic_cast<const AssignStmt*>(stmt)) {
                    scanExpr(assign->target.get(), ordinal);
                    scanExpr(assign->value.get(), ordinal);
                } else if (const auto* ret =
                               dynamic_cast<const ReturnStmt*>(stmt)) {
                    scanExpr(ret->value.get(), ordinal);
                } else if (const auto* exprStmt =
                               dynamic_cast<const ExprStmt*>(stmt)) {
                    scanExpr(exprStmt->expr.get(), ordinal);
                } else if (const auto* nested =
                               dynamic_cast<const BlockStmt*>(stmt)) {
                    scanBlock(nested);
                } else if (const auto* scope =
                               dynamic_cast<const ScopeStmt*>(stmt)) {
                    scanBlock(scope->body.get());
                } else if (const auto* ifStmt =
                               dynamic_cast<const IfStmt*>(stmt)) {
                    scanExpr(ifStmt->condition.get(), ordinal);
                    scanBlock(ifStmt->thenBlock.get());
                    scanBlock(ifStmt->elseBlock.get());
                } else if (const auto* loop =
                               dynamic_cast<const LoopStmt*>(stmt)) {
                    scanExpr(loop->condition.get(), ordinal);
                    scanBlock(loop->body.get());
                } else if (const auto* scan =
                               dynamic_cast<const ScanStmt*>(stmt)) {
                    scanExpr(scan->iterable.get(), ordinal);
                    scanBlock(scan->body.get());
                } else if (const auto* tryStmt =
                               dynamic_cast<const TryStmt*>(stmt)) {
                    scanExpr(tryStmt->expr.get(), ordinal);
                    scanBlock(tryStmt->failBlock.get());
                } else if (const auto* pick =
                               dynamic_cast<const PickStmt*>(stmt)) {
                    scanExpr(pick->value.get(), ordinal);
                    for (const PickBranch& branch : pick->branches) {
                        scanBlock(branch.body.get());
                    }
                }
            }
        };
        scanBlock(block);
    }

    // The proven return may-set plus its equation. A
    // recursive sibling contributes the previous
    // iteration's collapsed set (least fixpoint from
    // empty), so a parameter no base return can reach
    // stays out; the set is claimed only once an iteration
    // reproduces it. The equation needs no fixpoint: a
    // recursive term names the sibling by identity and the
    // importer's evaluator iterates it.
    ProveResult prove(const FnDecl& fn, const Frame& frame,
                      const std::vector<ResolvedType>& paramPatterns) {
        if (provingDepth > 0) {
            return compute(fn, frame, paramPatterns);
        }
        ++provingDepth;
        ProveResult result;
        for (int iteration = 0; iteration < 256; ++iteration) {
            visiting.clear();
            result = compute(fn, frame, paramPatterns);
            if (!result.sources.has_value()) {
                break;
            }
            const auto cached = cycleCache.find(&fn);
            if (cached != cycleCache.end() &&
                cached->second == *result.sources) {
                break;
            }
            cycleCache[&fn] = *result.sources;
            result.sources = std::nullopt; // not yet stable
        }
        --provingDepth;
        return result;
    }

    ProveResult compute(
        const FnDecl& fn, const Frame& frame,
        const std::vector<ResolvedType>& paramPatterns) {
        ProveResult result;
        if (!fn.body) {
            return result;
        }
        if (visiting.contains(&fn)) {
            const auto cached = cycleCache.find(&fn);
            result.sources = cached != cycleCache.end()
                ? std::optional<std::set<size_t>>(cached->second)
                : std::optional<std::set<size_t>>(std::set<size_t>{});
            return result;
        }
        visiting.insert(&fn);
        frames.push_back(frame);
        frames.back().returnPattern =
            patternOf(fn.returnType.get());
        const auto savedStoreEffects = currentStoreEffects;
        const bool savedStoreUnknown = currentStoreUnknown;
        currentStoreEffects.clear();
        currentStoreUnknown = false;
        for (const auto& param : fn.params) {
            frames.back().paramNames.push_back(param.name);
        }
        effectStack.emplace_back();
        pairStack.emplace_back();
        const auto savedPairBranches = pairBranches;
        const auto savedPairLoops = pairLoops;
        pairBranches.clear();
        pairLoops.clear();
        suppressStack.push_back(suppressEffects);
        suppressEffects = 0;
        ordinalStack.push_back(currentOrdinal);
        stmtOrdinalStack.push_back(stmtOrdinals);
        lastUseOrdinalStack.push_back(lastUseOrdinals);
        scanLastUses(fn.body.get());
        ProvenanceEnv env;
        size_t explicitIndex = 0;
        for (size_t i = 0; i < fn.params.size(); ++i) {
            EnvValue param;
            param.prov.sources.insert(i);
            param.prov.expr.params.insert(i);
            std::optional<ResolvedType> pattern;
            if (fn.params[i].isSelf) {
                pattern = frame.selfPattern;
                if (pattern.has_value() && fn.params[i].type &&
                    !fn.params[i].type->viewKind.empty()) {
                    pattern->viewKind = fn.params[i].type->viewKind;
                    pattern->category = TypeCategory::View;
                }
            } else if (explicitIndex < paramPatterns.size()) {
                pattern = paramPatterns[explicitIndex++];
            } else {
                ++explicitIndex;
                pattern = patternOf(fn.params[i].type.get());
            }
            setEnvPattern(param, pattern);
            param.paramIndex = i;
            FnClaimSummary::ClaimDep seed;
            seed.input = i;
            seed.identityPlaceholder = true;
            seed.placeholderId =
                "fn-param:" + std::to_string(i);
            param.prov.claim.paramDeps[""][0].insert(
                std::move(seed));
            // The input value may already hold a static
            // claim (a take handle handed over, a carrier
            // of one): seed it live under the held key
            // (depth delta 0), so a claim event beside
            // this parameter while it is still live
            // records a simultaneity pair. A plain value
            // resolves the held key to no root at the
            // importer, and a handle whose last use
            // precedes the claim is excluded by the
            // tracker's liveness, so sequential bodies
            // record no pair.
            if (!pattern.has_value() ||
                patternCarriesBorrow(*pattern) ||
                patternMayHoldFn(*pattern)) {
                EffectKey held;
                held.kind = EffectKey::Kind::Param;
                held.dep = {"", i, 0};
                addEventCount(param.prov, held, 1);
                param.liveClaims[held.encode()] = 1;
                param.liveClaimKeys[held.encode()] = held;
            }
            env[fn.params[i].name] = param;
        }
        std::vector<Provenance> returns;
        const auto tail =
            processBlock(fn.body.get(), env, returns, frame.selfType);
        // What the body may have stored into each input
        // place: the parameter's final env claim summary
        // minus its own symbolic identity.
        for (size_t i = 0; i < fn.params.size(); ++i) {
            const auto found = env.find(fn.params[i].name);
            if (found == env.end()) {
                continue;
            }
            FnClaimSummary effect = found->second.prov.claim;
            // Dependencies on the target input itself name
            // what the caller's place already carries;
            // keeping them made a recursive forwarder look
            // like it stored into a parameter it only
            // passed through, guarding that owner at the
            // importer.
            for (auto& [path, byDepth] : effect.paramDeps) {
                (void)path;
                for (auto& [depth, deps] : byDepth) {
                    (void)depth;
                    std::erase_if(deps, [&](const auto& dep) {
                        return dep.input == i;
                    });
                }
            }
            std::erase_if(effect.paramDeps,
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
                result.storeClaimSummaries[i] = effect;
            }
        }
        result.storeClaimSummariesProven = !currentStoreUnknown;
        Provenance joined;
        for (const auto& value : returns) {
            joined = joinProvenance(joined, value);
        }
        if (tail.has_value()) {
            joined = joinProvenance(joined, *tail);
        }
        {
            // The returned value escapes the frame, and
            // every owned parameter drops at exit: an
            // escaping closure borrowing an owned
            // parameter's owner conflicts with that drop.
            const auto returnPattern =
                patternOf(fn.returnType.get());
            if (tail.has_value()) {
                recordPairEscape(*tail, returnPattern);
            }
            for (size_t i = 0; i < fn.params.size(); ++i) {
                const auto found = env.find(fn.params[i].name);
                if (found == env.end() ||
                    !found->second.typePattern.has_value()) {
                    continue;
                }
                const ResolvedType& pattern =
                    *found->second.typePattern;
                if (pattern.viewKind.empty() &&
                    pairPatternChangeable(pattern)) {
                    PairEvent drop;
                    drop.kind = PairEvent::Kind::Mutation;
                    drop.mutated = i;
                    if (pairActive()) {
                        pairStack.back()
                            .mutatedPaths[i]
                            .insert({});
                    }
                    recordPairEvent(std::move(drop));
                }
            }
        }
        if (!tail.has_value() && returns.empty()) {
            result.storeEffects = currentStoreEffects;
            result.storeEffectsProven = !currentStoreUnknown;
            currentStoreEffects = savedStoreEffects;
            currentStoreUnknown = savedStoreUnknown;
            result.effects = effectStack.back().effects;
            effectStack.pop_back();
            finalizePairTracker(result);
            pairBranches = savedPairBranches;
            pairLoops = savedPairLoops;
            suppressEffects = suppressStack.back();
            suppressStack.pop_back();
            currentOrdinal = ordinalStack.back();
            ordinalStack.pop_back();
            stmtOrdinals = stmtOrdinalStack.back();
            stmtOrdinalStack.pop_back();
            lastUseOrdinals = lastUseOrdinalStack.back();
            lastUseOrdinalStack.pop_back();
            frames.pop_back();
            visiting.erase(&fn);
            return result;
        }
        result.storeEffects = currentStoreEffects;
        result.storeEffectsProven = !currentStoreUnknown;
        currentStoreEffects = savedStoreEffects;
        currentStoreUnknown = savedStoreUnknown;
        result.claim = joined.claim;
        result.effects = effectStack.back().effects;
        effectStack.pop_back();
        finalizePairTracker(result);
        pairBranches = savedPairBranches;
        pairLoops = savedPairLoops;
        suppressEffects = suppressStack.back();
        suppressStack.pop_back();
        currentOrdinal = ordinalStack.back();
        ordinalStack.pop_back();
        stmtOrdinals = stmtOrdinalStack.back();
        stmtOrdinalStack.pop_back();
        lastUseOrdinals = lastUseOrdinalStack.back();
        lastUseOrdinalStack.pop_back();
        frames.pop_back();
        visiting.erase(&fn);
        if (!joined.unknown) {
            result.sources = joined.sources;
        }
        result.staticClaims = joined.staticClaims;
        result.selfPaths = joined.expr.selfPaths;
        if (joined.exprKnown && !joined.expr.unknown) {
            result.expr = joined.expr;
        }
        return result;
    }

    // Syntactic type pattern of a written type, in the
    // current frame: generic parameters stay generic, a
    // nominal name carries its identity, `Self` is the
    // receiver pattern.
    std::optional<ResolvedType> patternOf(const TypeNode* node) const {
        if (!node) {
            return std::nullopt;
        }
        const Frame& frame = currentFrame();
        if (node->name == "Self" && frame.selfPattern.has_value()) {
            ResolvedType pattern = *frame.selfPattern;
            if (!node->viewKind.empty()) {
                pattern.viewKind = node->viewKind;
                pattern.category = TypeCategory::View;
            }
            return pattern;
        }
        ResolvedType pattern;
        // A plain `fn` type node carries no name: spell
        // the pattern `Fn` so a call through a `fn`
        // parameter infers its return pattern (the last
        // param) and a claimed handle binding keeps its
        // container type for builtin extraction.
        pattern.name = node->isFnType
            ? "Fn"
            : node->isTuple ? "Tuple"
                            : canonicalHead(node->name);
        pattern.isGeneric =
            std::find(frame.typeParams.begin(),
                      frame.typeParams.end(),
                      node->name) != frame.typeParams.end();
        const auto identity = context.typeIdentities.find(node->name);
        if (identity != context.typeIdentities.end() &&
            !pattern.isGeneric) {
            pattern.nominalIdentity = identity->second;
        }
        pattern.viewKind = node->viewKind;
        pattern.scopeName = node->scopeName;
        pattern.viewScope = node->viewScope;
        pattern.category = !node->viewKind.empty()
            ? TypeCategory::View
            : TypeCategory::Owned;
        for (const auto& param : node->params) {
            if (const auto inner = patternOf(param.get())) {
                pattern.params.push_back(*inner);
            }
        }
        if (node->isFnType && node->fnReturnType) {
            if (const auto inner = patternOf(node->fnReturnType.get())) {
                pattern.params.push_back(*inner);
            }
        }
        return pattern;
    }

    static bool matchPattern(
        const ResolvedType& pattern, const ResolvedType& actual,
        std::unordered_map<std::string, ResolvedType>& bound) {
        if (pattern.isGeneric) {
            const auto it = bound.find(pattern.name);
            if (it == bound.end()) {
                bound[pattern.name] = stripPatternView(actual);
                return true;
            }
            return sameType(it->second, stripPatternView(actual));
        }
        const ResolvedType patternBase = stripPatternView(pattern);
        const ResolvedType actualBase = stripPatternView(actual);
        if (!patternBase.nominalIdentity.empty() &&
            !actualBase.nominalIdentity.empty()) {
            if (patternBase.nominalIdentity !=
                actualBase.nominalIdentity) {
                return false;
            }
        } else if (canonicalHead(patternBase.name) !=
                   canonicalHead(actualBase.name)) {
            return false;
        }
        if (patternBase.params.size() != actualBase.params.size()) {
            return false;
        }
        for (size_t i = 0; i < patternBase.params.size(); ++i) {
            if (!matchPattern(patternBase.params[i],
                              actualBase.params[i], bound)) {
                return false;
            }
        }
        return true;
    }

    // Type arguments of a generic callee at this call:
    // explicit arguments first, else inferred by matching
    // parameter patterns (and the receiver pattern) against
    // the actual argument patterns. Empty when any
    // parameter stays unbound; evaluation then keeps the
    // term's conservative set.
    std::vector<ResolvedType> inferTypeArgs(
        const std::vector<std::string>& typeParams,
        const std::optional<ResolvedType>& receiverPattern,
        const std::optional<ResolvedType>& actualReceiver,
        const std::vector<ResolvedType>& paramPatterns,
        const std::vector<std::optional<ResolvedType>>& argPatterns,
        const std::vector<std::unique_ptr<TypeNode>>* explicitArgs)
        const {
        std::vector<ResolvedType> typeArgs;
        if (typeParams.empty()) {
            return typeArgs;
        }
        if (explicitArgs && explicitArgs->size() == typeParams.size()) {
            for (const auto& arg : *explicitArgs) {
                const auto pattern = patternOf(arg.get());
                if (!pattern.has_value()) {
                    return {};
                }
                typeArgs.push_back(stripPatternView(*pattern));
            }
            return typeArgs;
        }
        std::unordered_map<std::string, ResolvedType> bound;
        if (receiverPattern.has_value() &&
            actualReceiver.has_value()) {
            matchPattern(*receiverPattern, *actualReceiver, bound);
        }
        for (size_t i = 0;
             i < paramPatterns.size() && i < argPatterns.size();
             ++i) {
            if (argPatterns[i].has_value()) {
                matchPattern(paramPatterns[i], *argPatterns[i], bound);
            }
        }
        for (const auto& param : typeParams) {
            const auto it = bound.find(param);
            if (it == bound.end()) {
                return {};
            }
            typeArgs.push_back(it->second);
        }
        return typeArgs;
    }

public:
    // Complete conservative source indices of a callable:
    // every borrow-typed input (receiver counting as 0 when
    // the method has self), the fallback a term carries
    // when its equation cannot be evaluated narrower.
    static std::vector<size_t> conservativeSources(
        bool hasSelf,
        const std::optional<ResolvedType>& receiverPattern,
        const std::vector<ResolvedType>& paramPatterns) {
        std::vector<size_t> sources;
        const size_t offset = hasSelf ? 1 : 0;
        if (hasSelf &&
            (!receiverPattern.has_value() ||
             patternCarriesBorrow(*receiverPattern))) {
            sources.push_back(0);
        }
        for (size_t i = 0; i < paramPatterns.size(); ++i) {
            if (patternCarriesBorrow(paramPatterns[i])) {
                sources.push_back(offset + i);
            }
        }
        return sources;
    }

private:
    // One call term as provenance: collapsed sources map
    // the term's fixed set over the input provenances (an
    // unknown selected input makes the collapsed set
    // unknown, while the equation keeps the unknown input
    // placeholder so per-instantiation evaluation can still
    // prove it unselected).
    static Provenance termProvenance(
        ViewSourceExpr::CallTerm term,
        const std::vector<Provenance>& inputs,
        const std::set<std::string>& calleeClaims = {}) {
        Provenance result;
        result.staticClaims = calleeClaims;
        result.expr.staticClaims = calleeClaims;
        for (const size_t index : term.fixedSources) {
            if (index >= inputs.size()) {
                result.unknown = true;
                continue;
            }
            if (inputs[index].unknown) {
                result.unknown = true;
            }
            result.sources.insert(inputs[index].sources.begin(),
                                  inputs[index].sources.end());
            // A selected input borrowing a local owner
            // (`make(ref h.xs)` in an exported maker)
            // names that owner on the result, and a
            // selected self-referential input carries
            // its self-paths, mirroring the sema
            // resolver (integrasi42 audit2).
            for (const auto& [key, paths] :
                 inputs[index].expr.localPaths) {
                result.expr.localPaths[key].insert(
                    paths.begin(), paths.end());
            }
            result.expr.selfPaths.insert(
                inputs[index].expr.selfPaths.begin(),
                inputs[index].expr.selfPaths.end());
        }
        for (const auto& input : inputs) {
            if (input.exprKnown) {
                term.inputs.push_back(input.expr);
            } else {
                ViewSourceExpr unknown;
                unknown.unknown = true;
                term.inputs.push_back(std::move(unknown));
            }
        }
        result.expr.calls.push_back(std::move(term));
        return result;
    }

    Provenance siblingTerm(
        const BorrowSibling& sibling, bool isMethod,
        const Provenance& receiver,
        const std::vector<Provenance>& args,
        const std::optional<ResolvedType>& actualReceiver,
        const std::vector<std::optional<ResolvedType>>& argPatterns,
        const std::vector<std::unique_ptr<TypeNode>>* explicitArgs) {
        const ProveResult proven = proveSibling(sibling);
        ViewSourceExpr::CallTerm term;
        term.calleeIdentity = sibling.identity;
        term.hasFixedSources = true;
        if (proven.sources.has_value() &&
            !visiting.contains(sibling.fn)) {
            term.fixedSources.assign(proven.sources->begin(),
                                     proven.sources->end());
        } else {
            term.fixedSources = conservativeSources(
                isMethod, sibling.receiverPattern,
                sibling.paramPatterns);
        }
        term.calleeTypeArgs = inferTypeArgs(
            sibling.typeParams, sibling.receiverPattern,
            actualReceiver, sibling.paramPatterns, argPatterns,
            explicitArgs);
        std::vector<Provenance> inputs;
        if (isMethod) {
            inputs.push_back(receiver);
        }
        inputs.insert(inputs.end(), args.begin(), args.end());
        const auto bindings = buildTypeBindings(
            sibling.typeParams, term.calleeTypeArgs);
        Provenance result = termProvenance(
            std::move(term), inputs, proven.staticClaims);
        std::vector<FnClaimSummary> inputSummaries;
        for (const Provenance& input : inputs) {
            inputSummaries.push_back(input.claim);
        }
        result.claim = applyClaimSummary(
            siblingClaimSummary(sibling), inputSummaries,
            &bindings);
        eventFromEffects(siblingClaimEffects(sibling), inputs,
                         bindings, result);
        for (const std::string& root : proven.staticClaims) {
            result.event.claims[""][1].insert(root);
            EffectKey key;
            key.kind = EffectKey::Kind::Root;
            key.root = root;
            addEventCount(result, key, 1);
        }
        return result;
    }

    Provenance importedTerm(
        const FunctionSignature& signature, bool isMethod,
        const Provenance& receiver,
        const std::vector<Provenance>& args,
        const std::optional<ResolvedType>& actualReceiver,
        const std::vector<std::optional<ResolvedType>>& argPatterns,
        const std::vector<std::unique_ptr<TypeNode>>* explicitArgs) {
        ViewSourceExpr::CallTerm term;
        term.calleeIdentity = signature.identity;
        term.hasFixedSources = true;
        if (signature.hasViewReturnSourceSummary()) {
            const auto sources = signature.viewReturnSources();
            term.fixedSources.assign(sources.begin(), sources.end());
        } else {
            term.fixedSources = conservativeSources(
                isMethod, signature.receiverType,
                signature.paramTypes);
        }
        term.calleeTypeArgs = inferTypeArgs(
            signature.typeParams, signature.receiverType,
            actualReceiver, signature.paramTypes, argPatterns,
            explicitArgs);
        std::vector<Provenance> inputs;
        if (isMethod) {
            inputs.push_back(receiver);
        }
        inputs.insert(inputs.end(), args.begin(), args.end());
        const auto bindings = buildTypeBindings(
            signature.typeParams, term.calleeTypeArgs);
        Provenance result = termProvenance(
            std::move(term), inputs,
            signature.viewReturnStaticClaims);
        std::vector<FnClaimSummary> inputSummaries;
        for (const Provenance& input : inputs) {
            inputSummaries.push_back(input.claim);
        }
        if (signature.nestedClaimSummary.has_value()) {
            result.claim = applyClaimSummary(
                *signature.nestedClaimSummary, inputSummaries,
                &bindings);
        } else if (patternMayHoldFn(signature.returnType)) {
            result.claim = unknownClaimSummary();
        }
        if (signature.claimEffects.has_value()) {
            eventFromEffects(*signature.claimEffects, inputs,
                             bindings, result);
        } else if (patternCarriesBorrow(signature.returnType) ||
                   patternMayHoldFn(signature.returnType)) {
            result.event = unknownClaimSummary();
        }
        for (const std::string& root :
             signature.viewReturnStaticClaims) {
            result.event.claims[""][1].insert(root);
            EffectKey key;
            key.kind = EffectKey::Kind::Root;
            key.root = root;
            addEventCount(result, key, 1);
        }
        return result;
    }

    // Bound dispatch term: the contract identity and
    // arguments from the bound that provided the method,
    // the receiver pattern as written in this frame. The
    // collapsed set is the contract's conservative set;
    // only the importer's resolution to the one admitted
    // implementation may narrow it.
    Provenance dispatchTerm(
        const BoundInfo& bound, const BorrowContract& contract,
        const std::string& methodName,
        const ResolvedType& receiverPattern,
        const Provenance& receiver,
        const std::vector<Provenance>& args) {
        const auto methodIt = contract.methods.find(methodName);
        const bool hasSelf = methodIt != contract.methods.end() &&
            methodIt->second.hasSelf;
        ViewSourceExpr::CallTerm term;
        term.isContractDispatch = true;
        term.contractName = bound.contract;
        term.contractIdentity = bound.contractIdentity.empty()
            ? contract.identity
            : bound.contractIdentity;
        term.methodName = methodName;
        term.receiverType = stripPatternView(receiverPattern);
        term.contractArgs = bound.contractArgs;
        term.hasFixedSources = true;
        term.fixedSources = conservativeSources(
            hasSelf, receiverPattern,
            methodIt != contract.methods.end()
                ? methodIt->second.paramPatterns
                : std::vector<ResolvedType>{});
        std::vector<Provenance> inputs;
        if (hasSelf) {
            inputs.push_back(receiver);
        }
        inputs.insert(inputs.end(), args.begin(), args.end());
        Provenance result =
            termProvenance(std::move(term), inputs);
        FnClaimSummary::DispatchTerm claimTerm;
        claimTerm.contractName = bound.contract;
        claimTerm.contractIdentity = bound.contractIdentity.empty()
            ? contract.identity
            : bound.contractIdentity;
        claimTerm.methodName = methodName;
        claimTerm.receiverType = stripPatternView(receiverPattern);
        claimTerm.contractArgs = bound.contractArgs;
        for (const Provenance& input : inputs) {
            claimTerm.inputs.push_back(input.claim);
        }
        result.claim.dispatches.push_back(claimTerm);
        // A dispatch may claim through the
        // implementation whatever it returns: a
        // scalar-returning claimer claims exactly as a
        // view-returning one does, so the immediate
        // dispatch effect is recorded unconditionally
        // for the instantiation to resolve.
        if (methodIt != contract.methods.end()) {
            auto effectTerm = claimTerm;
            effectTerm.onlyDepth = 1;
            effectTerm.effect = true;
            result.event.dispatches.push_back(effectTerm);
            EffectKey key;
            key.kind = EffectKey::Kind::Dispatch;
            key.dispatch.term = effectTerm;
            key.dispatch.depth = 1;
            key.dispatch.liveMax = 1;
            addEventCount(result, key, 1);
        }
        return result;
    }

    // The bound providing `methodName` on generic receiver
    // `param`, first match in declaration order, mirroring
    // semantic analysis so the term names the same contract
    // instantiation the body was checked against.
    const BoundInfo* boundProviding(const std::string& param,
                                    const std::string& methodName,
                                    const BorrowContract*& contract)
        const {
        contract = nullptr;
        for (const auto& bound : currentFrame().bounds) {
            if (bound.param != param) {
                continue;
            }
            const auto contractIt = context.contracts.find(bound.contract);
            if (contractIt == context.contracts.end() ||
                !contractIt->second.methods.contains(methodName)) {
                continue;
            }
            contract = &contractIt->second;
            return &bound;
        }
        return nullptr;
    }

    static bool siblingHasSelf(const BorrowSibling& sibling) {
        return !sibling.fn->params.empty() &&
               sibling.fn->params.front().isSelf;
    }

    // Maps a sibling callable's proven collapsed may-set
    // back into this body's provenance (the multi-sibling
    // fallback, where no single identity can be named).
    Provenance mapSiblingSource(
        const BorrowSibling& sibling, bool isMethod,
        const Provenance& receiver,
        const std::vector<Provenance>& args) {
        const ProveResult proven = proveSibling(sibling);
        Provenance joined;
        joined.exprKnown = false;
        joined.staticClaims = proven.staticClaims;
        {
            std::vector<Provenance> inputs;
            if (isMethod) {
                inputs.push_back(receiver);
            }
            inputs.insert(inputs.end(), args.begin(), args.end());
            std::vector<FnClaimSummary> inputSummaries;
            for (const Provenance& input : inputs) {
                inputSummaries.push_back(input.claim);
            }
            joined.claim = applyClaimSummary(
                siblingClaimSummary(sibling), inputSummaries);
            eventFromEffects(siblingClaimEffects(sibling), inputs,
                             {}, joined);
        }
        const FnClaimSummary claim = joined.claim;
        const FnClaimSummary event = joined.event;
        const auto eventCounts = joined.eventCounts;
        const auto eventKeys = joined.eventKeys;
        if (!proven.sources.has_value()) {
            joined = joinProvenance(joined, receiver);
            for (const auto& arg : args) {
                joined = joinProvenance(joined, arg);
            }
        } else {
            for (const size_t source : *proven.sources) {
                if (isMethod && source == 0) {
                    joined = joinProvenance(joined, receiver);
                    continue;
                }
                const size_t argIndex =
                    isMethod ? source - 1 : source;
                if (argIndex >= args.size()) {
                    return unknownProvenance();
                }
                joined = joinProvenance(joined, args[argIndex]);
            }
        }
        joined.exprKnown = false;
        joined.claim = claim;
        joined.event = event;
        joined.eventCounts = eventCounts;
        joined.eventKeys = eventKeys;
        return joined;
    }

    // Type pattern of an expression, when syntax alone
    // proves it. Nullopt means unknown: the caller must
    // stay conservative.
    std::optional<ResolvedType> inferTypePattern(
        const Expr* expr, const ProvenanceEnv& env,
        const std::string& selfType) {
        if (!expr) {
            return std::nullopt;
        }
        const auto plain = [](const std::string& name) {
            ResolvedType pattern;
            pattern.name = name;
            pattern.category = TypeCategory::Owned;
            return pattern;
        };
        if (dynamic_cast<const StringExpr*>(expr) ||
            dynamic_cast<const FStringExpr*>(expr)) {
            return plain("Str");
        }
        if (dynamic_cast<const ClosureExpr*>(expr)) {
            return plain("Fn");
        }
        if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
            const auto found = env.find(ident->name);
            if (found != env.end()) {
                return found->second.typePattern;
            }
            if (ident->name == "None") {
                return plain("Maybe");
            }
            const auto staticIt =
                context.staticPatterns.find(ident->name);
            if (staticIt != context.staticPatterns.end()) {
                return staticIt->second;
            }
            return std::nullopt;
        }
        if (const auto* member = dynamic_cast<const MemberExpr*>(expr)) {
            const auto object =
                inferTypePattern(member->object.get(), env, selfType);
            if (!object.has_value()) {
                return std::nullopt;
            }
            const BorrowShapeInfo* shape = nullptr;
            if (!object->nominalIdentity.empty()) {
                const auto found =
                    context.shapes.find(object->nominalIdentity);
                if (found != context.shapes.end()) {
                    shape = &found->second;
                }
            }
            if (!shape) {
                const auto found = context.shapes.find(object->name);
                if (found != context.shapes.end()) {
                    shape = &found->second;
                }
            }
            if (shape) {
                const auto field = shape->fields.find(member->member);
                if (field != shape->fields.end()) {
                    return substituteType(
                        field->second,
                        buildTypeBindings(shape->typeParams,
                                          object->params));
                }
            }
            return std::nullopt;
        }
        if (const auto* index = dynamic_cast<const IndexExpr*>(expr)) {
            const auto object =
                inferTypePattern(index->object.get(), env, selfType);
            if (!object.has_value() || object->params.empty()) {
                return std::nullopt;
            }
            if (object->name == "Map" && object->params.size() > 1) {
                return object->params[1];
            }
            return object->params.front();
        }
        if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
            auto target =
                inferTypePattern(borrow->target.get(), env, selfType);
            if (target.has_value()) {
                target->viewKind =
                    borrow->isMutable ? "ref mut" : "ref";
                target->category = TypeCategory::View;
            }
            return target;
        }
        if (const auto* shape = dynamic_cast<const ShapeInitExpr*>(expr)) {
            ResolvedType pattern = plain(canonicalHead(shape->name));
            const auto identity =
                context.typeIdentities.find(shape->name);
            if (identity != context.typeIdentities.end()) {
                pattern.nominalIdentity = identity->second;
            }
            const auto shapeIt = context.shapes.find(shape->name);
            if (shapeIt != context.shapes.end()) {
                std::unordered_map<std::string, ResolvedType> bound;
                for (const auto& field : shape->fields) {
                    const auto fieldIt =
                        shapeIt->second.fields.find(field.name);
                    const auto actual = inferTypePattern(
                        field.value.get(), env, selfType);
                    if (fieldIt != shapeIt->second.fields.end() &&
                        actual.has_value()) {
                        matchPattern(fieldIt->second, *actual, bound);
                    }
                }
                for (const auto& param : shapeIt->second.typeParams) {
                    const auto it = bound.find(param);
                    if (it != bound.end()) {
                        pattern.params.push_back(it->second);
                    } else {
                        ResolvedType placeholder;
                        placeholder.name = param;
                        placeholder.category = TypeCategory::Owned;
                        placeholder.isGeneric = true;
                        pattern.params.push_back(placeholder);
                    }
                }
            }
            return pattern;
        }
        if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
            ResolvedType pattern = plain("Tuple");
            for (const auto& element : tuple->elements) {
                const auto inner =
                    inferTypePattern(element.get(), env, selfType);
                pattern.params.push_back(
                    inner.value_or(plain("Unit")));
            }
            return pattern;
        }
        if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
            ResolvedType pattern = plain(array->isVec    ? "Vec"
                                         : array->isSet  ? "Set"
                                         : array->isMap  ? "Map"
                                                         : "Array");
            if (!array->elements.empty()) {
                if (const auto elem = inferTypePattern(
                        array->elements.front().get(), env, selfType)) {
                    pattern.params.push_back(*elem);
                }
            }
            return pattern;
        }
        if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
            const BlockStmt* branch = ifExpr->thenBlock.get();
            if (branch && !branch->statements.empty()) {
                if (const auto* tail = dynamic_cast<const ExprStmt*>(
                        branch->statements.back().get())) {
                    return inferTypePattern(tail->expr.get(), env,
                                            selfType);
                }
            }
            return std::nullopt;
        }
        if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
            for (const auto& branch : pick->branches) {
                if (branch.body && !branch.body->statements.empty()) {
                    if (const auto* tail =
                            dynamic_cast<const ExprStmt*>(
                                branch.body->statements.back().get())) {
                        return inferTypePattern(tail->expr.get(), env,
                                                selfType);
                    }
                }
            }
            return std::nullopt;
        }
        if (const auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
            const std::string methodName =
                binary->op == "+"   ? "add"
                : binary->op == "-" ? "sub"
                : binary->op == "*" ? "mul"
                : binary->op == "/" ? "div"
                                    : "";
            const auto left =
                inferTypePattern(binary->left.get(), env, selfType);
            if (methodName.empty() || !left.has_value()) {
                return left;
            }
            if (left->isGeneric) {
                const BorrowContract* contract = nullptr;
                if (const BoundInfo* bound = boundProviding(
                        left->name, methodName, contract)) {
                    return dispatchReturnPattern(
                        *bound, *contract, methodName, *left);
                }
                return std::nullopt;
            }
            const auto siblings =
                methods.find(left->name + "." + methodName);
            if (siblings != methods.end() &&
                siblings->second.size() == 1) {
                const BorrowSibling& sibling = siblings->second.front();
                const auto argPattern =
                    inferTypePattern(binary->right.get(), env, selfType);
                const auto typeArgs = inferTypeArgs(
                    sibling.typeParams, sibling.receiverPattern, left,
                    sibling.paramPatterns, {argPattern}, nullptr);
                return substituteType(
                    sibling.returnPattern,
                    buildTypeBindings(sibling.typeParams, typeArgs));
            }
            return left;
        }
        if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
            std::vector<std::optional<ResolvedType>> argPatterns;
            for (const auto& arg : call->args) {
                argPatterns.push_back(
                    inferTypePattern(arg.get(), env, selfType));
            }
            if (const auto* callee =
                    dynamic_cast<const IdentExpr*>(call->callee.get())) {
                if (callee->name == "Some" && call->args.size() == 1) {
                    ResolvedType pattern = plain("Maybe");
                    if (!argPatterns.empty() &&
                        argPatterns.front().has_value()) {
                        pattern.params.push_back(*argPatterns.front());
                    }
                    return pattern;
                }
                if (callee->name == "Ok" || callee->name == "Fail") {
                    return plain("Result");
                }
                // A plain `fn` parameter/binding call
                // returns the pattern's last param: without
                // it a claimed handle binding lost its
                // container type and builtin extraction
                // through it poisoned the exported effects.
                if (const auto found = env.find(callee->name);
                    found != env.end() &&
                    found->second.typePattern.has_value() &&
                    found->second.typePattern->name == "Fn" &&
                    !found->second.typePattern->params.empty()) {
                    return found->second.typePattern->params.back();
                }
                const auto siblings = functions.find(callee->name);
                if (siblings != functions.end() &&
                    siblings->second.size() == 1) {
                    const BorrowSibling& sibling =
                        siblings->second.front();
                    const auto typeArgs = inferTypeArgs(
                        sibling.typeParams, std::nullopt, std::nullopt,
                        sibling.paramPatterns, argPatterns,
                        &call->typeArgs);
                    return substituteType(
                        sibling.returnPattern,
                        buildTypeBindings(sibling.typeParams,
                                          typeArgs));
                }
                const auto imported =
                    context.importedFunctions.find(callee->name);
                if (imported != context.importedFunctions.end()) {
                    const FunctionSignature& signature = imported->second;
                    const auto typeArgs = inferTypeArgs(
                        signature.typeParams, std::nullopt,
                        std::nullopt, signature.paramTypes, argPatterns,
                        &call->typeArgs);
                    return substituteType(
                        signature.returnType,
                        buildTypeBindings(signature.typeParams,
                                          typeArgs));
                }
                return std::nullopt;
            }
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(call->callee.get())) {
                const auto receiver = inferTypePattern(
                    member->object.get(), env, selfType);
                if (receiver.has_value() && receiver->isGeneric) {
                    const BorrowContract* contract = nullptr;
                    if (const BoundInfo* bound = boundProviding(
                            receiver->name, member->member, contract)) {
                        return dispatchReturnPattern(
                            *bound, *contract, member->member,
                            *receiver);
                    }
                }
                if (receiver.has_value()) {
                    const auto siblings = methods.find(
                        receiver->name + "." + member->member);
                    if (siblings != methods.end() &&
                        siblings->second.size() == 1) {
                        const BorrowSibling& sibling =
                            siblings->second.front();
                        const auto typeArgs = inferTypeArgs(
                            sibling.typeParams,
                            sibling.receiverPattern, receiver,
                            sibling.paramPatterns, argPatterns,
                            &member->typeArgs);
                        return substituteType(
                            sibling.returnPattern,
                            buildTypeBindings(sibling.typeParams,
                                              typeArgs));
                    }
                }
                if (member->member == "take" &&
                    receiver.has_value()) {
                    // The exclusive handle is a `ref mut`
                    // view of the Pool, not an owned Pool:
                    // stripping the view made a closure
                    // returning `pool.take()` directly
                    // prove no claim at all in its exported
                    // nested summary, unlike one returning
                    // a `claim()` handle.
                    ResolvedType pattern =
                        stripPatternView(*receiver);
                    pattern.viewKind = "ref mut";
                    pattern.category = TypeCategory::View;
                    return pattern;
                }
                if (member->member == "len" ||
                    member->member == "capacity") {
                    return plain("Int32");
                }
                if (member->member == "is_empty" ||
                    member->member == "contains" ||
                    member->member == "remove") {
                    return plain("Bool");
                }
                if (member->member == "push" ||
                    member->member == "reset" ||
                    member->member == "clear") {
                    return plain("Unit");
                }
                if ((member->member == "alloc" ||
                     member->member == "try_alloc") &&
                    receiver.has_value() &&
                    !receiver->params.empty()) {
                    ResolvedType pattern = plain("Id");
                    pattern.params.push_back(
                        receiver->params.front());
                    return pattern;
                }
                if (member->member == "pop" &&
                    receiver.has_value() &&
                    !receiver->params.empty()) {
                    ResolvedType pattern = plain("Maybe");
                    pattern.params.push_back(
                        receiver->params.front());
                    return pattern;
                }
                if (member->member == "span" ||
                    member->member == "try_span") {
                    ResolvedType pattern =
                        plain(member->member == "span" ? "Span"
                                                       : "Maybe");
                    if (receiver.has_value() &&
                        !receiver->params.empty()) {
                        if (member->member == "try_span") {
                            ResolvedType span = plain("Span");
                            span.params.push_back(
                                receiver->params.front());
                            pattern.params.push_back(span);
                        } else {
                            pattern.params.push_back(
                                receiver->params.front());
                        }
                    }
                    return pattern;
                }
                if (member->member == "as_str") {
                    return plain("Str");
                }
                if (member->member == "clone" && receiver.has_value()) {
                    return stripPatternView(*receiver);
                }
                if (member->member == "to_string") {
                    return plain("String");
                }
                if ((member->member == "get" ||
                     member->member == "get_mut") &&
                    receiver.has_value() &&
                    receiver->name == "Map" &&
                    receiver->params.size() == 2) {
                    // Map lookup borrows the value (params[1]),
                    // never the key: `Maybe[ref V]` for `get`,
                    // `Maybe[ref mut V]` for `get_mut`.
                    ResolvedType pattern = plain("Maybe");
                    ResolvedType value = receiver->params[1];
                    value.viewKind =
                        member->member == "get_mut" ? "ref mut" : "ref";
                    value.category = TypeCategory::View;
                    pattern.params.push_back(value);
                    return pattern;
                }
                if ((member->member == "get" ||
                     member->member == "get_mut" ||
                     member->member == "try_get" ||
                     member->member == "try_get_mut") &&
                    receiver.has_value() &&
                    !receiver->params.empty()) {
                    return receiver->params.front();
                }
            }
            const auto calleePattern =
                inferTypePattern(call->callee.get(), env, selfType);
            if (calleePattern.has_value() &&
                calleePattern->name == "Fn" &&
                !calleePattern->params.empty()) {
                return calleePattern->params.back();
            }
            return std::nullopt;
        }
        return std::nullopt;
    }

    std::optional<ResolvedType> dispatchReturnPattern(
        const BoundInfo& bound, const BorrowContract& contract,
        const std::string& methodName,
        const ResolvedType& receiverPattern) const {
        const auto methodIt = contract.methods.find(methodName);
        if (methodIt == contract.methods.end()) {
            return std::nullopt;
        }
        std::unordered_map<std::string, ResolvedType> bindings;
        bindings["Self"] = stripPatternView(receiverPattern);
        for (size_t i = 0;
             i < contract.typeParams.size() &&
             i < bound.contractArgs.size();
             ++i) {
            bindings[contract.typeParams[i]] = bound.contractArgs[i];
        }
        return substituteType(methodIt->second.returnPattern, bindings);
    }

    static void mergeEnv(ProvenanceEnv& base,
                         const ProvenanceEnv& branch) {
        for (const auto& [name, value] : branch) {
            const auto found = base.find(name);
            if (found == base.end()) {
                base[name] = value;
            } else {
                found->second.prov =
                    joinProvenance(found->second.prov, value.prov);
                for (const auto& [key, count] : value.liveClaims) {
                    size_t& stored = found->second.liveClaims[key];
                    stored = std::max(stored, count);
                    const auto keyFound =
                        value.liveClaimKeys.find(key);
                    if (keyFound != value.liveClaimKeys.end()) {
                        found->second.liveClaimKeys[key] =
                            keyFound->second;
                    }
                }
                const bool samePattern =
                    found->second.typePattern.has_value() &&
                    value.typePattern.has_value() &&
                    sameType(*found->second.typePattern,
                             *value.typePattern);
                if (!samePattern) {
                    setEnvPattern(found->second, std::nullopt);
                }
            }
        }
    }


    // True when a value of this pattern may carry implicit
    // provenance, expanding nominal shape fields through
    // the walk registry (a `Holder` whose field is `fn`
    // carries its closure's capture sources).
    bool patternMayCarry(const ResolvedType& pattern) const {
        std::unordered_set<std::string> active;
        return patternMayCarryInner(pattern, active);
    }

    bool patternMayCarryInner(
        const ResolvedType& pattern,
        std::unordered_set<std::string>& active) const {
        if (patternCarriesBorrow(pattern)) {
            return true;
        }
        const BorrowShapeInfo* shape = nullptr;
        if (!pattern.nominalIdentity.empty()) {
            const auto found =
                context.shapes.find(pattern.nominalIdentity);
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
        if (!shape) {
            return false;
        }
        const std::string key = pattern.nominalIdentity.empty()
            ? pattern.name
            : pattern.nominalIdentity;
        if (!active.insert(key).second) {
            return false;
        }
        const auto bindings =
            buildTypeBindings(shape->typeParams, pattern.params);
        for (const auto& [name, field] : shape->fields) {
            (void)name;
            if (patternMayCarryInner(
                    substituteType(field, bindings), active)) {
                active.erase(key);
                return true;
            }
        }
        active.erase(key);
        return false;
    }

    // Root binding name of a place expression, stripping
    // member/index/borrow projections. Empty when the
    // place is not rooted at a name.
    static std::string placeRootName(const Expr* expr) {
        while (expr) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(expr)) {
                expr = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(expr)) {
                expr = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(expr)) {
                expr = borrow->target.get();
            } else if (const auto* ident =
                           dynamic_cast<const IdentExpr*>(expr)) {
                return ident->name;
            } else {
                return {};
            }
        }
        return {};
    }


    // Records one store of `value` into the place `target`
    // for the export summary: a parameter place becomes a
    // store effect, a local place joins the value's
    // provenance into the local binding (so returning the
    // local container carries it), a static place or an
    // unproven value makes the effects unproven and the
    // caller falls back to the conservative guard set.
    // Semantic analysis of the defining module rejects the
    // static store itself with CAT0202; the export walk
    // only has to stay sound, never to diagnose.
    void recordStorePlace(
        const Expr* target, const Provenance& rawValue,
        ProvenanceEnv& env,
        const std::vector<std::string>& slotSuffix = {}) {
        Provenance value = rawValue;
        const std::string root = placeRootName(target);
        if (root.empty()) {
            currentStoreUnknown = true;
            return;
        }
        if (statics.contains(root) && !env.contains(root)) {
            currentStoreUnknown = true;
            return;
        }
        const auto found = env.find(root);
        if (found == env.end()) {
            currentStoreUnknown = true;
            return;
        }
        if (value.unknown) {
            currentStoreUnknown = true;
        }
        {
            // Self/local provenance relative to the target
            // root, mirroring the sema recorder: borrowing
            // the target local itself becomes a self-path,
            // borrowing inside the stored value prefixes
            // the store slot, borrowing any other local
            // escapes a parameter store (unproven here;
            // sema reports it in the defining module).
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
            std::set<std::vector<std::string>> selfPaths;
            for (const auto& path : value.expr.selfPaths) {
                std::vector<std::string> prefixed =
                    targetPath;
                prefixed.insert(prefixed.end(),
                                slotSuffix.begin(),
                                slotSuffix.end());
                prefixed.insert(prefixed.end(), path.begin(),
                                path.end());
                selfPaths.insert(std::move(prefixed));
            }
            const auto own =
                value.expr.localPaths.find(root);
            if (own != value.expr.localPaths.end()) {
                selfPaths.insert(own->second.begin(),
                                 own->second.end());
                value.expr.localPaths.erase(own);
            }
            value.expr.selfPaths = std::move(selfPaths);
            if (!value.expr.localPaths.empty() &&
                found->second.paramIndex.has_value()) {
                currentStoreUnknown = true;
            }
        }
        if (found->second.paramIndex.has_value()) {
            // Storing through a parameter place escapes
            // the frame.
            recordPairEscape(value, found->second.typePattern);
            auto& effect =
                currentStoreEffects[*found->second.paramIndex];
            effect.sources.insert(value.sources.begin(),
                                  value.sources.end());
            for (const auto& [source, paths] :
                 value.expr.paramPaths) {
                effect.sourcePaths[source].insert(
                    paths.begin(), paths.end());
            }
            effect.selfPaths.insert(
                value.expr.selfPaths.begin(),
                value.expr.selfPaths.end());
            effect.staticClaims.insert(value.staticClaims.begin(),
                                       value.staticClaims.end());
            // The parameter binding itself now may hold the
            // stored value: returning it (or a view of it)
            // carries the stored provenance too.
            found->second.prov =
                joinProvenance(found->second.prov, value);
        } else {
            const std::set<size_t> rootSources =
                found->second.prov.sources;
            const bool rootUnknown =
                found->second.prov.unknown;
            found->second.prov =
                joinProvenance(found->second.prov, value);
            // Storing through a local view binding
            // (`var view = fs.span()` then `view[0] = f`,
            // including an alias or branch-merged view)
            // writes into the view's source place, not
            // into a local container: when that source
            // is a parameter, the store is a store
            // effect of that parameter exactly as a
            // direct `fs[0] = f` is. (Integrasi41 audit:
            // recording only the local binding lost the
            // caller's provenance/claim guard on the
            // source container, so mutating the captured
            // owner after the helper returned and then
            // calling through the container read freed
            // memory, and a stored claimer panicked
            // `already taken` beside a live handle.)
            const bool viewPlace =
                found->second.typePattern.has_value() &&
                (found->second.typePattern->name == "Span" ||
                 found->second.typePattern->viewKind ==
                     "ref mut" ||
                 found->second.typePattern->viewKind ==
                     "ref");
            if (viewPlace) {
                for (const size_t source : rootSources) {
                    recordPairEscape(
                        value, found->second.typePattern);
                    auto& effect =
                        currentStoreEffects[source];
                    effect.sources.insert(
                        value.sources.begin(),
                        value.sources.end());
                    for (const auto& [source, paths] :
                         value.expr.paramPaths) {
                        effect.sourcePaths[source].insert(
                            paths.begin(), paths.end());
                    }
                    effect.selfPaths.insert(
                        value.expr.selfPaths.begin(),
                        value.expr.selfPaths.end());
                    effect.staticClaims.insert(
                        value.staticClaims.begin(),
                        value.staticClaims.end());
                    for (auto& [name, slot] : env) {
                        (void)name;
                        if (slot.paramIndex.has_value() &&
                            *slot.paramIndex == source) {
                            slot.prov = joinProvenance(
                                slot.prov, value);
                        }
                    }
                }
                if (rootUnknown) {
                    currentStoreUnknown = true;
                }
            }
        }
    }

    // Conservative store recording for a call whose store
    // effects are not proven (contract dispatch, closure
    // call, unproven import): every provenance-carrying
    // input may be stored into every `ref mut` fn-container
    // input place. `inputs`/`places`/`patterns` are the
    // receiver (when a method) followed by the arguments.
    void recordUnknownCallStores(
        const std::vector<Provenance>& inputs,
        const std::vector<const Expr*>& places,
        const std::vector<std::optional<ResolvedType>>& patterns,
        ProvenanceEnv& env) {
        for (size_t target = 0; target < inputs.size(); ++target) {
            const bool refMutPlace =
                target < patterns.size() &&
                patterns[target].has_value() &&
                patterns[target]->viewKind == "ref mut" &&
                patternMayCarry(*patterns[target]);
            if (!refMutPlace) {
                continue;
            }
            Provenance joined;
            for (size_t source = 0; source < inputs.size();
                 ++source) {
                if (source != target) {
                    joined = joinProvenance(joined, inputs[source]);
                }
            }
            if (target < places.size() && places[target]) {
                recordStorePlace(places[target], joined, env);
            } else {
                currentStoreUnknown = true;
            }
        }
    }

    // Proven store effects of a sibling/imported callee,
    // composed over this call's inputs. Nullopt effects
    // (unproven callee) record conservatively instead.
    void recordProvenCallStores(
        const std::optional<std::map<
            size_t, FunctionSignature::StoreEffect>>& effects,
        const std::vector<Provenance>& inputs,
        const std::vector<const Expr*>& places,
        const std::vector<std::optional<ResolvedType>>& patterns,
        ProvenanceEnv& env,
        const std::optional<std::map<size_t, FnClaimSummary>>&
            storeClaims = std::nullopt) {
        if (!effects.has_value()) {
            recordUnknownCallStores(inputs, places, patterns, env);
        }
        for (const auto& [target, effect] :
             effects.has_value()
                 ? *effects
                 : std::map<size_t,
                            FunctionSignature::StoreEffect>{}) {
            Provenance joined;
            joined.staticClaims = effect.staticClaims;
            joined.expr.staticClaims = effect.staticClaims;
            joined.expr.selfPaths = effect.selfPaths;
            for (const size_t source : effect.sources) {
                if (source >= inputs.size()) {
                    currentStoreUnknown = true;
                    continue;
                }
                const auto effectPaths =
                    effect.sourcePaths.find(source);
                const std::set<std::vector<std::string>>
                    suffixes =
                        effectPaths == effect.sourcePaths.end()
                            ? std::set<std::vector<std::string>>{
                                  {}}
                            : effectPaths->second;
                if (source == target) {
                    joined.expr.selfPaths.insert(
                        suffixes.begin(), suffixes.end());
                    continue;
                }
                Provenance input = inputs[source];
                for (auto& [param, paths] :
                     input.expr.paramPaths) {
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
                     input.expr.localPaths) {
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
                joined = joinProvenance(joined, input);
            }
            if (target < places.size() && places[target]) {
                recordStorePlace(places[target], joined, env);
            } else {
                currentStoreUnknown = true;
            }
        }
        // The nested claim summary the callee may store
        // into each input place, applied to this call's
        // input summaries and recorded at the place path:
        // a helper pushing a maker into a `ref mut` Vec
        // stamps the element claim on the caller's
        // container exactly as a direct push does.
        if (storeClaims.has_value()) {
            std::vector<FnClaimSummary> inputClaims;
            for (const Provenance& input : inputs) {
                inputClaims.push_back(input.claim);
            }
            for (const auto& [target, summary] : *storeClaims) {
                if (target >= places.size() || !places[target]) {
                    currentStoreUnknown = true;
                    continue;
                }
                std::string path;
                const Expr* place = places[target];
                while (place) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                place)) {
                        path = "." + member->member + path;
                        place = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       place)) {
                        path = "[]" + path;
                        place = index->object.get();
                    } else if (const auto* borrow =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       place)) {
                        place = borrow->target.get();
                    } else {
                        break;
                    }
                }
                Provenance stored;
                stored.claim = prefixedClaimSummary(
                    applyClaimSummary(summary, inputClaims),
                    path);
                if (!stored.claim.unknown &&
                    !stored.claim.hasClaims() &&
                    stored.claim.paramDeps.empty() &&
                    stored.claim.dispatches.empty()) {
                    continue;
                }
                if (stored.claim.unknown) {
                    stored.unknown = true;
                }
                recordStorePlace(places[target], stored, env);
            }
        }
    }

    // Free names of a closure body: every identifier used
    // but not bound inside it (closure parameters, local
    // bindings, pick/scan/try bindings). Assignments to a
    // free name and stores through a free `ref mut` place
    // are collected beside, because calling the closure
    // later performs them.
    struct ClosureFreeVars {
        std::set<std::string> names;
        std::vector<std::pair<std::string, const Expr*>>
            assignments;
        bool storesThroughFreePlace = false;
        bool hasRaw = false;
    };

    void collectFreeExpr(const Expr* expr,
                         std::set<std::string> bound,
                         ClosureFreeVars& out) const {
        if (!expr) {
            return;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(expr)) {
            if (!bound.contains(ident->name)) {
                out.names.insert(ident->name);
            }
            return;
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(expr)) {
            for (const auto& param : closure->params) {
                bound.insert(param.name);
            }
            collectFreeExpr(closure->bodyExpr.get(), bound, out);
            collectFreeBlock(closure->bodyBlock.get(), bound, out);
            return;
        }
        if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
            // A storing builtin or any call handing a free
            // `ref mut` place to a callee may store into it
            // when the closure is called.
            for (const auto& arg : call->args) {
                if (const auto* borrow =
                        dynamic_cast<const BorrowExpr*>(arg.get());
                    borrow && borrow->isMutable &&
                    !placeRootName(borrow->target.get()).empty() &&
                    !bound.contains(
                        placeRootName(borrow->target.get()))) {
                    out.storesThroughFreePlace = true;
                }
            }
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(call->callee.get())) {
                const std::string root =
                    placeRootName(member->object.get());
                if (!root.empty() && !bound.contains(root) &&
                    (member->member == "push" ||
                     member->member == "try_push" ||
                     member->member == "insert" ||
                     member->member == "replace" ||
                     member->member == "alloc" ||
                     member->member == "try_alloc")) {
                    out.storesThroughFreePlace = true;
                }
            }
            collectFreeExpr(call->callee.get(), bound, out);
            for (const auto& arg : call->args) {
                collectFreeExpr(arg.get(), bound, out);
            }
            return;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(expr)) {
            collectFreeExpr(member->object.get(), bound, out);
            return;
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(expr)) {
            collectFreeExpr(index->object.get(), bound, out);
            collectFreeExpr(index->index.get(), bound, out);
            return;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(expr)) {
            collectFreeExpr(borrow->target.get(), bound, out);
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(expr)) {
            collectFreeExpr(binary->left.get(), bound, out);
            collectFreeExpr(binary->right.get(), bound, out);
            return;
        }
        if (const auto* unary =
                dynamic_cast<const UnaryExpr*>(expr)) {
            collectFreeExpr(unary->operand.get(), bound, out);
            return;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(expr)) {
            for (const auto& element : tuple->elements) {
                collectFreeExpr(element.get(), bound, out);
            }
            return;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            for (const auto& element : array->elements) {
                collectFreeExpr(element.get(), bound, out);
            }
            return;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(expr)) {
            for (const auto& field : shape->fields) {
                collectFreeExpr(field.value.get(), bound, out);
            }
            return;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(expr)) {
            for (const auto& part : fstring->parts) {
                collectFreeExpr(part.expr.get(), bound, out);
            }
            return;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            collectFreeExpr(ifExpr->condition.get(), bound, out);
            collectFreeBlock(ifExpr->thenBlock.get(), bound, out);
            collectFreeBlock(ifExpr->elseBlock.get(), bound, out);
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            collectFreeExpr(pick->value.get(), bound, out);
            for (const auto& branch : pick->branches) {
                std::set<std::string> branchBound = bound;
                for (const auto& binding : branch.bindings) {
                    branchBound.insert(binding);
                }
                collectFreeBlock(branch.body.get(), branchBound, out);
            }
            return;
        }
    }

    void collectFreeBlock(const BlockStmt* block,
                          std::set<std::string> bound,
                          ClosureFreeVars& out) const {
        if (!block) {
            return;
        }
        for (const auto& stmtPtr : block->statements) {
            const Stmt* stmt = stmtPtr.get();
            if (const auto* bind =
                    dynamic_cast<const BindingStmt*>(stmt)) {
                collectFreeExpr(bind->value.get(), bound, out);
                bound.insert(bind->name);
            } else if (const auto* tryStmt =
                           dynamic_cast<const TryStmt*>(stmt)) {
                collectFreeExpr(tryStmt->expr.get(), bound, out);
                bound.insert(tryStmt->name);
                if (!tryStmt->failName.empty()) {
                    std::set<std::string> failBound = bound;
                    failBound.insert(tryStmt->failName);
                    collectFreeBlock(tryStmt->failBlock.get(),
                                     failBound, out);
                } else {
                    collectFreeBlock(tryStmt->failBlock.get(), bound,
                                     out);
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(stmt)) {
                collectFreeExpr(assign->value.get(), bound, out);
                const std::string root =
                    placeRootName(assign->target.get());
                if (!root.empty() && !bound.contains(root)) {
                    out.names.insert(root);
                    if (dynamic_cast<const IdentExpr*>(
                            assign->target.get())) {
                        out.assignments.emplace_back(
                            root, assign->value.get());
                    } else {
                        out.storesThroughFreePlace = true;
                    }
                }
                collectFreeExpr(assign->target.get(), bound, out);
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(stmt)) {
                collectFreeExpr(ret->value.get(), bound, out);
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(stmt)) {
                collectFreeExpr(ifStmt->condition.get(), bound, out);
                collectFreeBlock(ifStmt->thenBlock.get(), bound, out);
                collectFreeBlock(ifStmt->elseBlock.get(), bound, out);
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(stmt)) {
                collectFreeExpr(loop->condition.get(), bound, out);
                collectFreeBlock(loop->body.get(), bound, out);
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(stmt)) {
                collectFreeExpr(scan->iterable.get(), bound, out);
                std::set<std::string> bodyBound = bound;
                bodyBound.insert(scan->itemName);
                if (!scan->indexName.empty()) {
                    bodyBound.insert(scan->indexName);
                }
                collectFreeBlock(scan->body.get(), bodyBound, out);
            } else if (const auto* pick =
                           dynamic_cast<const PickStmt*>(stmt)) {
                collectFreeExpr(pick->value.get(), bound, out);
                for (const auto& branch : pick->branches) {
                    std::set<std::string> branchBound = bound;
                    for (const auto& binding : branch.bindings) {
                        branchBound.insert(binding);
                    }
                    collectFreeBlock(branch.body.get(), branchBound,
                                     out);
                }
            } else if (const auto* scope =
                           dynamic_cast<const ScopeStmt*>(stmt)) {
                collectFreeBlock(scope->body.get(), bound, out);
            } else if (dynamic_cast<const RawStmt*>(stmt)) {
                out.hasRaw = true;
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(stmt)) {
                collectFreeExpr(exprStmt->expr.get(), bound, out);
            } else if (const auto* nested =
                           dynamic_cast<const BlockStmt*>(stmt)) {
                collectFreeBlock(nested, bound, out);
            }
        }
    }

    // Provenance of a closure value: the union of its
    // captured carrier/fn bindings' provenance. An owning
    // (`move`) capture of an owned/plain value contributes
    // nothing -- the environment owns it. A borrow capture
    // of an owned/plain value keeps the stack environment
    // in the value, so its provenance is unproven here and
    // semantic analysis rejects its escape by name. A
    // captured static Pool claims its root. Assignments to
    // captured bindings and stores through captured places
    // happen when the closure is called, so they widen the
    // environment / unprove the store effects.
    Provenance classifyClosure(const ClosureExpr* closure,
                               ProvenanceEnv& env,
                               std::vector<Provenance>& returns,
                               const std::string& selfType) {
        ClosureFreeVars freeVars;
        std::set<std::string> bound;
        for (const auto& param : closure->params) {
            bound.insert(param.name);
        }
        collectFreeExpr(closure->bodyExpr.get(), bound, freeVars);
        collectFreeBlock(closure->bodyBlock.get(), bound, freeVars);
        if (freeVars.hasRaw) {
            for (auto& [name, value] : env) {
                (void)name;
                value.prov = unknownProvenance();
            }
            currentStoreUnknown = true;
            return unknownProvenance();
        }
        if (freeVars.storesThroughFreePlace) {
            currentStoreUnknown = true;
        }
        Provenance joined;
        for (const std::string& name : freeVars.names) {
            const auto found = env.find(name);
            if (found == env.end()) {
                if (staticPools.contains(name)) {
                    const std::string claim = nominalTypeIdentity(
                        context.moduleName, name);
                    joined.staticClaims.insert(claim);
                    joined.expr.staticClaims.insert(claim);
                }
                continue;
            }
            const bool carries =
                found->second.typePattern.has_value() &&
                patternMayCarry(*found->second.typePattern);
            const bool tracked = carries ||
                !found->second.prov.sources.empty() ||
                !found->second.prov.staticClaims.empty() ||
                found->second.prov.unknown;
            if (!tracked) {
                if (!closure->isMove) {
                    // Borrow environment over an owned/plain
                    // capture: escape is rejected by name in
                    // the defining module; stay unproven.
                    joined = joinProvenance(joined,
                                            unknownProvenance());
                }
                continue;
            }
            joined = joinProvenance(joined, found->second.prov);
        }
        for (const auto& [name, value] : freeVars.assignments) {
            const auto found = env.find(name);
            if (found != env.end()) {
                found->second.prov = joinProvenance(
                    found->second.prov,
                    classify(value, env, returns, selfType));
            }
        }
        return joined;
    }

    Provenance classify(const Expr* expr, ProvenanceEnv& env,
                        std::vector<Provenance>& returns,
                        const std::string& selfType) {
        if (!expr) {
            return unknownProvenance();
        }
        if (dynamic_cast<const StringExpr*>(expr)) {
            return Provenance{};
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(expr)) {
            for (const FStringPart& part : fstring->parts) {
                if (part.expr) {
                    classify(part.expr.get(), env, returns,
                             selfType);
                }
            }
            return Provenance{};
        }
        if (dynamic_cast<const BoolExpr*>(expr) ||
            dynamic_cast<const IntExpr*>(expr) ||
            dynamic_cast<const FloatExpr*>(expr) ||
            dynamic_cast<const CharExpr*>(expr)) {
            Provenance result;
            result.unknown = true;
            result.exprKnown = false;
            return result;
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(expr)) {
            // Union (integration batch 32): the closure value
            // carries both summaries. Its implicit
            // provenance is the captured bindings'
            // may-set (classifyClosure: which source
            // parameters it may borrow from, which
            // static Pools it claims); its nested claim
            // summary comes from analyzing the body
            // (a closure returning a claiming closure
            // claims one depth deeper, a closure
            // returning a claimed view claims at
            // depth 1). Effects inside the body happen
            // when it is called, not when it is
            // created, so they do not count as this
            // body's effects, and neither do the
            // captured-assignment right-hand sides
            // classifyClosure widens with.
            ++suppressEffects;
            Provenance captured = classifyClosure(
                closure, env, returns, selfType);
            --suppressEffects;
            ProvenanceEnv bodyEnv = env;
            std::set<std::string> ownPlaceholderIds;
            for (size_t i = 0; i < closure->params.size();
                 ++i) {
                const ClosureParam& param =
                    closure->params[i];
                EnvValue value;
                value.prov = unknownProvenance();
                FnClaimSummary::ClaimDep seed;
                seed.input = i;
                seed.identityPlaceholder = true;
                seed.placeholderId =
                    "closure-param:" +
                    std::to_string(
                        reinterpret_cast<uintptr_t>(
                            closure)) +
                    ":" + param.name;
                ownPlaceholderIds.insert(seed.placeholderId);
                // Provenance stays unknown (the captured
                // sources are the actual closure's), but
                // the claim summary is the symbolic seed,
                // not unknown.
                value.prov.claim = FnClaimSummary{};
                value.prov.event = FnClaimSummary{};
                value.prov.claim.callDeps[""][1].insert(
                    std::move(seed));
                setEnvPattern(value,
                              patternOf(param.type.get()));
                bodyEnv[param.name] = value;
            }
            FnClaimSummary claim;
            ++suppressEffects;
            ++closureReturnDepth;
            closureClaimSinks.push_back(
                ClosureClaimSink{suppressEffects, {}});
            if (closure->bodyExpr) {
                const Provenance body = classify(
                    closure->bodyExpr.get(), bodyEnv, returns,
                    selfType);
                const auto pattern = inferTypePattern(
                    closure->bodyExpr.get(), bodyEnv, selfType);
                if (!pattern.has_value() ||
                    patternMayHoldFn(*pattern)) {
                    unionClaimSummary(
                        claim,
                        shiftedUpClaimSummary(body.claim));
                }
                // The claim event the body makes when
                // called counts whatever it returns: a
                // scalar-returning claimer claims at
                // depth 1 exactly as a view-returning
                // one does.
                unionClaimSummary(claim, body.event);
            } else if (closure->bodyBlock) {
                std::vector<Provenance> closureReturns;
                const auto tail = processBlock(
                    closure->bodyBlock.get(), bodyEnv,
                    closureReturns, selfType, true);
                for (const Provenance& part : closureReturns) {
                    unionClaimSummary(claim, part.claim);
                    unionClaimSummary(claim, part.event);
                }
                if (tail.has_value()) {
                    unionClaimSummary(claim, tail->claim);
                    unionClaimSummary(claim, tail->event);
                }
                if (closureReturns.empty() && !tail.has_value()) {
                    claim = unknownClaimSummary();
                }
            } else {
                claim = unknownClaimSummary();
            }
            const std::set<std::string> bodyClaimRoots =
                closureClaimSinks.back().roots;
            closureClaimSinks.pop_back();
            if (!bodyClaimRoots.empty() && !claim.unknown) {
                claim.claims[""][1].insert(bodyClaimRoots.begin(),
                                           bodyClaimRoots.end());
            }
            routeClosureClaimDeps(claim, ownPlaceholderIds);
            --closureReturnDepth;
            --suppressEffects;
            // A closure body may assign a captured
            // binding when called later: the binding's
            // claim summary and live claims union what
            // the body may have stored. Its borrow
            // provenance keeps the widening
            // classifyClosure already joined from the
            // assignment right-hand sides, so an exact
            // source set proven before the closure
            // stays exact after it.
            for (auto& [name, value] : env) {
                const auto bodyFound = bodyEnv.find(name);
                if (bodyFound == bodyEnv.end()) {
                    continue;
                }
                unionClaimSummary(
                    value.prov.claim,
                    bodyFound->second.prov.claim);
                unionClaimSummary(
                    value.prov.event,
                    bodyFound->second.prov.event);
                for (const auto& [key, count] :
                     bodyFound->second.liveClaims) {
                    size_t& stored = value.liveClaims[key];
                    stored = std::max(stored, count);
                    const auto keyFound =
                        bodyFound->second.liveClaimKeys.find(
                            key);
                    if (keyFound !=
                        bodyFound->second.liveClaimKeys.end()) {
                        value.liveClaimKeys[key] =
                            keyFound->second;
                    }
                }
            }
            // Creating the closure makes no claim
            // event, and a captured closure's own
            // summary is not this value's: only the
            // body-derived summary above is, shifted
            // by the call that runs the body.
            captured.claim = claim;
            captured.event = FnClaimSummary{};
            captured.eventCounts.clear();
            captured.eventKeys.clear();
            captured.eventPairs.clear();
            return captured;
        }
        if (const auto* ident = dynamic_cast<const IdentExpr*>(expr)) {
            const auto found = env.find(ident->name);
            if (found != env.end()) {
                return found->second.prov;
            }
            if (statics.contains(ident->name) || ident->name == "None") {
                // A static Pool named in a view exclusively
                // claims its root; a scalar/text static is
                // shared and borrows no owner.
                Provenance result;
                if (staticPools.contains(ident->name)) {
                    const std::string claim = nominalTypeIdentity(
                        context.moduleName, ident->name);
                    result.staticClaims.insert(claim);
                    result.expr.staticClaims.insert(claim);
                    result.event.claims[""][1].insert(claim);
                    EffectKey key;
                    key.kind = EffectKey::Kind::Root;
                    key.root = claim;
                    addEventCount(result, key, 1);
                }
                return result;
            }
            return unknownProvenance();
        }
        if (const auto* member = dynamic_cast<const MemberExpr*>(expr)) {
            Provenance object =
                classify(member->object.get(), env, returns, selfType);
            object.claim = claimSummaryAtPath(
                object.claim, "." + member->member);
            object.event = FnClaimSummary{};
            object.eventCounts.clear();
            object.eventKeys.clear();
            if (!object.expr.selfPaths.empty()) {
                const std::string root =
                    placeRootName(member->object.get());
                const auto found = env.find(root);
                if (!root.empty() && found != env.end() &&
                    !found->second.paramIndex.has_value()) {
                    object.expr.localPaths[root].insert(
                        object.expr.selfPaths.begin(),
                        object.expr.selfPaths.end());
                } else if (found != env.end() &&
                           found->second.paramIndex
                               .has_value()) {
                    const size_t place =
                        *found->second.paramIndex;
                    object.sources.insert(place);
                    object.expr.params.insert(place);
                    object.expr.paramPaths[place].insert(
                        object.expr.selfPaths.begin(),
                        object.expr.selfPaths.end());
                }
                object.expr.selfPaths.clear();
            }
            return object;
        }
        if (const auto* index = dynamic_cast<const IndexExpr*>(expr)) {
            Provenance object =
                classify(index->object.get(), env, returns, selfType);
            classify(index->index.get(), env, returns, selfType);
            std::optional<size_t> literalIndex;
            if (const auto* literal =
                    dynamic_cast<const IntExpr*>(
                        index->index.get());
                literal && !literal->value.empty() &&
                std::all_of(literal->value.begin(),
                            literal->value.end(),
                            [](char c) {
                                return c >= '0' && c <= '9';
                            })) {
                literalIndex = static_cast<size_t>(
                    std::stoull(literal->value));
            }
            object.claim = claimSummaryAtElement(
                object.claim, literalIndex);
            object.event = FnClaimSummary{};
            object.eventCounts.clear();
            object.eventKeys.clear();
            return object;
        }
        if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
            Provenance result = classify(
                borrow->target.get(), env, returns, selfType);
            const std::string root =
                placeRootName(borrow->target.get());
            const auto found = env.find(root);
            if (!root.empty() && found != env.end() &&
                !found->second.paramIndex.has_value()) {
                std::vector<std::string> placePath;
                for (const Expr* place =
                         borrow->target.get();
                     place;) {
                    if (const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                place)) {
                        placePath.insert(placePath.begin(),
                                         member->member);
                        place = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       place)) {
                        placePath.insert(placePath.begin(),
                                         "[]");
                        place = index->object.get();
                    } else if (const auto* inner =
                                   dynamic_cast<
                                       const BorrowExpr*>(
                                       place)) {
                        place = inner->target.get();
                    } else {
                        break;
                    }
                }
                result.expr.localPaths[root].insert(placePath);
            }
            return result;
        }
        if (const auto* ifExpr = dynamic_cast<const IfExpr*>(expr)) {
            classify(ifExpr->condition.get(), env, returns, selfType);
            const ProvenanceEnv base = env;
            Provenance joined;
            bool any = false;
            bool tailMissing = false;
            size_t branchIndex = 0;
            for (const BlockStmt* branch :
                 {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()}) {
                if (!branch) {
                    ++branchIndex;
                    continue;
                }
                ProvenanceEnv branchEnv = base;
                pairBranches.emplace_back(ifExpr, branchIndex++,
                                          pairLoops);
                const auto tail =
                    processBlock(branch, branchEnv, returns, selfType);
                pairBranches.pop_back();
                // Assignments to outer carriers inside the
                // branch survive it on that path; every branch
                // must be walked before the unknown verdict
                // (adversarial audit (integration batch 26)).
                mergeEnv(env, branchEnv);
                if (!tail.has_value()) {
                    tailMissing = true;
                    continue;
                }
                joined = joinProvenance(joined, *tail);
                any = true;
            }
            return any && !tailMissing ? joined
                                        : unknownProvenance();
        }
        if (const auto* pick = dynamic_cast<const PickExpr*>(expr)) {
            const Provenance scrutinee =
                classify(pick->value.get(), env, returns, selfType);
            const auto scrutineePattern =
                inferTypePattern(pick->value.get(), env, selfType);
            const ProvenanceEnv base = env;
            Provenance joined;
            bool tailMissing = false;
            size_t branchIndex = 0;
            for (const auto& branch : pick->branches) {
                if (!branch.body) {
                    tailMissing = true;
                    ++branchIndex;
                    continue;
                }
                ProvenanceEnv branchEnv = base;
                pairBranches.emplace_back(pick, branchIndex++,
                                          pairLoops);
                for (const auto& binding : branch.bindings) {
                    EnvValue bound;
                    bound.prov = scrutinee;
                    bound.prov.claim = claimSummaryAtPath(
                        scrutinee.claim, "[]");
                    bound.liveClaims = scrutinee.eventCounts;
                    bound.liveClaimKeys = scrutinee.eventKeys;
                    std::optional<ResolvedType> payload;
                    if (scrutineePattern.has_value() &&
                        !scrutineePattern->params.empty()) {
                        payload = scrutineePattern->params.front();
                    }
                    setEnvPattern(bound, payload);
                    branchEnv[binding] = bound;
                }
                const auto tail =
                    processBlock(branch.body.get(), branchEnv, returns,
                                 selfType);
                pairBranches.pop_back();
                for (const auto& binding : branch.bindings) {
                    branchEnv.erase(binding);
                }
                mergeEnv(env, branchEnv);
                if (!tail.has_value()) {
                    tailMissing = true;
                    continue;
                }
                joined = joinProvenance(joined, *tail);
            }
            return pick->branches.empty() || tailMissing
                ? unknownProvenance()
                : joined;
        }
        if (const auto* call = dynamic_cast<const CallExpr*>(expr)) {
            Provenance result =
                classifyCall(call, env, returns, selfType);
            recordClaimEvent(result, env);
            return result;
        }
        if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
            Provenance joined;
            FnClaimSummary claim;
            for (size_t i = 0; i < tuple->elements.size(); ++i) {
                const Provenance element = classify(
                    tuple->elements[i].get(), env, returns, selfType);
                unionClaimSummary(
                    claim,
                    prefixedClaimSummary(
                        element.claim, "." + std::to_string(i)));
                joined = joinProvenance(joined, element, true);
            }
            joined.claim = claim;
            recordClaimEvent(joined, env);
            return joined;
        }
        if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
            Provenance joined;
            FnClaimSummary claim;
            for (size_t i = 0; i < array->elements.size();
                 ++i) {
                const Provenance value = classify(
                    array->elements[i].get(), env, returns,
                    selfType);
                const std::string prefix =
                    array->isSet || array->isMap
                        ? "[]"
                        : "[]" + std::to_string(i);
                unionClaimSummary(
                    claim,
                    prefixedClaimSummary(value.claim, prefix));
                joined = joinProvenance(joined, value, true);
            }
            joined.claim = claim;
            recordClaimEvent(joined, env);
            return joined;
        }
        if (const auto* shape = dynamic_cast<const ShapeInitExpr*>(expr)) {
            Provenance joined;
            FnClaimSummary claim;
            for (const auto& field : shape->fields) {
                const Provenance value = classify(
                    field.value.get(), env, returns, selfType);
                unionClaimSummary(
                    claim,
                    prefixedClaimSummary(value.claim,
                                         "." + field.name));
                joined = joinProvenance(joined, value, true);
            }
            joined.claim = claim;
            recordClaimEvent(joined, env);
            return joined;
        }
        if (const auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
            Provenance result =
                classifyBinary(binary, env, returns, selfType);
            recordClaimEvent(result, env);
            return result;
        }
        if (const auto* unary = dynamic_cast<const UnaryExpr*>(expr)) {
            Provenance operand =
                classify(unary->operand.get(), env, returns, selfType);
            operand.claim = FnClaimSummary{};
            operand.event = FnClaimSummary{};
            operand.eventCounts.clear();
            operand.eventKeys.clear();
            return operand;
        }
        Provenance result = unknownProvenance();
        const auto pattern =
            inferTypePattern(expr, env, selfType);
        if (pattern.has_value() && !patternMayHoldFn(*pattern)) {
            result.claim = FnClaimSummary{};
        }
        if (pattern.has_value() &&
            !patternCarriesBorrow(*pattern)) {
            result.event = FnClaimSummary{};
        }
        return result;
    }

    Provenance classifyBinary(const BinaryExpr* binary,
                              ProvenanceEnv& env,
                              std::vector<Provenance>& returns,
                              const std::string& selfType) {
        Provenance left =
            classify(binary->left.get(), env, returns, selfType);
        if (binary->op == "and" || binary->op == "or") {
            // The right operand may not execute; its
            // assignments merge with the pre-operand state.
            ProvenanceEnv rightEnv = env;
            const Provenance right =
                classify(binary->right.get(), rightEnv, returns,
                         selfType);
            mergeEnv(env, rightEnv);
            Provenance joined = joinProvenance(left, right);
            joined.claim = FnClaimSummary{};
            joined.event = FnClaimSummary{};
            joined.eventCounts.clear();
            joined.eventKeys.clear();
            return joined;
        }
        const Provenance right =
            classify(binary->right.get(), env, returns, selfType);
        const std::string methodName =
            binary->op == "+"   ? "add"
            : binary->op == "-" ? "sub"
            : binary->op == "*" ? "mul"
            : binary->op == "/" ? "div"
                                : "";
        if (!methodName.empty()) {
            // An operator is an implicit method call: record
            // the same term the explicit call records, so a
            // bound operator's subset narrows per
            // instantiation instead of joining both operands
            // forever.
            const auto leftPattern =
                inferTypePattern(binary->left.get(), env, selfType);
            const auto rightPattern =
                inferTypePattern(binary->right.get(), env, selfType);
            if (leftPattern.has_value() && leftPattern->isGeneric) {
                const BorrowContract* contract = nullptr;
                if (const BoundInfo* bound = boundProviding(
                        leftPattern->name, methodName, contract)) {
                    recordPairUnknownCall(
                        {left, right},
                        {binary->left.get(), binary->right.get()},
                        {leftPattern, rightPattern}, env);
                    return dispatchTerm(*bound, *contract, methodName,
                                        *leftPattern, left, {right});
                }
            } else if (leftPattern.has_value()) {
                const auto siblings =
                    methods.find(leftPattern->name + "." + methodName);
                if (siblings != methods.end() &&
                    siblings->second.size() == 1) {
                    const ProveResult proven =
                        proveSibling(siblings->second.front());
                    if (proven.fnConflictProven &&
                        !visiting.contains(
                            siblings->second.front().fn)) {
                        recordPairProvenCall(
                            proven.fnConflictPairs,
                            proven.fnMutatedPaths, {left, right},
                            {binary->left.get(),
                             binary->right.get()},
                            {leftPattern, rightPattern}, env);
                    } else {
                        recordPairUnknownCall(
                            {left, right},
                            {binary->left.get(),
                             binary->right.get()},
                            {leftPattern, rightPattern}, env);
                    }
                    return siblingTerm(
                        siblings->second.front(), true, left, {right},
                        leftPattern, {rightPattern}, nullptr);
                }
                if (const auto* imported = importedMethod(
                        *leftPattern, methodName)) {
                    if (imported->fnConflictProven) {
                        recordPairProvenCall(
                            imported->fnConflictPairs,
                            imported->fnMutatedPaths, {left, right},
                            {binary->left.get(),
                             binary->right.get()},
                            {leftPattern, rightPattern}, env);
                    } else {
                        recordPairUnknownCall(
                            {left, right},
                            {binary->left.get(),
                             binary->right.get()},
                            {leftPattern, rightPattern}, env);
                    }
                    return importedTerm(*imported, true, left, {right},
                                        leftPattern, {rightPattern},
                                        nullptr);
                }
            }
        }
        Provenance joined = joinProvenance(left, right);
        joined.claim = FnClaimSummary{};
        joined.event = FnClaimSummary{};
        joined.eventCounts.clear();
        joined.eventKeys.clear();
        return joined;
    }

    // The one imported method matching this receiver
    // pattern and name, by nominal identity when both sides
    // carry one. Nullptr when none or several distinct
    // declarations match: the walk then joins candidates.
    const FunctionSignature* importedMethod(
        const ResolvedType& receiverPattern,
        const std::string& methodName) const {
        const FunctionSignature* found = nullptr;
        for (const auto& signature : context.importedMethods) {
            if (!signature.receiverType.has_value() ||
                signature.identity.empty()) {
                continue;
            }
            const size_t dot = signature.identity.rfind('.');
            if (dot == std::string::npos ||
                signature.identity.substr(dot + 1) != methodName) {
                continue;
            }
            const ResolvedType& pattern = *signature.receiverType;
            const bool matches =
                !pattern.nominalIdentity.empty() &&
                        !receiverPattern.nominalIdentity.empty()
                    ? pattern.nominalIdentity ==
                          receiverPattern.nominalIdentity
                    : canonicalHead(pattern.name) ==
                          canonicalHead(receiverPattern.name);
            if (!matches) {
                continue;
            }
            if (found && found->identity != signature.identity) {
                return nullptr;
            }
            found = &signature;
        }
        return found;
    }

    // Provenance of a closure call's result (union
    // integration batch 32): the result may borrow from the
    // closure value's own captures and from every
    // provenance-carrying argument, so its implicit
    // provenance is that union -- a parameter maker
    // `wrap(m) { return m() }` borrows from `m`, exactly
    // as returning `m` itself would. An input whose
    // provenance is unproven poisons the result; the
    // export summary then falls back conservatively,
    // never to a guessed source. `inputs[0]` is the
    // closure value (or its holder), the rest arguments.
    Provenance closureCallProvenance(
        const std::vector<Provenance>& inputs,
        const std::vector<std::optional<ResolvedType>>& patterns) {
        Provenance result;
        for (size_t i = 0; i < inputs.size(); ++i) {
            const bool carries =
                i == 0 || i >= patterns.size() ||
                !patterns[i].has_value() ||
                patternMayCarry(*patterns[i]);
            if (!carries) {
                continue;
            }
            if (inputs[i].unknown) {
                result.unknown = true;
                result.exprKnown = false;
            }
            result.sources.insert(inputs[i].sources.begin(),
                                  inputs[i].sources.end());
            result.staticClaims.insert(
                inputs[i].staticClaims.begin(),
                inputs[i].staticClaims.end());
            if (result.exprKnown && inputs[i].exprKnown) {
                result.expr = unionViewSources(
                    std::move(result.expr), inputs[i].expr);
            } else {
                result.exprKnown = false;
                result.expr = ViewSourceExpr{};
            }
        }
        return result;
    }

    Provenance classifyCall(const CallExpr* call, ProvenanceEnv& env,
                            std::vector<Provenance>& returns,
                            const std::string& selfType) {
        if (const auto* callee =
                dynamic_cast<const IdentExpr*>(call->callee.get())) {
            if ((callee->name == "Some" || callee->name == "Ok") &&
                call->args.size() == 1) {
                Provenance result = classify(
                    call->args.front().get(), env, returns, selfType);
                result.claim =
                    prefixedClaimSummary(result.claim, "[]");
                return result;
            }
            if (callee->name == "Fail") {
                for (const auto& arg : call->args) {
                    classify(arg.get(), env, returns, selfType);
                }
                return Provenance{};
            }
            if (env.contains(callee->name)) {
                std::vector<Provenance> inputs;
                std::vector<const Expr*> places;
                std::vector<std::optional<ResolvedType>> patterns;
                inputs.push_back(env[callee->name].prov);
                places.push_back(call->callee.get());
                patterns.push_back(env[callee->name].typePattern);
                for (const auto& arg : call->args) {
                    inputs.push_back(classify(arg.get(), env, returns,
                                              selfType));
                    places.push_back(arg.get());
                    patterns.push_back(
                        inferTypePattern(arg.get(), env, selfType));
                }
                recordUnknownCallStores(inputs, places, patterns, env);
                recordPairUnknownCall(inputs, places, patterns, env,
                                      1);
                // Calling a closure value: its summary one
                // depth down is the result, its depth-1
                // claims are the claim event, and its
                // implicit provenance is the callee's own
                // capture sources union the carrying
                // arguments'.
                Provenance result =
                    closureCallProvenance(inputs, patterns);
                const FnClaimSummary calleeClaim =
                    env[callee->name].prov.claim;
                result.claim =
                    shiftedDownClaimSummary(calleeClaim);
                std::vector<FnClaimSummary> argClaims;
                for (size_t i = 1; i < inputs.size(); ++i) {
                    argClaims.push_back(inputs[i].claim);
                }
                eventFromSummary(calleeClaim, result,
                                 argClaims);
                return result;
            }
        }
        std::vector<Provenance> args;
        std::vector<const Expr*> argPlaces;
        std::vector<std::optional<ResolvedType>> argPatterns;
        for (const auto& arg : call->args) {
            args.push_back(classify(arg.get(), env, returns, selfType));
            argPlaces.push_back(arg.get());
            argPatterns.push_back(
                inferTypePattern(arg.get(), env, selfType));
            // A `ref mut` carrier argument may be retargeted by
            // the callee; it proves nothing afterwards.
            if (const auto* borrow =
                    dynamic_cast<const BorrowExpr*>(arg.get());
                borrow && borrow->isMutable) {
                if (const auto* target =
                        dynamic_cast<const IdentExpr*>(borrow->target.get());
                    target && env.contains(target->name)) {
                    env[target->name].prov = unknownProvenance();
                }
            }
        }
        if (const auto* callee =
                dynamic_cast<const IdentExpr*>(call->callee.get())) {
            const auto siblings = functions.find(callee->name);
            if (siblings != functions.end()) {
                if (siblings->second.size() == 1) {
                    const BorrowSibling& sibling =
                        siblings->second.front();
                    const ProveResult proven = proveSiblingAt(
                        sibling, std::nullopt, argPatterns);
                    recordProvenCallStores(
                        proven.storeEffectsProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t,
                                  FunctionSignature::StoreEffect>>(
                                  proven.storeEffects)
                            : std::nullopt,
                        args, argPlaces, argPatterns, env,
                        proven.storeClaimSummariesProven &&
                                !visiting.contains(sibling.fn)
                            ? std::optional<std::map<
                                  size_t, FnClaimSummary>>(
                                  proven.storeClaimSummaries)
                            : std::nullopt);
                    if (proven.fnConflictProven &&
                        !visiting.contains(sibling.fn)) {
                        recordPairProvenCall(
                            proven.fnConflictPairs,
                            proven.fnMutatedPaths, args, argPlaces,
                            argPatterns, env);
                    } else {
                        recordPairUnknownCall(args, argPlaces,
                                              argPatterns, env);
                    }
                    return siblingTerm(sibling, false, Provenance{},
                                       args, std::nullopt,
                                       argPatterns, &call->typeArgs);
                }
                recordUnknownCallStores(args, argPlaces, argPatterns,
                                        env);
                recordPairUnknownCall(args, argPlaces, argPatterns,
                                      env);
                Provenance joined;
                for (const BorrowSibling& sibling : siblings->second) {
                    joined = joinProvenance(
                        joined,
                        mapSiblingSource(sibling, false, Provenance{},
                                         args));
                }
                joined.exprKnown = false;
                return joined;
            }
            const auto imported =
                context.importedFunctions.find(callee->name);
            if (imported != context.importedFunctions.end() &&
                !imported->second.identity.empty()) {
                recordProvenCallStores(
                    imported->second.storeEffectsProven
                        ? std::optional<std::map<
                              size_t, FunctionSignature::StoreEffect>>(
                              imported->second.storeEffects)
                        : std::nullopt,
                    args, argPlaces, argPatterns, env,
                    imported->second.storeClaimSummariesProven
                        ? std::optional<std::map<
                              size_t, FnClaimSummary>>(
                              imported->second
                                  .storeClaimSummaries)
                        : std::nullopt);
                if (imported->second.fnConflictProven) {
                    recordPairProvenCall(
                        imported->second.fnConflictPairs,
                        imported->second.fnMutatedPaths, args,
                        argPlaces, argPatterns, env);
                } else {
                    recordPairUnknownCall(args, argPlaces,
                                          argPatterns, env);
                }
                return importedTerm(imported->second, false,
                                    Provenance{}, args, std::nullopt,
                                    argPatterns, &call->typeArgs);
            }
            // Any other call may hand back a borrow of any
            // argument, so the result's provenance joins them:
            // a complete equation for a safe callee. It may
            // also store into a `ref mut` fn-container
            // argument, recorded conservatively.
            recordUnknownCallStores(args, argPlaces, argPatterns, env);
            recordPairUnknownCall(args, argPlaces, argPatterns, env);
            Provenance joined;
            bool mayClaim = false;
            for (size_t i = 0; i < args.size(); ++i) {
                joined = joinProvenance(joined, args[i]);
                mayClaim = mayClaim ||
                    !args[i].eventCounts.empty() ||
                    summaryHasFnDeepClaim(args[i].claim) ||
                    (args[i].claim.unknown &&
                     (!argPatterns[i].has_value() ||
                      patternMayHoldFn(*argPatterns[i])));
            }
            joined.claim = unknownClaimSummary();
            joined.event = mayClaim ? unknownClaimSummary()
                                    : FnClaimSummary{};
            joined.eventCounts.clear();
            joined.eventKeys.clear();
            return joined;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(call->callee.get())) {
            const auto* objectIdent =
                dynamic_cast<const IdentExpr*>(member->object.get());
            // `pool.take()` on a static Pool claims the
            // exclusive root, so a downgraded return still
            // guards it at the importer.
            if (objectIdent && member->member == "take" &&
                !env.contains(objectIdent->name) &&
                staticPools.contains(objectIdent->name)) {
                Provenance result;
                const std::string claim = nominalTypeIdentity(
                    context.moduleName, objectIdent->name);
                result.staticClaims.insert(claim);
                result.expr.staticClaims.insert(claim);
                result.event.claims[""][1].insert(claim);
                EffectKey key;
                key.kind = EffectKey::Kind::Root;
                key.root = claim;
                addEventCount(result, key, 1);
                return result;
            }
            // Module-qualified imported function:
            // `lib.grab(...)` forwards to the exported
            // declaration whose equation travels with it.
            if (objectIdent && !env.contains(objectIdent->name)) {
                const auto moduleIt =
                    context.moduleFunctions.find(objectIdent->name);
                if (moduleIt != context.moduleFunctions.end()) {
                    const auto fnIt =
                        moduleIt->second.find(member->member);
                    if (fnIt != moduleIt->second.end() &&
                        !fnIt->second.identity.empty()) {
                        recordProvenCallStores(
                            fnIt->second.storeEffectsProven
                                ? std::optional<std::map<
                                      size_t,
                                      FunctionSignature::StoreEffect>>(
                                      fnIt->second.storeEffects)
                                : std::nullopt,
                            args, argPlaces, argPatterns, env,
                            fnIt->second.storeClaimSummariesProven
                                ? std::optional<std::map<
                                      size_t, FnClaimSummary>>(
                                      fnIt->second
                                          .storeClaimSummaries)
                                : std::nullopt);
                        if (fnIt->second.fnConflictProven) {
                            recordPairProvenCall(
                                fnIt->second.fnConflictPairs,
                                fnIt->second.fnMutatedPaths, args,
                                argPlaces, argPatterns, env);
                        } else {
                            recordPairUnknownCall(
                                args, argPlaces, argPatterns, env);
                        }
                        return importedTerm(
                            fnIt->second, false, Provenance{}, args,
                            std::nullopt, argPatterns, &call->typeArgs);
                    }
                }
            }
            const bool objectIsValue =
                !objectIdent || env.contains(objectIdent->name) ||
                statics.contains(objectIdent->name);
            const Provenance receiver = objectIsValue
                ? classify(member->object.get(), env, returns, selfType)
                : Provenance{};
            std::optional<ResolvedType> receiverPattern =
                objectIsValue
                    ? inferTypePattern(member->object.get(), env,
                                       selfType)
                    : std::nullopt;
            if (!objectIsValue && objectIdent) {
                // A type-name receiver: a static associated
                // call (`Holder.make(...)`, `T.make(...)`
                // through a bound). The pattern is the named
                // type, generic when it names a frame
                // parameter.
                ResolvedType pattern;
                pattern.name = canonicalHead(objectIdent->name);
                pattern.category = TypeCategory::Owned;
                const Frame& frame = currentFrame();
                pattern.isGeneric =
                    std::find(frame.typeParams.begin(),
                              frame.typeParams.end(),
                              objectIdent->name) !=
                    frame.typeParams.end();
                const auto identity =
                    context.typeIdentities.find(objectIdent->name);
                if (identity != context.typeIdentities.end() &&
                    !pattern.isGeneric) {
                    pattern.nominalIdentity = identity->second;
                }
                for (const auto& arg : member->typeArgs) {
                    if (const auto inner = patternOf(arg.get())) {
                        pattern.params.push_back(
                            stripPatternView(*inner));
                    }
                }
                receiverPattern = pattern;
            }
            const std::string receiverType = receiverPattern.has_value()
                ? receiverPattern->name
                : std::string{};
            // Method inputs for store-effect composition:
            // receiver first (self is 0), then arguments. A
            // type-name receiver has no place; its pattern
            // carries no `ref mut`, so it is never a target.
            std::vector<Provenance> methodInputs = {receiver};
            methodInputs.insert(methodInputs.end(), args.begin(),
                                args.end());
            std::vector<const Expr*> methodPlaces = {
                objectIsValue ? member->object.get() : nullptr};
            methodPlaces.insert(methodPlaces.end(), argPlaces.begin(),
                                argPlaces.end());
            std::vector<std::optional<ResolvedType>> methodPatterns =
                {receiverPattern};
            methodPatterns.insert(methodPatterns.end(),
                                  argPatterns.begin(),
                                  argPatterns.end());
            // A closure stored in a shape field: `h.f()`
            // calls the field's summary one depth down.
            if (objectIsValue && receiverPattern.has_value()) {
                const auto shapeIt =
                    context.shapes.find(receiverType);
                const auto identityShapeIt =
                    receiverPattern->nominalIdentity.empty()
                        ? context.shapes.end()
                        : context.shapes.find(
                              receiverPattern->nominalIdentity);
                const BorrowShapeInfo* shape =
                    identityShapeIt != context.shapes.end()
                        ? &identityShapeIt->second
                        : shapeIt != context.shapes.end()
                            ? &shapeIt->second
                            : nullptr;
                if (shape && shape->fields.contains(member->member)) {
                    Provenance result = closureCallProvenance(
                        methodInputs, methodPatterns);
                    const FnClaimSummary fieldClaim =
                        claimSummaryAtPath(
                            receiver.claim, "." + member->member);
                    result.claim =
                        shiftedDownClaimSummary(fieldClaim);
                    eventFromSummary(fieldClaim, result);
                    recordUnknownCallStores(
                        methodInputs, methodPlaces,
                        methodPatterns, env);
                    recordPairUnknownCall(methodInputs, methodPlaces,
                                          methodPatterns, env);
                    return result;
                }
            }
            // Bound dispatch on a generic receiver (value or
            // static): record the contract term. Only a
            // receiver of the sibling's own impl type may be
            // proven from that sibling's body instead.
            if (receiverPattern.has_value() &&
                receiverPattern->isGeneric) {
                const BorrowContract* contract = nullptr;
                if (const BoundInfo* bound = boundProviding(
                        receiverPattern->name, member->member,
                        contract)) {
                    recordUnknownCallStores(methodInputs, methodPlaces,
                                            methodPatterns, env);
                    recordPairUnknownCall(methodInputs, methodPlaces,
                                          methodPatterns, env);
                    return dispatchTerm(*bound, *contract,
                                        member->member,
                                        *receiverPattern, receiver,
                                        args);
                }
            }
            // Builtin container extraction claims nothing
            // itself: the element claim rides the receiver
            // summary. This must precede the sibling lookup,
            // whose proven effects for `Pool.get` and kin
            // are unknown (raw element access) and would
            // poison the whole exported effect summary of a
            // body that merely reads through a claimed
            // handle, letting two live claims at the
            // importer pass `check`.
            if (objectIsValue &&
                (receiverType == "Vec" ||
                 receiverType == "Array" ||
                 receiverType == "Span" ||
                 receiverType == "Queue" ||
                 receiverType == "Map" ||
                 receiverType == "Set" ||
                 receiverType == "Arena" ||
                 receiverType == "Pool" ||
                 receiverType == "Anchor")) {
                const std::string& method = member->member;
                const bool arenaLike =
                    receiverType == "Arena" ||
                    receiverType == "Pool" ||
                    receiverType == "Anchor";
                std::optional<FnClaimSummary> extracted;
                if ((method == "get" || method == "get_mut") &&
                    arenaLike) {
                    extracted = claimSummaryAtPath(
                        receiver.claim, "[]");
                } else if (((method == "get" ||
                             method == "get_mut" ||
                             method == "remove") &&
                            receiverType == "Map") ||
                           ((method == "try_get" ||
                             method == "try_get_mut") &&
                            arenaLike) ||
                           (method == "pop" &&
                            (receiverType == "Vec" ||
                             receiverType == "Queue")) ||
                           (method == "span" &&
                            (receiverType == "Vec" ||
                             receiverType == "Array" ||
                             receiverType == "Span"))) {
                    extracted = receiver.claim;
                } else if (method == "try_span" &&
                           (receiverType == "Vec" ||
                            receiverType == "Array" ||
                            receiverType == "Span")) {
                    extracted = prefixedClaimSummary(
                        receiver.claim, "[]");
                }
                if (extracted.has_value()) {
                    Provenance result = receiver;
                    result.claim = *extracted;
                    result.event = FnClaimSummary{};
                    result.eventCounts.clear();
                    result.eventKeys.clear();
                    return result;
                }
            }
            const auto siblings =
                methods.find(receiverType + "." + member->member);
            if (!receiverType.empty() && siblings != methods.end()) {
                if (siblings->second.size() == 1) {
                    const BorrowSibling& sibling =
                        siblings->second.front();
                    const bool hasSelf =
                        objectIsValue && siblingHasSelf(sibling);
                    const ProveResult proven = proveSiblingAt(
                        sibling, receiverPattern, argPatterns);
                    if (hasSelf) {
                        recordProvenCallStores(
                            proven.storeEffectsProven &&
                                    !visiting.contains(sibling.fn)
                                ? std::optional<std::map<
                                      size_t,
                                      FunctionSignature::StoreEffect>>(
                                      proven.storeEffects)
                                : std::nullopt,
                            methodInputs, methodPlaces, methodPatterns,
                            env,
                            proven.storeClaimSummariesProven &&
                                    !visiting.contains(sibling.fn)
                                ? std::optional<std::map<
                                      size_t, FnClaimSummary>>(
                                      proven.storeClaimSummaries)
                                : std::nullopt);
                    } else {
                        recordProvenCallStores(
                            proven.storeEffectsProven &&
                                    !visiting.contains(sibling.fn)
                                ? std::optional<std::map<
                                      size_t,
                                      FunctionSignature::StoreEffect>>(
                                      proven.storeEffects)
                                : std::nullopt,
                            args, argPlaces, argPatterns, env,
                            proven.storeClaimSummariesProven &&
                                    !visiting.contains(sibling.fn)
                                ? std::optional<std::map<
                                      size_t, FnClaimSummary>>(
                                      proven.storeClaimSummaries)
                                : std::nullopt);
                    }
                    if (proven.fnConflictProven &&
                        !visiting.contains(sibling.fn)) {
                        if (hasSelf) {
                            recordPairProvenCall(
                                proven.fnConflictPairs,
                                proven.fnMutatedPaths, methodInputs,
                                methodPlaces, methodPatterns, env);
                        } else {
                            recordPairProvenCall(
                                proven.fnConflictPairs,
                                proven.fnMutatedPaths, args,
                                argPlaces, argPatterns, env);
                        }
                    } else if (hasSelf) {
                        recordPairUnknownCall(methodInputs,
                                              methodPlaces,
                                              methodPatterns, env);
                    } else {
                        recordPairUnknownCall(args, argPlaces,
                                              argPatterns, env);
                    }
                    return siblingTerm(
                        sibling, hasSelf,
                        receiver, args, receiverPattern, argPatterns,
                        &member->typeArgs);
                }
                recordUnknownCallStores(methodInputs, methodPlaces,
                                        methodPatterns, env);
                recordPairUnknownCall(methodInputs, methodPlaces,
                                      methodPatterns, env);
                Provenance joined;
                for (const BorrowSibling& sibling : siblings->second) {
                    joined = joinProvenance(
                        joined,
                        mapSiblingSource(
                            sibling,
                            objectIsValue && siblingHasSelf(sibling),
                            receiver, args));
                }
                joined.exprKnown = false;
                return joined;
            }
            if (receiverPattern.has_value() &&
                !receiverPattern->isGeneric) {
                if (const auto* imported =
                        importedMethod(*receiverPattern,
                                       member->member)) {
                    const bool hasSelf =
                        objectIsValue &&
                        imported->receiverType.has_value();
                    const auto effects =
                        imported->storeEffectsProven
                            ? std::optional<std::map<
                                  size_t,
                                  FunctionSignature::StoreEffect>>(
                                  imported->storeEffects)
                            : std::nullopt;
                    if (hasSelf) {
                        recordProvenCallStores(
                            effects, methodInputs, methodPlaces,
                            methodPatterns, env,
                            imported->storeClaimSummariesProven
                                ? std::optional<std::map<
                                      size_t, FnClaimSummary>>(
                                      imported
                                          ->storeClaimSummaries)
                                : std::nullopt);
                    } else {
                        recordProvenCallStores(
                            effects, args, argPlaces, argPatterns,
                            env,
                            imported->storeClaimSummariesProven
                                ? std::optional<std::map<
                                      size_t, FnClaimSummary>>(
                                      imported
                                          ->storeClaimSummaries)
                                : std::nullopt);
                    }
                    if (imported->fnConflictProven) {
                        if (hasSelf) {
                            recordPairProvenCall(
                                imported->fnConflictPairs,
                                imported->fnMutatedPaths,
                                methodInputs, methodPlaces,
                                methodPatterns, env);
                        } else {
                            recordPairProvenCall(
                                imported->fnConflictPairs,
                                imported->fnMutatedPaths, args,
                                argPlaces, argPatterns, env);
                        }
                    } else if (hasSelf) {
                        recordPairUnknownCall(methodInputs,
                                              methodPlaces,
                                              methodPatterns, env);
                    } else {
                        recordPairUnknownCall(args, argPlaces,
                                              argPatterns, env);
                    }
                    return importedTerm(
                        *imported, hasSelf,
                        receiver, args, receiverPattern, argPatterns,
                        &member->typeArgs);
                }
            }
            // Builtin container extraction and stores: the
            // element/payload claim summary rides the
            // receiver summary at the element path, rebased
            // to wherever the result spells it, and a store
            // records the stored summary under the receiver
            // place's element path. Without this the export
            // summary of a maker returning a Queue/Vec/Map/
            // Pool (or a span/pop/get extraction inside the
            // defining body) lost the claim, and a second
            // live claim at the importer passed `check` to
            // panic `already taken` at runtime. Only the
            // builtin receiver types take this path; a user
            // method spelled `pop` on another type keeps
            // its own summary above.
            const bool containerReceiver =
                receiverType == "Vec" || receiverType == "Array" ||
                receiverType == "Span" || receiverType == "Queue" ||
                receiverType == "Map" || receiverType == "Set" ||
                receiverType == "Arena" || receiverType == "Pool" ||
                receiverType == "Anchor";
            if (!objectIsValue && containerReceiver &&
                (member->member == "default" ||
                 member->member == "new")) {
                Provenance result;
                result.exprKnown = false;
                if (receiverType == "Anchor" && !args.empty()) {
                    result = args.front();
                    result.claim = prefixedClaimSummary(
                        args.front().claim, "[]");
                    result.event = FnClaimSummary{};
                    result.eventCounts.clear();
                    result.eventKeys.clear();
                }
                return result;
            }
            if (objectIsValue && containerReceiver) {
                const std::string& method = member->member;
                Provenance result = receiver;
                result.event = FnClaimSummary{};
                result.eventCounts.clear();
                result.eventKeys.clear();
                const bool storeMethod =
                    method == "push" || method == "try_push" ||
                    method == "alloc" || method == "try_alloc" ||
                    method == "insert" || method == "replace";
                if (storeMethod && !args.empty()) {
                    const Provenance& stored =
                        (method == "insert" ||
                         method == "replace") &&
                                args.size() > 1
                            ? args[1]
                            : args.front();
                    // Receiver place path (`holder.fs`,
                    // `rows[0]`): the stored claim sits at
                    // its element path under the root.
                    std::string path;
                    const Expr* root = member->object.get();
                    std::vector<std::string> parts;
                    while (root) {
                        if (const auto* inner =
                                dynamic_cast<const MemberExpr*>(
                                    root)) {
                            parts.push_back("." + inner->member);
                            root = inner->object.get();
                        } else if (const auto* index =
                                       dynamic_cast<
                                           const IndexExpr*>(
                                           root)) {
                            parts.push_back("[]");
                            root = index->object.get();
                        } else if (const auto* borrow =
                                       dynamic_cast<
                                           const BorrowExpr*>(
                                           root)) {
                            root = borrow->target.get();
                        } else {
                            break;
                        }
                    }
                    for (auto it = parts.rbegin();
                         it != parts.rend(); ++it) {
                        path += *it;
                    }
                    const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(root);
                    Provenance storedAtPlace = stored;
                    storedAtPlace.claim = prefixedClaimSummary(
                        stored.claim, path + "[]");
                    storedAtPlace.event = FnClaimSummary{};
                    storedAtPlace.eventCounts.clear();
                    storedAtPlace.eventKeys.clear();
                    if (path.empty() && rootIdent &&
                        env.contains(rootIdent->name)) {
                        // Plain local/parameter container: the
                        // claim joins the binding summary
                        // directly, as before.
                        unionClaimSummary(
                            env[rootIdent->name].prov.claim,
                            storedAtPlace.claim);
                    }
                    // The store effect also travels in the
                    // export summary: a push through a
                    // parameter container binds the stored
                    // closure's sources to that container at
                    // the importer (union of the provenance
                    // and claim store walks).
                    recordStorePlace(member->object.get(),
                                     storedAtPlace, env,
                                     {"[]"});
                    recordPairMutationPlace(member->object.get(),
                                            env);
                    if (rootIdent &&
                        env.contains(rootIdent->name)) {
                        EnvValue& slot = env[rootIdent->name];
                        for (const auto& [key, count] :
                             stored.eventCounts) {
                            size_t& held = slot.liveClaims[key];
                            held = std::max(held, count);
                            const auto keyFound =
                                stored.eventKeys.find(key);
                            if (keyFound !=
                                stored.eventKeys.end()) {
                                slot.liveClaimKeys[key] =
                                    keyFound->second;
                            }
                        }
                        const Frame& frame = currentFrame();
                        if (std::find(
                                frame.paramNames.begin(),
                                frame.paramNames.end(),
                                rootIdent->name) !=
                            frame.paramNames.end()) {
                            noteEscapingClaim(stored);
                        }
                    }
                    if (method == "insert" &&
                        receiverType == "Map") {
                        result.claim = receiver.claim;
                    } else if (method == "replace") {
                        std::optional<size_t> literalIndex;
                        if (!call->args.empty()) {
                            if (const auto* literal =
                                    dynamic_cast<
                                        const IntExpr*>(
                                        call->args.front()
                                            .get());
                                literal &&
                                !literal->value.empty() &&
                                std::all_of(
                                    literal->value.begin(),
                                    literal->value.end(),
                                    [](char c) {
                                        return c >= '0' &&
                                            c <= '9';
                                    })) {
                                literalIndex =
                                    static_cast<size_t>(
                                        std::stoull(
                                            literal->value));
                            }
                        }
                        result.claim = claimSummaryAtElement(
                            receiver.claim, literalIndex);
                    } else if (method == "try_push") {
                        result.claim = prefixedClaimSummary(
                            stored.claim, "[]");
                        result.sources = stored.sources;
                        result.staticClaims =
                            stored.staticClaims;
                        result.expr = stored.expr;
                        result.exprKnown = stored.exprKnown;
                        result.unknown = stored.unknown;
                    } else {
                        result.claim = FnClaimSummary{};
                        result.sources.clear();
                        result.staticClaims.clear();
                        result.expr = ViewSourceExpr{};
                        result.exprKnown = true;
                        result.unknown = false;
                    }
                    return result;
                }
                if ((method == "get" || method == "get_mut") &&
                    (receiverType == "Arena" ||
                     receiverType == "Pool" ||
                     receiverType == "Anchor")) {
                    result.claim =
                        claimSummaryAtPath(receiver.claim, "[]");
                    return result;
                }
                if (method == "span" &&
                    (receiverType == "Vec" ||
                     receiverType == "Array" ||
                     receiverType == "Span")) {
                    result.claim = receiver.claim;
                    const std::string root =
                        placeRootName(member->object.get());
                    const auto found = env.find(root);
                    if (!root.empty() &&
                        found != env.end() &&
                        !found->second.paramIndex
                             .has_value() &&
                        !result.unknown) {
                        result.expr.localPaths[root].insert(
                            placePathOf(
                                member->object.get()));
                    }
                    return result;
                }
                if (method == "try_span" &&
                    (receiverType == "Vec" ||
                     receiverType == "Array" ||
                     receiverType == "Span")) {
                    result.claim = prefixedClaimSummary(
                        receiver.claim, "[]");
                    return result;
                }
                if (method == "pop" &&
                    (receiverType == "Vec" ||
                     receiverType == "Queue")) {
                    result.claim = receiver.claim;
                    return result;
                }
                if ((method == "get" || method == "get_mut" ||
                     method == "remove") &&
                    receiverType == "Map") {
                    result.claim = receiver.claim;
                    return result;
                }
                if ((method == "try_get" ||
                     method == "try_get_mut") &&
                    (receiverType == "Arena" ||
                     receiverType == "Pool")) {
                    result.claim = receiver.claim;
                    return result;
                }
                if (method == "clone") {
                    result.claim = receiver.claim;
                    return result;
                }
                if (method == "as_str" &&
                    (receiverType == "String" ||
                     receiverType == "Str")) {
                    result.claim = FnClaimSummary{};
                    return result;
                }
            }
            // Builtin view constructors on text borrow the
            // receiver only.
            if (objectIsValue &&
                ((member->member == "span" ||
                  member->member == "try_span" ||
                  member->member == "as_str") &&
                 (receiverType == "String" ||
                  receiverType == "Str"))) {
                Provenance result = receiver;
                result.claim = FnClaimSummary{};
                result.event = FnClaimSummary{};
                result.eventCounts.clear();
                result.eventKeys.clear();
                return result;
            }
            if (member->member == "clone" && objectIsValue) {
                Provenance result = receiver;
                result.event = FnClaimSummary{};
                result.eventCounts.clear();
                result.eventKeys.clear();
                return result;
            }
            // Builtin storing methods store their argument
            // into the receiver place; every other unknown
            // method may store into any `ref mut`
            // fn-container input, recorded conservatively.
            const bool builtinStoring =
                objectIsValue &&
                (receiverType == "Vec" || receiverType == "Set" ||
                 receiverType == "Map" || receiverType == "Queue" ||
                 receiverType == "Arena" || receiverType == "Pool") &&
                (member->member == "push" ||
                 member->member == "try_push" ||
                 member->member == "insert" ||
                 member->member == "replace" ||
                 member->member == "alloc" ||
                 member->member == "try_alloc");
            if (builtinStoring) {
                Provenance stored;
                if (member->member == "insert") {
                    for (const auto& arg : args) {
                        stored = joinProvenance(stored, arg);
                    }
                } else if (member->member == "replace") {
                    if (args.size() > 1) {
                        stored = args[1];
                    }
                } else if (!args.empty()) {
                    stored = args.front();
                }
                recordStorePlace(member->object.get(), stored,
                                 env, {"[]"});
                recordPairMutationPlace(member->object.get(), env);
            } else {
                recordUnknownCallStores(methodInputs, methodPlaces,
                                        methodPatterns, env);
                // A mutating builtin receiver changes its
                // owner place; a closure argument may be
                // called by it. Other unknown methods may
                // call/keep and change every input.
                static const std::unordered_set<std::string>
                    mutatingBuiltins = {
                        "push", "try_push", "pop", "insert",
                        "remove", "clear", "reset", "alloc",
                        "try_alloc", "replace", "sort",
                        "sort_by", "swap_remove", "truncate",
                        "extend"};
                const bool builtinReceiverType =
                    receiverType == "Vec" ||
                    receiverType == "Set" ||
                    receiverType == "Map" ||
                    receiverType == "Queue" ||
                    receiverType == "Arena" ||
                    receiverType == "Pool" ||
                    receiverType == "String" ||
                    receiverType == "Span" ||
                    receiverType == "Array";
                if (builtinReceiverType &&
                    mutatingBuiltins.contains(member->member)) {
                    recordPairMutationPlace(member->object.get(),
                                            env);
                    for (size_t i = 0; i < args.size(); ++i) {
                        recordPairUse(
                            args[i],
                            i < argPatterns.size()
                                ? argPatterns[i]
                                : std::nullopt);
                    }
                } else if (builtinReceiverType) {
                    for (size_t i = 0; i < args.size(); ++i) {
                        recordPairUse(
                            args[i],
                            i < argPatterns.size()
                                ? argPatterns[i]
                                : std::nullopt);
                    }
                } else {
                    recordPairUnknownCall(methodInputs,
                                          methodPlaces,
                                          methodPatterns, env);
                }
            }
            Provenance joined = receiver;
            bool mayClaim =
                summaryHasFnDeepClaim(receiver.claim) ||
                (receiver.claim.unknown &&
                 (!receiverPattern.has_value() ||
                  patternMayHoldFn(*receiverPattern)));
            for (size_t i = 0; i < args.size(); ++i) {
                joined = joinProvenance(joined, args[i]);
                mayClaim = mayClaim ||
                    summaryHasFnDeepClaim(args[i].claim) ||
                    (args[i].claim.unknown &&
                     (i >= argPatterns.size() ||
                      !argPatterns[i].has_value() ||
                      patternMayHoldFn(*argPatterns[i])));
            }
            const auto resultPattern =
                inferTypePattern(call, env, selfType);
            joined.claim = !resultPattern.has_value() ||
                    patternMayHoldFn(*resultPattern)
                ? unknownClaimSummary()
                : FnClaimSummary{};
            joined.event = mayClaim ? unknownClaimSummary()
                                    : FnClaimSummary{};
            joined.eventCounts.clear();
            joined.eventKeys.clear();
            return joined;
        }
        // Calling any other closure-valued expression.
        Provenance callee =
            classify(call->callee.get(), env, returns, selfType);
        {
            std::vector<Provenance> inputs = {callee};
            std::vector<const Expr*> places = {
                call->callee.get()};
            std::vector<std::optional<ResolvedType>> patterns = {
                inferTypePattern(call->callee.get(), env,
                                 selfType)};
            for (const auto& arg : call->args) {
                inputs.push_back(
                    classify(arg.get(), env, returns, selfType));
                places.push_back(arg.get());
                patterns.push_back(
                    inferTypePattern(arg.get(), env, selfType));
            }
            recordPairUnknownCall(inputs, places, patterns, env,
                                  1);
        }
        Provenance result = unknownProvenance();
        result.claim = shiftedDownClaimSummary(callee.claim);
        std::vector<FnClaimSummary> argClaims;
        for (const auto& arg : call->args) {
            argClaims.push_back(
                classify(arg.get(), env, returns, selfType)
                    .claim);
        }
        eventFromSummary(callee.claim, result, argClaims);
        return result;
    }

    // Processes one block, appending explicit returns, and
    // yields the tail expression's provenance (the implicit
    // return) computed before block-local bindings go out of
    // scope. Bindings made in this block are restored on exit
    // so a shadow cannot rewrite an outer variable's source;
    // assignments to outer variables persist.
    Provenance closureReturnValue(
        Provenance value, const Expr* expr, ProvenanceEnv& env,
        const std::string& selfType) {
        const auto pattern =
            expr ? inferTypePattern(expr, env, selfType)
                 : std::nullopt;
        FnClaimSummary claim;
        if (!pattern.has_value() || patternMayHoldFn(*pattern)) {
            unionClaimSummary(
                claim, shiftedUpClaimSummary(value.claim));
        }
        if (!pattern.has_value() ||
            patternCarriesBorrow(*pattern)) {
            unionClaimSummary(claim, value.event);
        }
        value.claim = claim;
        value.event = FnClaimSummary{};
        value.eventCounts.clear();
        value.eventKeys.clear();
        value.eventPairs.clear();
        return value;
    }

    std::optional<Provenance> processBlock(
        const BlockStmt* block, ProvenanceEnv& env,
        std::vector<Provenance>& returns,
        const std::string& selfType, bool closureBody = false) {
        if (!block) {
            return std::nullopt;
        }
        const ProvenanceEnv snapshot = env;
        std::unordered_set<std::string> boundHere;
        std::optional<Provenance> tail;
        for (size_t i = 0; i < block->statements.size(); ++i) {
            const Stmt* stmt = block->statements[i].get();
            const bool isLast = i + 1 == block->statements.size();
            const auto ordinalIt = stmtOrdinals.find(stmt);
            if (ordinalIt != stmtOrdinals.end()) {
                currentOrdinal = ordinalIt->second;
            }
            if (const auto* bind = dynamic_cast<const BindingStmt*>(stmt)) {
                boundHere.insert(bind->name);
                EnvValue value;
                if (bind->value && bind->tuplePattern) {
                    classify(bind->value.get(), env, returns,
                             selfType);
                    value.prov = unknownProvenance();
                } else {
                    value.prov = bind->value
                        ? classify(bind->value.get(), env, returns,
                                   selfType)
                        : unknownProvenance();
                }
                value.liveClaims = value.prov.eventCounts;
                value.liveClaimKeys = value.prov.eventKeys;
                std::optional<ResolvedType> pattern =
                    bind->type
                        ? patternOf(bind->type.get())
                        : (bind->value
                               ? inferTypePattern(bind->value.get(), env,
                                                  selfType)
                               : std::nullopt);
                // An owned local owner is not a static source:
                // forwarding it to a callee that may return a
                // borrow of it must poison the equation input,
                // exactly as semantic analysis records a local
                // variable's provenance unknown. The collapsed
                // set stays empty (it borrows no parameter);
                // only the equation input is unknown, so a
                // resolved non-source local stays legal.
                if (bind->value && pattern.has_value() &&
                    !patternCarriesBorrow(*pattern) &&
                    value.prov.sources.empty() &&
                    value.prov.staticClaims.empty() &&
                    !value.prov.unknown && value.prov.exprKnown) {
                    value.prov.expr = ViewSourceExpr{};
                    value.prov.expr.unknown = true;
                }
                setEnvPattern(value, pattern);
                env[bind->name] = value;
            } else if (const auto* tryStmt =
                           dynamic_cast<const TryStmt*>(stmt)) {
                boundHere.insert(tryStmt->name);
                EnvValue value;
                value.prov =
                    classify(tryStmt->expr.get(), env, returns, selfType);
                value.prov.claim =
                    claimSummaryAtPath(value.prov.claim, "[]");
                value.liveClaims = value.prov.eventCounts;
                value.liveClaimKeys = value.prov.eventKeys;
                std::optional<ResolvedType> pattern =
                    tryStmt->type
                        ? patternOf(tryStmt->type.get())
                        : std::nullopt;
                if (!pattern.has_value()) {
                    const auto exprPattern = inferTypePattern(
                        tryStmt->expr.get(), env, selfType);
                    if (exprPattern.has_value() &&
                        !exprPattern->params.empty()) {
                        pattern = exprPattern->params.front();
                    }
                }
                setEnvPattern(value, pattern);
                env[tryStmt->name] = value;
                if (tryStmt->failBlock) {
                    ProvenanceEnv failEnv = env;
                    processBlock(tryStmt->failBlock.get(), failEnv, returns,
                                 selfType);
                    mergeEnv(env, failEnv);
                }
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(stmt)) {
                const Provenance value =
                    classify(assign->value.get(), env, returns, selfType);
                recordPairMutationPlace(assign->target.get(), env);
                if (const auto* target =
                        dynamic_cast<const IdentExpr*>(assign->target.get())) {
                    const bool writeThrough =
                        env.contains(target->name) &&
                        env[target->name].typePattern.has_value() &&
                        env[target->name].typePattern->viewKind ==
                            "ref mut" &&
                        patternMayCarry(
                            *env[target->name].typePattern);
                    if (writeThrough && assign->op == "=") {
                        recordStorePlace(assign->target.get(), value,
                                         env);
                    }
                    const bool knownTarget = env.contains(target->name);
                    EnvValue& slot = env[target->name];
                    slot.prov = assign->op == "="
                        ? value
                        : knownTarget
                            ? joinProvenance(slot.prov, value)
                            : unknownProvenance();
                    if (assign->op == "=") {
                        slot.liveClaims = value.eventCounts;
                        slot.liveClaimKeys = value.eventKeys;
                    } else if (!knownTarget) {
                        slot.liveClaims.clear();
                        slot.liveClaimKeys.clear();
                    }
                    if (assign->op == "=") {
                        if (const auto pattern = inferTypePattern(
                                assign->value.get(), env, selfType)) {
                            setEnvPattern(slot, pattern);
                        }
                    }
                } else {
                    // Union (integration batch 32): a field/index
                    // write stores the value into the
                    // root place. The root binding joins
                    // the stored borrow provenance (a
                    // parameter root is a store effect,
                    // a local root carries it when
                    // returned) and the stored claim
                    // summary at the written place path,
                    // so a later `holder.f()` or a
                    // returned holder names the claim
                    // exactly where it sits. The claim
                    // event that obtained the value is
                    // held live by the root binding, and
                    // a parameter root escapes the frame.
                    const Expr* root = assign->target.get();
                    while (true) {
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
                    const auto* rootIdent =
                        dynamic_cast<const IdentExpr*>(root);
                    std::string path;
                    if (rootIdent && env.contains(rootIdent->name)) {
                        std::vector<std::string> parts;
                        const Expr* cursor =
                            assign->target.get();
                        while (cursor != root) {
                            if (const auto* member =
                                    dynamic_cast<
                                        const MemberExpr*>(
                                        cursor)) {
                                parts.push_back(
                                    "." + member->member);
                                cursor = member->object.get();
                            } else if (const auto* index =
                                           dynamic_cast<
                                               const IndexExpr*>(
                                               cursor)) {
                                parts.push_back("[]");
                                cursor = index->object.get();
                            } else if (const auto* borrow =
                                           dynamic_cast<
                                               const BorrowExpr*>(
                                               cursor)) {
                                cursor = borrow->target.get();
                            } else {
                                break;
                            }
                        }
                        for (auto it = parts.rbegin();
                             it != parts.rend(); ++it) {
                            path += *it;
                        }
                    }
                    Provenance stored = value;
                    stored.claim = prefixedClaimSummary(
                        value.claim, path);
                    stored.event = FnClaimSummary{};
                    stored.eventCounts.clear();
                    stored.eventKeys.clear();
                    recordStorePlace(assign->target.get(),
                                     stored, env);
                    if (rootIdent && env.contains(rootIdent->name)) {
                        EnvValue& slot = env[rootIdent->name];
                        for (const auto& [key, count] :
                             value.eventCounts) {
                            size_t& held = slot.liveClaims[key];
                            held = std::max(held, count);
                            const auto keyFound =
                                value.eventKeys.find(key);
                            if (keyFound !=
                                value.eventKeys.end()) {
                                slot.liveClaimKeys[key] =
                                    keyFound->second;
                            }
                        }
                        const Frame& frame = currentFrame();
                        if (std::find(
                                frame.paramNames.begin(),
                                frame.paramNames.end(),
                                rootIdent->name) !=
                            frame.paramNames.end()) {
                            noteEscapingClaim(value);
                        }
                    }
                }
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(stmt)) {
                Provenance value = ret->value
                    ? classify(ret->value.get(), env, returns,
                               selfType)
                    : Provenance{};
                if (ret->value && closureReturnDepth == 0) {
                    auto pattern = inferTypePattern(
                        ret->value.get(), env, selfType);
                    if (!pattern.has_value() &&
                        !frames.empty()) {
                        pattern = frames.back().returnPattern;
                    }
                    recordPairEscape(value, pattern);
                }
                if (closureReturnDepth > 0) {
                    value = closureReturnValue(
                        value, ret->value.get(), env, selfType);
                }
                if (ret->value && closureReturnDepth == 0) {
                    // Returning a local container whose
                    // stored closure borrows that same local
                    // is self-referential; borrowing any
                    // other local escapes (unproven here).
                    const std::string root =
                        placeRootName(ret->value.get());
                    const auto own =
                        value.expr.localPaths.find(root);
                    if (!root.empty() &&
                        own != value.expr.localPaths.end() &&
                        dynamic_cast<const IdentExpr*>(
                            ret->value.get())) {
                        value.expr.selfPaths.insert(
                            own->second.begin(),
                            own->second.end());
                        value.expr.localPaths.erase(own);
                    }
                    if (!value.expr.localPaths.empty()) {
                        value.unknown = true;
                        value.expr.unknown = true;
                    }
                }
                returns.push_back(value);
            } else if (const auto* ifStmt =
                           dynamic_cast<const IfStmt*>(stmt)) {
                classify(ifStmt->condition.get(), env, returns, selfType);
                const ProvenanceEnv base = env;
                ProvenanceEnv thenEnv = base;
                pairBranches.emplace_back(stmt, size_t{0},
                                          pairLoops);
                processBlock(ifStmt->thenBlock.get(), thenEnv, returns,
                             selfType);
                pairBranches.pop_back();
                mergeEnv(env, thenEnv);
                if (ifStmt->elseBlock) {
                    ProvenanceEnv elseEnv = base;
                    pairBranches.emplace_back(stmt, size_t{1},
                                              pairLoops);
                    processBlock(ifStmt->elseBlock.get(), elseEnv, returns,
                                 selfType);
                    pairBranches.pop_back();
                    mergeEnv(env, elseEnv);
                }
            } else if (const auto* loop =
                           dynamic_cast<const LoopStmt*>(stmt)) {
                if (loop->condition) {
                    classify(loop->condition.get(), env, returns, selfType);
                }
                // Two passes so a source assigned late in the
                // body is visible to a return early in the
                // next iteration. Claim effects record on
                // the first pass only; a claim still live
                // after the loop is live again when the
                // next iteration claims before rebinding.
                const size_t loopOrdinal = currentOrdinal;
                const ProvenanceEnv beforeLoop = env;
                for (int pass = 0; pass < 2; ++pass) {
                    ProvenanceEnv bodyEnv = env;
                    if (pass == 1) {
                        ++suppressEffects;
                    }
                    pairLoops.push_back(stmt);
                    processBlock(loop->body.get(), bodyEnv, returns,
                                 selfType);
                    pairLoops.pop_back();
                    if (pass == 1) {
                        --suppressEffects;
                    }
                    if (pass == 0) {
                        for (const auto& [name, held] : bodyEnv) {
                            if (held.liveClaims.empty()) {
                                continue;
                            }
                            const auto lastUse =
                                lastUseOrdinals.find(name);
                            if (lastUse == lastUseOrdinals.end() ||
                                lastUse->second <= loopOrdinal) {
                                continue;
                            }
                            Provenance again;
                            again.eventCounts = held.liveClaims;
                            again.eventKeys = held.liveClaimKeys;
                            recordClaimEvent(again, bodyEnv);
                        }
                    }
                    mergeEnv(env, bodyEnv);
                    // Second pass only when a pre-loop entry
                    // changed (provenanceBaselineChanged);
                    // otherwise nested loops multiply work
                    // exponentially for identical results.
                    if (!provenanceBaselineChanged(beforeLoop,
                                                   env)) {
                        break;
                    }
                }
            } else if (const auto* scan =
                           dynamic_cast<const ScanStmt*>(stmt)) {
                const Provenance item =
                    classify(scan->iterable.get(), env, returns, selfType);
                const auto iterablePattern =
                    inferTypePattern(scan->iterable.get(), env, selfType);
                const size_t scanOrdinal = currentOrdinal;
                const ProvenanceEnv beforeScan = env;
                for (int pass = 0; pass < 2; ++pass) {
                    ProvenanceEnv bodyEnv = env;
                    EnvValue itemValue;
                    itemValue.prov = item;
                    itemValue.prov.claim =
                        claimSummaryAtPath(item.claim, "[]");
                    if (iterablePattern.has_value() &&
                        iterablePattern->name == "Map") {
                        // Entry tuple: value claim at `.1`.
                        itemValue.prov.claim =
                            prefixedClaimSummary(
                                itemValue.prov.claim, ".1");
                    }
                    itemValue.liveClaims = item.eventCounts;
                    itemValue.liveClaimKeys = item.eventKeys;
                    std::optional<ResolvedType> elem;
                    if (iterablePattern.has_value() &&
                        !iterablePattern->params.empty()) {
                        elem = iterablePattern->params.front();
                    }
                    setEnvPattern(itemValue, elem);
                    bodyEnv[scan->itemName] = itemValue;
                    if (!scan->indexName.empty()) {
                        bodyEnv[scan->indexName] = EnvValue{};
                    }
                    if (pass == 1) {
                        ++suppressEffects;
                    }
                    pairLoops.push_back(stmt);
                    processBlock(scan->body.get(), bodyEnv, returns,
                                 selfType);
                    pairLoops.pop_back();
                    if (pass == 1) {
                        --suppressEffects;
                    }
                    bodyEnv.erase(scan->itemName);
                    bodyEnv.erase(scan->indexName);
                    if (pass == 0) {
                        for (const auto& [name, held] : bodyEnv) {
                            if (held.liveClaims.empty()) {
                                continue;
                            }
                            const auto lastUse =
                                lastUseOrdinals.find(name);
                            if (lastUse == lastUseOrdinals.end() ||
                                lastUse->second <= scanOrdinal) {
                                continue;
                            }
                            Provenance again;
                            again.eventCounts = held.liveClaims;
                            again.eventKeys = held.liveClaimKeys;
                            recordClaimEvent(again, bodyEnv);
                        }
                    }
                    mergeEnv(env, bodyEnv);
                    if (!provenanceBaselineChanged(beforeScan,
                                                   env)) {
                        break;
                    }
                }
            } else if (const auto* pick =
                           dynamic_cast<const PickStmt*>(stmt)) {
                const Provenance scrutinee =
                    classify(pick->value.get(), env, returns, selfType);
                const auto scrutineePattern =
                    inferTypePattern(pick->value.get(), env, selfType);
                const ProvenanceEnv base = env;
                size_t branchIndex = 0;
                for (const auto& branch : pick->branches) {
                    ProvenanceEnv branchEnv = base;
                    pairBranches.emplace_back(stmt, branchIndex++,
                                              pairLoops);
                    for (const auto& binding : branch.bindings) {
                        EnvValue bound;
                        bound.prov = scrutinee;
                        bound.prov.claim = claimSummaryAtPath(
                            scrutinee.claim, "[]");
                        bound.liveClaims = scrutinee.eventCounts;
                        bound.liveClaimKeys = scrutinee.eventKeys;
                        std::optional<ResolvedType> payload;
                        if (scrutineePattern.has_value() &&
                            !scrutineePattern->params.empty()) {
                            payload =
                                scrutineePattern->params.front();
                        }
                        setEnvPattern(bound, payload);
                        branchEnv[binding] = bound;
                    }
                    processBlock(branch.body.get(), branchEnv, returns,
                                 selfType);
                    pairBranches.pop_back();
                    for (const auto& binding : branch.bindings) {
                        branchEnv.erase(binding);
                    }
                    mergeEnv(env, branchEnv);
                }
            } else if (const auto* scope =
                           dynamic_cast<const ScopeStmt*>(stmt)) {
                processBlock(scope->body.get(), env, returns, selfType);
            } else if (dynamic_cast<const RawStmt*>(stmt)) {
                // Raw code may retarget any carrier it can name.
                for (auto& [name, value] : env) {
                    (void)name;
                    value.prov = unknownProvenance();
                }
                if (!effectStack.empty() && suppressEffects == 0) {
                    effectStack.back().effects.unknown = true;
                }
                if (pairActive()) {
                    pairStack.back().unknown = true;
                }
                returns.push_back(unknownProvenance());
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(stmt)) {
                Provenance value =
                    classify(exprStmt->expr.get(), env, returns, selfType);
                if (isLast) {
                    if (closureBody) {
                        value = closureReturnValue(
                            value, exprStmt->expr.get(), env,
                            selfType);
                    }
                    tail = value;
                }
            } else if (const auto* nested =
                           dynamic_cast<const BlockStmt*>(stmt)) {
                processBlock(nested, env, returns, selfType);
            }
        }
        for (auto it = env.begin(); it != env.end();) {
            if (!snapshot.contains(it->first) ||
                boundHere.contains(it->first)) {
                const auto saved = snapshot.find(it->first);
                if (saved == snapshot.end()) {
                    it = env.erase(it);
                    continue;
                }
                it->second = saved->second;
            }
            ++it;
        }
        return tail;
    }
};

} // namespace

// The export summary is built from the defining module's AST,
// before its bodies are analyzed, so it cannot copy the
// body-proven borrow source local semantic analysis derives.
// Leaving it unset made a borrowed result of a cross-module
// method ownerless at the call site: the caller could mutate
// or replace the receiver while the view was live
// (use-after-free, borrow re-audit 2026-12-24). Walk the body
// syntactically for the exact source first; only when that
// cannot prove one source fall back to the conservative
// signature derivation, which keeps every candidate owner
// borrowed at the call site. The symbolic equation rides
// along whenever recorded, with the sibling equations it
// references, so the importer narrows per instantiation
// even when the collapsed set stays conservative here (a
// generic forward through a bound dispatch).
// Exported provenance summaries proved syntactically from
// the defining body, so an imported maker/Span forwarder
// carries the same proof a local declaration's body gives
// the ownership checker: a tuple return whose closure
// elements are proven independent, and a plain-Span
// return proven writable (every return path derives it
// from a unique mutable source). Anything the walk
// cannot classify stays unproven; a plain contract
// dispatch and a foreign call never prove either
// summary (a dispatch spelled `-> ref mut Span[T]`
// proves the writable summary by its spelling).
struct ExportedSummaryWalk {
    const BorrowWalkContext& context;
    // Input patterns by parameter name (self first in
    // declaration order, patterns aligned by name).
    std::unordered_map<std::string, ResolvedType> inputs;
    ResolvedType returnPattern;
    std::set<std::string> visited;
    // Bounds of the body being walked, so a forwarding
    // generic dispatch resolves to the contract that
    // provided the method (the `ref mut Span[T]`
    // spelling proof below).
    std::vector<BoundInfo> bounds;

    static bool plainSpanLike(const ResolvedType& type) {
        if (type.name == "Span" && !type.isView()) {
            return true;
        }
        return (type.name == "Maybe" ||
                type.name == "Result") &&
            !type.params.empty() &&
            type.params.front().name == "Span" &&
            !type.params.front().isView();
    }
    static bool fnDeepPattern(const ResolvedType& type) {
        if (type.name == "Fn") {
            return true;
        }
        for (const ResolvedType& param : type.params) {
            if (fnDeepPattern(param)) {
                return true;
            }
        }
        return false;
    }
    static const IdentExpr* rootIdent(const Expr* node) {
        const Expr* root = node;
        while (root) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(root)) {
                root = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(
                               root)) {
                root = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(
                               root)) {
                root = borrow->target.get();
            } else {
                break;
            }
        }
        return dynamic_cast<const IdentExpr*>(root);
    }
    static const Expr* tailOf(const BlockStmt* block) {
        if (!block || block->statements.empty()) {
            return nullptr;
        }
        const Stmt* last =
            block->statements.back().get();
        if (const auto* tail =
                dynamic_cast<const ExprStmt*>(last)) {
            return tail->expr.get();
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(last)) {
            return ret->value.get();
        }
        return nullptr;
    }

    // Sibling/imported candidates for a forwarding call,
    // with the summary field that proves it. A plain
    // function name resolves to this module's siblings
    // or an imported signature; a method call resolves
    // only when the receiver root's pattern names a
    // concrete nominal type (a generic receiver is a
    // contract dispatch, handled by the spelling
    // proof in the writable classify, not here).
    struct Candidate {
        const FnDecl* fn = nullptr;
        std::optional<ResolvedType> receiverPattern;
        std::vector<ResolvedType> paramPatterns;
        ResolvedType returnPattern;
        std::string identity;
        std::vector<BoundInfo> bounds;
        bool importedWritable = false;
        bool importedIndependent = false;
        bool isImported = false;
    };
    std::vector<Candidate> candidatesOf(
        const CallExpr* call) const {
        std::vector<Candidate> out;
        if (const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get())) {
            const auto siblings =
                context.functions.find(calleeIdent->name);
            if (siblings != context.functions.end()) {
                for (const BorrowSibling& sibling :
                     siblings->second) {
                    Candidate candidate;
                    candidate.fn = sibling.fn;
                    candidate.receiverPattern =
                        sibling.receiverPattern;
                    candidate.paramPatterns =
                        sibling.paramPatterns;
                    candidate.returnPattern =
                        sibling.returnPattern;
                    candidate.identity = sibling.identity;
                    candidate.bounds = sibling.bounds;
                    out.push_back(std::move(candidate));
                }
                return out;
            }
            const auto imported =
                context.importedFunctions.find(
                    calleeIdent->name);
            if (imported !=
                context.importedFunctions.end()) {
                Candidate candidate;
                candidate.isImported = true;
                candidate.returnPattern =
                    imported->second.returnType;
                candidate.identity =
                    imported->second.identity;
                candidate.importedWritable =
                    imported->second
                        .viewReturnProvenWritableSpan;
                candidate.importedIndependent =
                    imported->second
                        .tupleReturnProvenIndependent;
                out.push_back(std::move(candidate));
            }
            return out;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get())) {
            const IdentExpr* root =
                rootIdent(member->object.get());
            if (!root) {
                return out;
            }
            const auto input = inputs.find(root->name);
            if (input == inputs.end() ||
                input->second.isGeneric) {
                return out;
            }
            const std::string key =
                input->second.name + "." + member->member;
            const auto siblings = context.methods.find(key);
            if (siblings != context.methods.end()) {
                for (const BorrowSibling& sibling :
                     siblings->second) {
                    Candidate candidate;
                    candidate.fn = sibling.fn;
                    candidate.receiverPattern =
                        sibling.receiverPattern;
                    candidate.paramPatterns =
                        sibling.paramPatterns;
                    candidate.returnPattern =
                        sibling.returnPattern;
                    candidate.identity = sibling.identity;
                    candidate.bounds = sibling.bounds;
                    out.push_back(std::move(candidate));
                }
                return out;
            }
            for (const FunctionSignature& imported :
                 context.importedMethods) {
                if (imported.receiverType.has_value() &&
                    imported.receiverType->name ==
                        input->second.name &&
                    imported.identity.size() >
                        member->member.size() &&
                    imported.identity.compare(
                        imported.identity.size() -
                            member->member.size(),
                        member->member.size(), member->member) ==
                        0) {
                    Candidate candidate;
                    candidate.isImported = true;
                    candidate.returnPattern =
                        imported.returnType;
                    candidate.identity = imported.identity;
                    candidate.importedWritable =
                        imported
                            .viewReturnProvenWritableSpan;
                    candidate.importedIndependent =
                        imported
                            .tupleReturnProvenIndependent;
                    out.push_back(std::move(candidate));
                }
            }
        }
        return out;
    }

    // Walk a body with caller-supplied environment
    // callbacks; returns true when a return was seen and
    // every return value satisfied `returnProven`.
    template <typename Env>
    bool walkBody(
        const FnDecl* fn, const Expr* bodyExpr,
        const BlockStmt* bodyBlock, Env& env,
        const std::function<void(Env&, const std::string&,
                                 const Expr*)>& recordBinding,
        const std::function<void(Env&, const std::string&)>&
            recordUnknown,
        const std::function<void(
            Env&, const std::vector<std::string>&,
            const Expr*)>& recordPickBindings,
        const std::function<void(Env&, const Env&)>& mergeInto,
        const std::function<bool(const Expr*)>&
            returnProven) const {
        bool sawReturn = false;
        bool allProven = true;
        const std::function<void(const BlockStmt*, bool)>
            walk = [&](const BlockStmt* block,
                       bool tailIsReturn) {
                if (!block) {
                    return;
                }
                for (size_t i = 0;
                     i < block->statements.size(); ++i) {
                    const Stmt* statement =
                        block->statements[i].get();
                    const bool last =
                        i + 1 == block->statements.size();
                    if (const auto* binding =
                            dynamic_cast<const BindingStmt*>(
                                statement)) {
                        if (binding->tuplePattern) {
                            const std::function<void(
                                const PickPattern*)>
                                markUnknown =
                                    [&](const PickPattern*
                                            pattern) {
                                        if (!pattern) {
                                            return;
                                        }
                                        if (pattern->kind ==
                                            PickPatternKind::
                                                Binding) {
                                            recordUnknown(
                                                env,
                                                pattern->name);
                                        }
                                        for (const auto& element :
                                             pattern
                                                 ->elements) {
                                            markUnknown(
                                                element.get());
                                        }
                                    };
                            markUnknown(
                                binding->tuplePattern.get());
                        } else {
                            recordBinding(
                                env, binding->name,
                                binding->value.get());
                        }
                    } else if (const auto* assign =
                                   dynamic_cast<
                                       const AssignStmt*>(
                                       statement)) {
                        if (const auto* target =
                                dynamic_cast<
                                    const IdentExpr*>(
                                    assign->target.get())) {
                            recordBinding(
                                env, target->name,
                                assign->value.get());
                        }
                    } else if (const auto* tryStmt =
                                   dynamic_cast<const TryStmt*>(
                                       statement)) {
                        recordBinding(env, tryStmt->name,
                                      tryStmt->expr.get());
                        const Env base = env;
                        walk(tryStmt->failBlock.get(),
                             false);
                        const Env branch = env;
                        env = base;
                        mergeInto(env, branch);
                    } else if (const auto* ret =
                                   dynamic_cast<
                                       const ReturnStmt*>(
                                       statement)) {
                        sawReturn = true;
                        allProven = allProven &&
                            returnProven(ret->value.get());
                    } else if (const auto* exprStmt =
                                   dynamic_cast<
                                       const ExprStmt*>(
                                       statement)) {
                        if (last && tailIsReturn) {
                            sawReturn = true;
                            allProven = allProven &&
                                returnProven(
                                    exprStmt->expr.get());
                        }
                    } else if (const auto* ifStmt =
                                   dynamic_cast<const IfStmt*>(
                                       statement)) {
                        const Env base = env;
                        walk(ifStmt->thenBlock.get(),
                             last && tailIsReturn);
                        const Env thenBranch = env;
                        env = base;
                        walk(ifStmt->elseBlock.get(),
                             last && tailIsReturn);
                        const Env elseBranch = env;
                        env = base;
                        mergeInto(env, thenBranch);
                        mergeInto(env, elseBranch);
                    } else if (const auto* pickStmt =
                                   dynamic_cast<
                                       const PickStmt*>(
                                       statement)) {
                        const Env base = env;
                        std::vector<Env> branches;
                        for (const PickBranch& branch :
                             pickStmt->branches) {
                            env = base;
                            recordPickBindings(
                                env, branch.bindings,
                                pickStmt->value.get());
                            walk(branch.body.get(),
                                 last && tailIsReturn);
                            branches.push_back(env);
                        }
                        env = base;
                        for (const Env& branch : branches) {
                            mergeInto(env, branch);
                        }
                    } else if (const auto* loop =
                                   dynamic_cast<
                                       const LoopStmt*>(
                                       statement)) {
                        const Env base = env;
                        walk(loop->body.get(), false);
                        const Env branch = env;
                        env = base;
                        mergeInto(env, branch);
                    } else if (const auto* scan =
                                   dynamic_cast<
                                       const ScanStmt*>(
                                       statement)) {
                        const Env base = env;
                        recordUnknown(env, scan->itemName);
                        walk(scan->body.get(), false);
                        const Env branch = env;
                        env = base;
                        mergeInto(env, branch);
                    } else if (const auto* scoped =
                                   dynamic_cast<
                                       const ScopeStmt*>(
                                       statement)) {
                        walk(scoped->body.get(),
                             last && tailIsReturn);
                    } else if (const auto* blockStmt =
                                   dynamic_cast<
                                       const BlockStmt*>(
                                       statement)) {
                        walk(blockStmt,
                             last && tailIsReturn);
                    } else if (const auto* raw =
                                   dynamic_cast<const RawStmt*>(
                                       statement)) {
                        walk(raw->body.get(), false);
                    }
                }
            };
        (void)fn;
        if (bodyExpr) {
            sawReturn = true;
            allProven = returnProven(bodyExpr);
        }
        walk(bodyBlock, true);
        return sawReturn && allProven;
    }

    ExportedSummaryWalk forCandidate(
        const Candidate& candidate) const {
        ExportedSummaryWalk next{context};
        next.returnPattern = candidate.returnPattern;
        next.visited = visited;
        next.bounds = candidate.bounds;
        if (candidate.fn) {
            size_t paramIndex = 0;
            for (const FnParam& param :
                 candidate.fn->params) {
                if (param.isSelf) {
                    if (candidate.receiverPattern
                            .has_value()) {
                        next.inputs[param.name] =
                            *candidate.receiverPattern;
                    }
                } else if (paramIndex <
                           candidate.paramPatterns.size()) {
                    next.inputs[param.name] =
                        candidate
                            .paramPatterns[paramIndex++];
                }
            }
        }
        return next;
    }

    bool provenWritableSpan(const FnDecl* fn) {
        if (!fn || !fn->body ||
            !plainSpanLike(returnPattern)) {
            return false;
        }
        using Env = std::unordered_map<std::string, bool>;
        Env env;
        for (const auto& [name, pattern] : inputs) {
            (void)pattern;
            env[name] = false;
        }
        const std::function<bool(const Expr*)> classify =
            [&](const Expr* node) -> bool {
            if (!node) {
                return false;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(node)) {
                const auto found = env.find(ident->name);
                if (found != env.end() && found->second) {
                    return true;
                }
                const auto input = inputs.find(ident->name);
                return input != inputs.end() &&
                    input->second.name == "Span" &&
                    input->second.viewKind == "ref mut";
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    if ((calleeIdent->name == "Some" ||
                         calleeIdent->name == "Ok") &&
                        call->args.size() == 1) {
                        return classify(
                            call->args[0].get());
                    }
                }
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get())) {
                    if (member->member == "span" ||
                        member->member == "try_span") {
                        const Expr* receiver =
                            member->object.get();
                        if (classify(receiver)) {
                            return true;
                        }
                        const IdentExpr* root =
                            rootIdent(receiver);
                        if (!root) {
                            return false;
                        }
                        const auto input =
                            inputs.find(root->name);
                        if (input != inputs.end() &&
                            input->second.viewKind ==
                                "ref mut") {
                            return true;
                        }
                        const auto found =
                            env.find(root->name);
                        return found != env.end() &&
                            found->second;
                    }
                }
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get())) {
                    // Generic dispatch to a contract
                    // method spelled `-> ref mut Span[T]`
                    // (2026-12-27, option A) is proven
                    // writable by the spelling; a plain
                    // contract dispatch proves nothing
                    // and falls through to the candidate
                    // walk, which finds no body.
                    const IdentExpr* root =
                        rootIdent(member->object.get());
                    const auto input = root
                        ? inputs.find(root->name)
                        : inputs.end();
                    if (input != inputs.end() &&
                        input->second.isGeneric) {
                        for (const BoundInfo& bound : bounds) {
                            if (bound.param !=
                                input->second.name) {
                                continue;
                            }
                            const auto contractIt =
                                context.contracts.find(
                                    bound.contract);
                            if (contractIt ==
                                context.contracts.end()) {
                                continue;
                            }
                            const auto methodIt =
                                contractIt->second.methods.find(
                                    member->member);
                            if (methodIt !=
                                    contractIt->second.methods
                                        .end() &&
                                methodIt->second
                                    .contractRefMutSpanReturn) {
                                return true;
                            }
                        }
                    }
                }
                const std::vector<Candidate> candidates =
                    candidatesOf(call);
                if (candidates.empty()) {
                    return false;
                }
                for (const Candidate& candidate :
                     candidates) {
                    if (candidate.isImported) {
                        if (!candidate.importedWritable) {
                            return false;
                        }
                        continue;
                    }
                    if (!candidate.fn ||
                        visited.count(candidate.identity)) {
                        return false;
                    }
                    ExportedSummaryWalk next =
                        forCandidate(candidate);
                    next.visited.insert(candidate.identity);
                    if (!next.provenWritableSpan(
                            candidate.fn)) {
                        return false;
                    }
                }
                return true;
            }
            if (const auto* ifExpr =
                    dynamic_cast<const IfExpr*>(node)) {
                return classify(
                           tailOf(ifExpr->thenBlock.get())) &&
                    classify(
                        tailOf(ifExpr->elseBlock.get()));
            }
            if (const auto* pick =
                    dynamic_cast<const PickExpr*>(node)) {
                if (pick->branches.empty()) {
                    return false;
                }
                const bool scrutineeWritable =
                    classify(pick->value.get());
                for (const PickBranch& branch :
                     pick->branches) {
                    Env saved = env;
                    for (const std::string& name :
                         branch.bindings) {
                        env[name] = scrutineeWritable;
                    }
                    const bool proven =
                        classify(tailOf(branch.body.get()));
                    env = saved;
                    if (!proven) {
                        return false;
                    }
                }
                return true;
            }
            return false;
        };
        return walkBody<Env>(
            fn, nullptr, fn->body.get(), env,
            [&](Env& state, const std::string& name,
                const Expr* value) {
                if (!name.empty() && name != "_") {
                    state[name] = value && classify(value);
                }
            },
            [](Env& state, const std::string& name) {
                state[name] = false;
            },
            [&](Env& state,
                const std::vector<std::string>& names,
                const Expr* scrutinee) {
                const bool writable =
                    scrutinee && classify(scrutinee);
                for (const std::string& name : names) {
                    state[name] = writable;
                }
            },
            [](Env& state, const Env& branch) {
                for (const auto& [name, value] : branch) {
                    const auto found = state.find(name);
                    state[name] =
                        found != state.end() &&
                        found->second && value;
                }
            },
            classify);
    }

    struct Relation {
        bool unknown = false;
        bool isParameter = false;
        std::set<std::string> depends;
        std::string extractionRoot;
    };
    struct TupleEnv {
        std::unordered_map<std::string, Relation> relations;
        std::unordered_set<std::string> provenTuples;
        std::unordered_map<std::string, bool> closurePairs;
    };

    bool provenIndependentTuple(const FnDecl* fn) {
        if (!fn || !fn->body ||
            returnPattern.name != "Tuple") {
            return false;
        }
        TupleEnv env;
        for (const auto& [name, pattern] : inputs) {
            (void)pattern;
            Relation relation;
            relation.isParameter = true;
            relation.depends.insert(name);
            env.relations[name] = relation;
        }
        const std::function<Relation(const Expr*)> classify =
            [&](const Expr* node) -> Relation {
            Relation relation;
            if (!node) {
                relation.unknown = true;
                return relation;
            }
            if (const auto* literal =
                    dynamic_cast<const ClosureExpr*>(node)) {
                for (const ClosureCapture& capture :
                     literal->captures) {
                    relation.depends.insert(capture.name);
                }
                return relation;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(node)) {
                const auto found =
                    env.relations.find(ident->name);
                if (found != env.relations.end()) {
                    return found->second;
                }
                if (context.functions.count(ident->name) ||
                    context.importedFunctions.count(
                        ident->name)) {
                    return relation;
                }
                relation.unknown = true;
                return relation;
            }
            if (dynamic_cast<const MemberExpr*>(node) ||
                dynamic_cast<const IndexExpr*>(node)) {
                const IdentExpr* root = rootIdent(node);
                if (!root) {
                    relation.unknown = true;
                    return relation;
                }
                relation.extractionRoot = root->name;
                relation.depends.insert(root->name);
                return relation;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    if ((calleeIdent->name == "Some" ||
                         calleeIdent->name == "Ok") &&
                        call->args.size() == 1) {
                        return classify(
                            call->args[0].get());
                    }
                    if (!context.functions.count(
                            calleeIdent->name) &&
                        !context.importedFunctions.count(
                            calleeIdent->name)) {
                        relation.depends.insert(
                            calleeIdent->name);
                        const auto found = env.relations.find(
                            calleeIdent->name);
                        if (found != env.relations.end()) {
                            relation.depends.insert(
                                found->second.depends
                                    .begin(),
                                found->second.depends.end());
                            relation.unknown =
                                found->second.unknown;
                        }
                    }
                } else if (const IdentExpr* root =
                               rootIdent(
                                   call->callee.get())) {
                    relation.depends.insert(root->name);
                }
                for (const auto& arg : call->args) {
                    if (const IdentExpr* root =
                            rootIdent(arg.get())) {
                        const auto found =
                            env.relations.find(root->name);
                        if (found != env.relations.end()) {
                            relation.depends.insert(
                                root->name);
                        }
                    } else if (dynamic_cast<const CallExpr*>(
                                   arg.get())) {
                        const Relation inner =
                            classify(arg.get());
                        relation.depends.insert(
                            inner.depends.begin(),
                            inner.depends.end());
                        relation.unknown =
                            relation.unknown ||
                            inner.unknown;
                    }
                }
                return relation;
            }
            std::vector<const Expr*> tails;
            if (const auto* ifExpr =
                    dynamic_cast<const IfExpr*>(node)) {
                tails.push_back(
                    tailOf(ifExpr->thenBlock.get()));
                tails.push_back(
                    tailOf(ifExpr->elseBlock.get()));
            } else if (const auto* pick =
                           dynamic_cast<const PickExpr*>(
                               node)) {
                for (const PickBranch& branch :
                     pick->branches) {
                    tails.push_back(
                        tailOf(branch.body.get()));
                }
            }
            if (!tails.empty()) {
                for (const Expr* tail : tails) {
                    const Relation branch = classify(tail);
                    relation.unknown =
                        relation.unknown || branch.unknown;
                    relation.isParameter =
                        relation.isParameter ||
                        branch.isParameter;
                    relation.depends.insert(
                        branch.depends.begin(),
                        branch.depends.end());
                    if (relation.extractionRoot.empty()) {
                        relation.extractionRoot =
                            branch.extractionRoot;
                    } else if (relation.extractionRoot !=
                               branch.extractionRoot) {
                        relation.depends.insert(
                            branch.extractionRoot);
                    }
                }
                return relation;
            }
            relation.unknown = true;
            return relation;
        };
        const std::function<bool(const Expr*)> valueProven =
            [&](const Expr* node) -> bool {
            if (!node) {
                return false;
            }
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(node)) {
                std::vector<Relation> relations;
                std::vector<std::string> names;
                size_t fnDeep = 0;
                for (size_t i = 0;
                     i < tuple->elements.size(); ++i) {
                    const bool elementFnDeep =
                        i < returnPattern.params.size() &&
                        fnDeepPattern(
                            returnPattern.params[i]);
                    if (!elementFnDeep) {
                        continue;
                    }
                    ++fnDeep;
                    if (returnPattern.params[i].name !=
                        "Fn") {
                        return false;
                    }
                    relations.push_back(classify(
                        tuple->elements[i].get()));
                    const auto* ident =
                        dynamic_cast<const IdentExpr*>(
                            tuple->elements[i].get());
                    names.push_back(
                        ident ? ident->name
                              : std::string{});
                }
                if (fnDeep < 2) {
                    return true;
                }
                for (size_t i = 0; i < relations.size();
                     ++i) {
                    for (size_t j = i + 1;
                         j < relations.size(); ++j) {
                        const Relation& left = relations[i];
                        const Relation& right =
                            relations[j];
                        if (left.unknown || right.unknown ||
                            (left.isParameter &&
                             right.isParameter) ||
                            (!names[i].empty() &&
                             names[i] == names[j]) ||
                            (!names[j].empty() &&
                             left.depends.count(names[j])) ||
                            (!names[i].empty() &&
                             right.depends.count(names[i])) ||
                            (!left.extractionRoot.empty() &&
                             left.extractionRoot ==
                                 right.extractionRoot)) {
                            return false;
                        }
                    }
                }
                return true;
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(node)) {
                return env.provenTuples.count(ident->name) !=
                    0;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    const auto found =
                        env.closurePairs.find(
                            calleeIdent->name);
                    if (found != env.closurePairs.end()) {
                        return found->second;
                    }
                }
                const std::vector<Candidate> candidates =
                    candidatesOf(call);
                if (candidates.empty()) {
                    return false;
                }
                for (const Candidate& candidate :
                     candidates) {
                    if (candidate.isImported) {
                        if (!candidate
                                 .importedIndependent) {
                            return false;
                        }
                        continue;
                    }
                    if (!candidate.fn ||
                        visited.count(candidate.identity)) {
                        return false;
                    }
                    ExportedSummaryWalk next =
                        forCandidate(candidate);
                    next.visited.insert(candidate.identity);
                    if (!next.provenIndependentTuple(
                            candidate.fn)) {
                        return false;
                    }
                }
                return true;
            }
            if (const auto* ifExpr =
                    dynamic_cast<const IfExpr*>(node)) {
                return valueProven(
                           tailOf(ifExpr->thenBlock.get())) &&
                    valueProven(
                        tailOf(ifExpr->elseBlock.get()));
            }
            if (const auto* pick =
                    dynamic_cast<const PickExpr*>(node)) {
                if (pick->branches.empty()) {
                    return false;
                }
                for (const PickBranch& branch :
                     pick->branches) {
                    if (!valueProven(
                            tailOf(branch.body.get()))) {
                        return false;
                    }
                }
                return true;
            }
            return false;
        };
        const auto recordBinding =
            [&](TupleEnv& state, const std::string& name,
                const Expr* value) {
                if (name.empty() || name == "_") {
                    return;
                }
                if (value &&
                    dynamic_cast<const TupleExpr*>(value)) {
                    if (valueProven(value)) {
                        state.provenTuples.insert(name);
                    } else {
                        state.provenTuples.erase(name);
                    }
                } else if (value &&
                           dynamic_cast<const CallExpr*>(
                               value)) {
                    // A forwarding call result bound first:
                    // proven exactly when the call is.
                    if (valueProven(value)) {
                        state.provenTuples.insert(name);
                    } else {
                        state.provenTuples.erase(name);
                    }
                }
                Relation relation = classify(value);
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(
                            value)) {
                    relation.depends.insert(ident->name);
                    if (state.provenTuples.count(
                            ident->name)) {
                        state.provenTuples.insert(name);
                    }
                }
                const auto existing =
                    state.relations.find(name);
                if (existing != state.relations.end() &&
                    existing->second.isParameter) {
                    relation.isParameter = true;
                }
                state.relations[name] = relation;
                bool pairProven = false;
                if (const auto* literal =
                        dynamic_cast<const ClosureExpr*>(
                            value)) {
                    ExportedSummaryWalk next = *this;
                    next.inputs.clear();
                    for (const ClosureParam& param :
                         literal->params) {
                        ResolvedType pattern;
                        pattern.name = "Unknown";
                        next.inputs[param.name] = pattern;
                    }
                    // The closure body's tuple return is
                    // judged against the same return
                    // pattern; its captures are relations
                    // of this body, recorded through the
                    // dependency names classify reads.
                    TupleEnv closureEnv;
                    for (const auto& [inputName, pattern] :
                         next.inputs) {
                        (void)pattern;
                        Relation paramRelation;
                        paramRelation.isParameter = true;
                        paramRelation.depends.insert(
                            inputName);
                        closureEnv.relations[inputName] =
                            paramRelation;
                    }
                    (void)closureEnv;
                    pairProven =
                        next.provenIndependentTupleBody(
                            literal->bodyExpr.get(),
                            literal->bodyBlock.get());
                } else if (const auto* ident =
                               dynamic_cast<
                                   const IdentExpr*>(value)) {
                    const auto found =
                        state.closurePairs.find(ident->name);
                    pairProven =
                        found != state.closurePairs.end() &&
                        found->second;
                }
                const auto pairIt =
                    state.closurePairs.find(name);
                state.closurePairs[name] =
                    pairIt == state.closurePairs.end()
                        ? pairProven
                        : (pairIt->second && pairProven);
            };
        return walkBody<TupleEnv>(
            fn, nullptr, fn->body.get(), env, recordBinding,
            [](TupleEnv& state, const std::string& name) {
                Relation relation;
                relation.unknown = true;
                state.relations[name] = relation;
                state.provenTuples.erase(name);
            },
            [](TupleEnv& state,
               const std::vector<std::string>& names,
               const Expr*) {
                for (const std::string& name : names) {
                    Relation relation;
                    relation.unknown = true;
                    state.relations[name] = relation;
                    state.provenTuples.erase(name);
                }
            },
            [](TupleEnv& state, const TupleEnv& branch) {
                for (const auto& [name, relation] :
                     branch.relations) {
                    Relation& slot = state.relations[name];
                    slot.unknown =
                        slot.unknown || relation.unknown;
                    slot.isParameter = slot.isParameter ||
                        relation.isParameter;
                    slot.depends.insert(
                        relation.depends.begin(),
                        relation.depends.end());
                    if (slot.extractionRoot.empty()) {
                        slot.extractionRoot =
                            relation.extractionRoot;
                    } else if (slot.extractionRoot !=
                               relation.extractionRoot) {
                        slot.depends.insert(
                            relation.extractionRoot);
                    }
                }
                std::unordered_set<std::string> kept;
                for (const std::string& name :
                     state.provenTuples) {
                    if (branch.provenTuples.count(name)) {
                        kept.insert(name);
                    }
                }
                state.provenTuples = std::move(kept);
                for (const auto& [name, proven] :
                     branch.closurePairs) {
                    const auto found =
                        state.closurePairs.find(name);
                    state.closurePairs[name] =
                        found == state.closurePairs.end()
                            ? proven
                            : (found->second && proven);
                }
            },
            valueProven);
    }

    // Closure-literal maker body: same proof with the
    // closure parameters as inputs. The return pattern
    // is the enclosing declaration's, which is the tuple
    // shape the maker must yield for the pair proof to
    // matter at the call.
    bool provenIndependentTupleBody(
        const Expr* bodyExpr, const BlockStmt* bodyBlock) {
        // Reuse the declaration proof by wrapping the
        // body in a synthetic walk: relations start from
        // the closure parameters in `inputs`.
        FnDecl synthetic;
        synthetic.body = nullptr;
        TupleEnv env;
        for (const auto& [name, pattern] : inputs) {
            (void)pattern;
            Relation relation;
            relation.isParameter = true;
            relation.depends.insert(name);
            env.relations[name] = relation;
        }
        // Only a direct tuple/if/pick tail is proven
        // here; statement bodies stay conservative in
        // the exported walk (the local checker proves
        // those from the body it owns).
        (void)env;
        (void)synthetic;
        if (bodyExpr) {
            // A tuple literal of closure literals whose
            // captures do not name each other: the
            // elements have no binding names, so only an
            // unknown element can break independence.
            if (const auto* tuple =
                    dynamic_cast<const TupleExpr*>(
                        bodyExpr)) {
                size_t fnDeep = 0;
                for (size_t i = 0;
                     i < tuple->elements.size(); ++i) {
                    if (i < returnPattern.params.size() &&
                        fnDeepPattern(
                            returnPattern.params[i])) {
                        ++fnDeep;
                        if (!dynamic_cast<
                                const ClosureExpr*>(
                                tuple->elements[i].get())) {
                            return false;
                        }
                    }
                }
                return fnDeep >= 2;
            }
        }
        (void)bodyBlock;
        return false;
    }
};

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
