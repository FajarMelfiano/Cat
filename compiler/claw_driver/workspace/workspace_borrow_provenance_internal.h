#pragma once

// Interface internal walk provenans pinjaman ekspor,
// dipakai bersama file workspace_provenance_*.cpp dan
// workspace_exported_*.cpp (pecahan
// workspace_borrow_provenance.cpp).
#include "claw_driver/workspace/workspace_internal.h"

#include "claw_frontend/ast/ast.h"

#include <cstddef>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace claw::workspace {

using namespace claw::frontend;

namespace workspace_detail {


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

// Provenance algebra helpers (workspace_borrow_provenance.cpp).
std::string summaryEncode(const FnClaimSummary& summary, int depth);
bool operator<(const EffectKey& left, const EffectKey& right);
ClaimEffectSummary::Key effectKeyToSummaryKey(const EffectKey& key);
EffectKey summaryKeyToEffectKey(
    const ClaimEffectSummary::Key& key);
void addLivePair(
    std::set<std::pair<ClaimEffectSummary::Key,
                       ClaimEffectSummary::Key>>& pairs,
    const EffectKey& left, const EffectKey& right);
void addEventCount(Provenance& prov, const EffectKey& key,
                   size_t count);
Provenance joinProvenance(Provenance left,
                          const Provenance& right,
                          bool sumEventCounts = false);
Provenance unknownProvenance();
bool viewSourceExprEqual(const ViewSourceExpr& left,
                         const ViewSourceExpr& right);
bool effectKeyEqual(const EffectKey& left, const EffectKey& right);
bool provenanceEqual(const Provenance& left,
                     const Provenance& right);
bool envValueEqual(const EnvValue& left, const EnvValue& right);
bool provenanceBaselineChanged(const ProvenanceEnv& before,
                               const ProvenanceEnv& after);
void setEnvPattern(EnvValue& value,
                   std::optional<ResolvedType> pattern);
std::string canonicalHead(std::string name);
ResolvedType stripPatternView(ResolvedType pattern);
bool patternCarriesBorrow(const ResolvedType& pattern);
bool summaryHasFnDeepClaim(const FnClaimSummary& summary);
bool patternMayHoldFnIn(const ResolvedType& pattern,
                        const BorrowWalkContext& context,
                        int depth);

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
    void ensureClaimSummaries();

    static void mergeClaimEffects(ClaimEffectSummary& into,
                                  const ClaimEffectSummary& from);

    ProveResult proveExported(const FnDecl& fn,
                              const std::string& selfType,
                              const FunctionSignature& signature);

    ProveResult proveSibling(const BorrowSibling& sibling);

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
            argPatterns);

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

    bool pairActive() const;
    void recordPairEvent(PairEvent event);
    bool pairValueMayHoldFn(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern) const;
    void recordPairUse(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern);
    void recordPairEscape(
        const Provenance& prov,
        const std::optional<ResolvedType>& pattern);
    static std::vector<std::string> placePathOf(
        const Expr* expr);
    void recordPairMutationPlace(
        const Expr* place, ProvenanceEnv& env,
        const std::vector<std::string>& extraPath = {});
    void recordPairDirect(
        const Provenance& sourceProv,
        const std::optional<ResolvedType>& sourcePattern,
        const Expr* mutatedPlace, ProvenanceEnv& env,
        const std::vector<std::string>& extraPath = {});
    static bool pairPatternChangeable(
        const std::optional<ResolvedType>& pattern);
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
        ProvenanceEnv& env);
    // A callee with no proven summary (contract dispatch,
    // closure value, foreign, unproven import): it may
    // call or keep every closure input and change every
    // changeable input.
    void recordPairUnknownCall(
        const std::vector<Provenance>& inputs,
        const std::vector<const Expr*>& places,
        const std::vector<std::optional<ResolvedType>>& patterns,
        ProvenanceEnv& env, size_t escapeFrom = 0);
    void finalizePairTracker(ProveResult& result);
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

    const Frame& currentFrame() const;

    bool patternMayHoldFn(const ResolvedType& pattern) const;

    FnClaimSummary siblingClaimSummary(
        const BorrowSibling& sibling) const;

    ClaimEffectSummary siblingClaimEffects(
        const BorrowSibling& sibling) const;

    // The claim obtaining a value with this summary
    // makes when called once, as event counts: concrete
    // roots, symbolic input claims, dispatch terms.
    static void eventFromSummary(
        const FnClaimSummary& summary, Provenance& prov,
        const std::vector<FnClaimSummary>& inputs = {});

    // The claim a call with these effects makes, applied
    // to the actual input summaries: concrete roots,
    // input claims resolved to roots or symbolic deps,
    // and dispatch effects, each with its live maximum.
    void eventFromEffects(const ClaimEffectSummary& effects,
                          const std::vector<Provenance>& inputs,
                          const std::unordered_map<
                              std::string, ResolvedType>& bindings,
                          Provenance& prov) const;

    // Record one claim event in the current body: the
    // candidate live maximum is what the environment
    // already holds live plus this event's multiplicity.
    void recordClaimEvent(const Provenance& prov,
                          const ProvenanceEnv& env);

    void noteEscapingClaim(const Provenance& prov);

    // Textual statement ordinals and the last use of
    // each name, for claim-effect liveness. Name-based
    // on purpose: a shadowed same-name use only keeps a
    // claim alive longer, never releases it early.
    void scanLastUses(const BlockStmt* block);

    // The proven return may-set plus its equation. A
    // recursive sibling contributes the previous
    // iteration's collapsed set (least fixpoint from
    // empty), so a parameter no base return can reach
    // stays out; the set is claimed only once an iteration
    // reproduces it. The equation needs no fixpoint: a
    // recursive term names the sibling by identity and the
    // importer's evaluator iterates it.
    ProveResult prove(const FnDecl& fn, const Frame& frame,
                      const std::vector<ResolvedType>& paramPatterns);

    ProveResult compute(
        const FnDecl& fn, const Frame& frame,
        const std::vector<ResolvedType>& paramPatterns);

    // Syntactic type pattern of a written type, in the
    // current frame: generic parameters stay generic, a
    // nominal name carries its identity, `Self` is the
    // receiver pattern.
    std::optional<ResolvedType> patternOf(const TypeNode* node) const;

    static bool matchPattern(
        const ResolvedType& pattern, const ResolvedType& actual,
        std::unordered_map<std::string, ResolvedType>& bound);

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
        const;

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
        const std::vector<std::unique_ptr<TypeNode>>* explicitArgs);

    Provenance importedTerm(
        const FunctionSignature& signature, bool isMethod,
        const Provenance& receiver,
        const std::vector<Provenance>& args,
        const std::optional<ResolvedType>& actualReceiver,
        const std::vector<std::optional<ResolvedType>>& argPatterns,
        const std::vector<std::unique_ptr<TypeNode>>* explicitArgs);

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
        const std::vector<Provenance>& args);

    // The bound providing `methodName` on generic receiver
    // `param`, first match in declaration order, mirroring
    // semantic analysis so the term names the same contract
    // instantiation the body was checked against.
    const BoundInfo* boundProviding(const std::string& param,
                                    const std::string& methodName,
                                    const BorrowContract*& contract)
        const;

    static bool siblingHasSelf(const BorrowSibling& sibling);

    // Maps a sibling callable's proven collapsed may-set
    // back into this body's provenance (the multi-sibling
    // fallback, where no single identity can be named).
    Provenance mapSiblingSource(
        const BorrowSibling& sibling, bool isMethod,
        const Provenance& receiver,
        const std::vector<Provenance>& args);

    // Type pattern of an expression, when syntax alone
    // proves it. Nullopt means unknown: the caller must
    // stay conservative.
    std::optional<ResolvedType> inferTypePattern(
        const Expr* expr, const ProvenanceEnv& env,
        const std::string& selfType);

    std::optional<ResolvedType> dispatchReturnPattern(
        const BoundInfo& bound, const BorrowContract& contract,
        const std::string& methodName,
        const ResolvedType& receiverPattern) const;

    static void mergeEnv(ProvenanceEnv& base,
                         const ProvenanceEnv& branch);


    // True when a value of this pattern may carry implicit
    // provenance, expanding nominal shape fields through
    // the walk registry (a `Holder` whose field is `fn`
    // carries its closure's capture sources).
    bool patternMayCarry(const ResolvedType& pattern) const;

    bool patternMayCarryInner(
        const ResolvedType& pattern,
        std::unordered_set<std::string>& active) const;

    // Root binding name of a place expression, stripping
    // member/index/borrow projections. Empty when the
    // place is not rooted at a name.
    static std::string placeRootName(const Expr* expr);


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
        const std::vector<std::string>& slotSuffix = {});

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
        ProvenanceEnv& env);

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
            storeClaims = std::nullopt);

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
                         ClosureFreeVars& out) const;

    void collectFreeBlock(const BlockStmt* block,
                          std::set<std::string> bound,
                          ClosureFreeVars& out) const;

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
                               const std::string& selfType);

    Provenance classify(const Expr* expr, ProvenanceEnv& env,
                        std::vector<Provenance>& returns,
                        const std::string& selfType);

    Provenance classifyBinary(const BinaryExpr* binary,
                              ProvenanceEnv& env,
                              std::vector<Provenance>& returns,
                              const std::string& selfType);

    // The one imported method matching this receiver
    // pattern and name, by nominal identity when both sides
    // carry one. Nullptr when none or several distinct
    // declarations match: the walk then joins candidates.
    const FunctionSignature* importedMethod(
        const ResolvedType& receiverPattern,
        const std::string& methodName) const;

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
        const std::vector<std::optional<ResolvedType>>& patterns);

    Provenance classifyCall(const CallExpr* call, ProvenanceEnv& env,
                            std::vector<Provenance>& returns,
                            const std::string& selfType);

    // Processes one block, appending explicit returns, and
    // yields the tail expression's provenance (the implicit
    // return) computed before block-local bindings go out of
    // scope. Bindings made in this block are restored on exit
    // so a shadow cannot rewrite an outer variable's source;
    // assignments to outer variables persist.
    Provenance closureReturnValue(
        Provenance value, const Expr* expr, ProvenanceEnv& env,
        const std::string& selfType);

    std::optional<Provenance> processBlock(
        const BlockStmt* block, ProvenanceEnv& env,
        std::vector<Provenance>& returns,
        const std::string& selfType, bool closureBody = false);
};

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

    static bool plainSpanLike(const ResolvedType& type);
    static bool fnDeepPattern(const ResolvedType& type);
    static const IdentExpr* rootIdent(const Expr* node);
    static const Expr* tailOf(const BlockStmt* block);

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
        const CallExpr* call) const;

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
        const Candidate& candidate) const;

    bool provenWritableSpan(const FnDecl* fn);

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

    bool provenIndependentTuple(const FnDecl* fn);

    // Closure-literal maker body: same proof with the
    // closure parameters as inputs. The return pattern
    // is the enclosing declaration's, which is the tuple
    // shape the maker must yield for the pair proof to
    // matter at the call.
    bool provenIndependentTupleBody(
        const Expr* bodyExpr, const BlockStmt* bodyBlock);
};

} // namespace workspace_detail

} // namespace claw::workspace
