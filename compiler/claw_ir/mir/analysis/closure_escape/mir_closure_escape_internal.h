#pragma once

// Internal state and helpers for the closure-escape
// analysis, shared by mir_closure_escape.cpp (type-spelling
// helpers and the entry point),
// mir_closure_escape_instances.cpp (instantiation and
// callee resolution), and mir_closure_escape_derived.cpp
// (derived-value escape tracking), split out of
// mir_closure_escape.cpp in the i49 modular lane.
#include "claw_ir/mir/analysis/closure_escape/mir_closure_escape.h"
#include "claw_ir/mir/analysis/mir_cfg.h"

#include <deque>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace claw::frontend::mir_analysis {

namespace closure_escape_detail {


struct FunctionRef {
    const MirModule* module = nullptr;
    const MirFunction* function = nullptr;
};

// Binding identity, mirroring admission: the backend binding key
// when lowering stamped one, else the source/temp name (ordinary
// parameters and result temps are keyless and unique by name
// inside one function).
std::string identity(const std::string& bindingKey, const std::string& name);

std::string valueIdentity(const MirValue& value);

// Contract identity, mirroring sema's sameContract: the
// defining-module identity decides when both sides carry one,
// so an import alias (`Runner as Handler`) is the same contract
// at the bound and at the implementation, and a same-spelled
// contract from another module is a different one. The spelling
// is only the fallback for a side with no identity stamped.
bool sameContract(const std::string& leftName,
                  const std::string& leftIdentity,
                  const std::string& rightName,
                  const std::string& rightIdentity);

bool isOutlinedClosure(const MirFunction& function);

bool isIdentChar(char c);

// True when a type spelling mentions `name` as a whole,
// unqualified token (`ref mut T`, `Box[T]`; a module-qualified
// `src.lib::T` is a different type that shares the tail name).
bool mentionsToken(const std::string& type, const std::string& name);

using Substitution = std::map<std::string, std::string>;

// Replace whole type-parameter tokens in a type spelling, the
// same substitution monomorphization applies to an
// instantiation (`T`, `ref T`, `Vec[T]`, `fn(T) -> T`); a token
// qualified with `::` is a module type and is left alone.
std::string substituteType(
    const std::string& text, const Substitution& subst);

std::string trim(const std::string& text);

std::string stripRefPrefix(std::string type);

std::string tailSegment(const std::string& text);

std::string baseTail(const std::string& base);

// Split a type spelling into its head and bracket arguments:
// `src.lib::Pair[T, Int32]` -> (`src.lib::Pair`, [`T`, `Int32`]),
// `Int32` -> (`Int32`, []). Nullopt for a spelling that is not a
// plain head application (`fn(T) -> T`, a tuple spelling). This
// mirrors monomorphization's receiver resolution exactly, so the
// implementation this summary resolves for a bound dispatch is
// the one monomorphization would instantiate.
struct TypeHead {
    std::string base;
    std::vector<std::string> args;
};

std::optional<TypeHead> parseTypeHead(const std::string& type);

// Unify a generic-impl `self` type pattern (`ref Pair[T, Int32]`)
// with the concrete receiver type, binding each type parameter,
// exactly as monomorphization does. False when the receiver is
// not an instantiation of the pattern.
bool unifySelfPattern(
    const std::string& pattern, const std::string& concrete,
    const std::set<std::string>& params, Substitution& subst);

// One instantiation of a function: a concrete function (empty
// substitution), a generic template at the type arguments a
// reachable call site supplies, a generic-impl method at the
// substitution its receiver unifies, or an outlined closure body
// under its creator's substitution. The param-escape summary is
// per instance, because whether a bound-contract dispatch inside
// the body stores its argument depends on the concrete receiver
// type the instantiation supplies: `run_bound[Stash]` escapes
// where `run_bound[Caller]` only calls, in the same program.
//
// `abstractNames` are the type-parameter names in the
// substitution values that no concrete instantiation has bound
// yet. They only arise when lowering stamped no type arguments
// for a generic call (the identity-substitution fallback). A
// bound dispatch whose receiver still mentions one names no
// single implementation; the summary then judges forwarding
// against every implementation of the contract (see
// boundDispatchResolution), so the escape is still proven when
// all of them store, and stays optimistic when any one only
// calls.
//
// `creationReachable` marks instances monomorphization would
// actually instantiate: roots and callees of reachable calls.
// An instance added only as one of several possible bound
// implementations (ambiguous, abstract, or unresolved dispatch)
// is summary-only -- its parameter summary decides the AND over
// candidates, but a borrow creation inside it is not reported,
// because that implementation may not be the one selected. It
// upgrades if a reachable call later selects it for real.
struct Instance {
    size_t function = 0;
    Substitution subst;
    std::set<std::string> abstractNames;
    std::vector<char> paramEscapes;
    bool creationReachable = false;
};

// Monomorphization caps distinct instantiations at 128 and
// rejects beyond it by name at build. This summary must not
// launder a proven escape merely because a program names many
// instantiations before the dangerous one (probed: 300 storing
// bound implementations, the borrow literal forwarded to the
// 301st, escaped the old 256-instance cap and `check` passed),
// so the breadth cap sits far above any program the frontend
// can elaborate, and the parameter fixpoint below is a worklist
// so a long forwarding chain costs one re-evaluation per flip,
// not a rescan per hop. What stays bounded tightly is
// substitution *depth*: polymorphic recursion
// (`poly[T]` forwarding to `poly[Vec[T]]`) grows the type
// spelling every level and would expand without bound, so an
// instance whose substitution nests past the depth cap is not
// discovered and forwarding to it stays optimistic -- that
// program keeps monomorphization's named build rejection
// instead of a false CAT0202 or an unbounded expansion here.
constexpr size_t kMaxGenericInstances = 8192;
constexpr size_t kMaxSubstitutionDepth = 64;
constexpr size_t kMaxSubstitutionLength = 2048;

// A capture type spelling that views borrowed storage: the
// environment copies the view bits, not the owner, so the
// closure may only live where the owner provably outlives
// it -- exactly the borrow-capture rule, except that local
// storage (a container, field, or payload in this frame) is
// fine because the frontend guard ends at that carrier's
// last use. Only a frame escape (return, a store through a
// parameter, forwarding to a storing parameter) dangles.
bool typeSpellingCarriesBorrow(const std::string& type);

bool isLiteralBuiltinTag(const std::string& tag);

bool isStoringBuiltinTag(const std::string& tag);

bool isBorrowCreation(const MirInst& inst);

// A `move` creation whose environment copies a view of
// borrowed storage (`Span`, `Str`, `ref`, `Maybe[Str]`, a
// closure value that may itself view an owner). With the
// instance substitution applied, a generic capture `T`
// instantiated as `Span[Int32]` counts; the abstract
// template instance does not report.
bool isCarrierCreation(
    const MirInst& inst, const Substitution& subst);

// Identities whose value may borrow from a parameter of
// this function (implicit fn provenance, ratified design decision
// 2026-12-26): parameters seed the set, and every
// projection, payload, container store/extract, and
// provenance-stamped call result propagates it. A carrier
// capture in this set may cross the frame; the caller
// guards the source owner while the closure lives. A
// capture outside the set borrows a local owner (or is
// unproven) and keeps the frame-escape rejection.
std::unordered_set<std::string> paramDerivedIdentities(
    const MirFunction& function);

bool carrierCreationProvenanceIsParam(
    const MirFunction& function, const MirCallInst& call,
    const Substitution& subst);

// Trigger form: a generic capture may instantiate as a
// carrier, so the analysis must run to judge the concrete
// instance even when no spelling names a view yet.
bool mayBeCarrierCreation(
    const MirInst& inst,
    const std::vector<std::string>& typeParams);


struct EscapeAnalysis {
    std::vector<FunctionRef> functions;
    std::unordered_map<const MirFunction*, size_t> indexByFunction;
    const MirSignatures* signatures = nullptr;
    std::vector<Instance> instances;
    std::unordered_map<std::string, size_t> instanceByKey;
    size_t genericInstances = 0;
    std::vector<std::optional<MirCfg>> cfgByFunction;
    // Nominal type declarations by exact spelling and by tail
    // name, for deciding whether a place type can hold a
    // closure at all. A `ref mut Vec[Int32]` argument beside a
    // carrier closure cannot receive that closure, so marking
    // the place derived (and then judging a later scalar read
    // as an escape) was a false CAT0202; a `ref mut Bag` whose
    // field is `Vec[fn]` still can, so the check expands
    // shape fields and choice payloads instead of only looking
    // for `fn(` in the spelling. Unknown nominals and abstract
    // type parameters stay conservative (may contain).
    struct TypeDecl {
        std::vector<std::string> typeParams;
        std::vector<std::string> memberTypes;
    };
    std::unordered_map<std::string, std::vector<TypeDecl>>
        typeDeclsByName;
    std::unordered_map<std::string, std::vector<TypeDecl>>
        typeDeclsByTail;

    void addTypeDecl(const std::string& name, TypeDecl decl);

    bool typeMayContainFn(const std::string& rawType,
                          size_t instanceIndex) const;

    bool typeMayContainFn(const std::string& rawType,
                          size_t instanceIndex,
                          std::set<std::string>& visiting,
                          int depth) const;

    std::optional<size_t> resolve(const MirCallInst& call) const;

    std::optional<size_t> addInstance(
        size_t function, Substitution subst,
        std::set<std::string> abstractNames);

    // Type-parameter names still abstract in the caller's
    // context: names the caller's own substitution left unbound,
    // plus the ones its substitution values carry.
    std::set<std::string> callerAbstract(
        size_t function, const Substitution& subst,
        const std::set<std::string>& abstractNames) const;

    // The abstract names a callee substitution carries over from
    // the caller: substitution values mentioning a name that is
    // still abstract in the caller.
    static std::set<std::string> carriedAbstract(
        const Substitution& subst,
        const std::set<std::string>& callerAbstractNames);

    // Identity substitution for a generic callee whose call site
    // stamped no usable type arguments: the body is still
    // summarized (a direct store escapes), and a bound dispatch
    // inside resolves against every contract implementation.
    std::optional<size_t> identityInstance(size_t function);

    struct CalleeResolution {
        // The callee instance(s) a call may forward to: exactly
        // one for an ordinary resolved call, several for a bound
        // dispatch whose implementation this instantiation does
        // not name (ambiguous, abstract receiver, no candidate,
        // or a receiver that is not an instantiation of the
        // unique candidate's `self` pattern). Forwarding is a
        // proven escape only when EVERY listed instance escapes
        // the parameter: the selected implementation is one of
        // them, so one call-only candidate keeps the summary
        // optimistic. Empty with `optimistic` set means no
        // instance and no proof either (no receiver, no contract
        // to bound the implementation set, a builtin contract
        // whose implementations are not all functions here, no
        // implementation at all, or an instance past the
        // discovery cap): admission/monomorphization decides
        // those, by name, at build.
        std::vector<size_t> instances;
        bool optimistic = false;
        // The listed instances are possible implementations, not
        // selected ones: discovering them must not make their
        // own creations reachable (see Instance).
        bool summaryOnly = false;
    };

    static CalleeResolution singleInstance(
        std::optional<size_t> instance);

    static CalleeResolution optimisticResolution();

    // Every implementation of the dispatch's contract + member
    // + arity in the program. Coverage: a user contract's
    // implementations are all manual `implements` blocks (no
    // blanket impl, no contract default method, and builtin
    // contract names cannot be redeclared, so no derived or
    // builtin implementation hides outside this set), each
    // lowered to a function named `<type head>.<member>` with
    // the contract identity sema stamped. The one exception is
    // a builtin contract itself (`builtin::Show` and friends),
    // whose implementations are partly derived/builtin and not
    // all functions here; those stay optimistic.
    std::vector<size_t> contractImplementations(
        const MirCallInst& call, const std::string& member) const;

    // Multi-candidate resolution over `impls`: a concrete
    // implementation at its root instance, a generic one at the
    // substitution `unified` supplies for it or at its identity
    // instance when the receiver names none. Optimistic when
    // the set is empty (no implementation could store, so no
    // escape is proven; sema rejects the unsatisfied bound) or
    // a candidate instance is past the discovery cap (an AND
    // over a subset would be unsound).
    CalleeResolution candidateResolution(
        const std::vector<size_t>& impls,
        const std::map<size_t, Substitution>& unified,
        const std::set<std::string>& callerAbstractNames);

    // Resolve a bound-contract dispatch (`v.run(f)` inside a
    // generic template, an unresolved Generic.method) under
    // this instantiation, using monomorphization's own receiver
    // resolution first: candidate methods by receiver base tail
    // + member + contract identity (an import alias is the same
    // contract) + arity, exact module-qualified symbol first, a
    // unique candidate otherwise, generic-impl substitution
    // unified from the `self` pattern. When that names one
    // implementation, forwarding is judged against it alone.
    //
    // When it does not -- the receiver is still abstract, the
    // match is ambiguous across modules, no candidate resolves,
    // or the receiver is not an instantiation of the unique
    // candidate's `self` pattern -- forwarding is judged
    // against every implementation that could be selected:
    // the ambiguous tail candidates whose `self` pattern the
    // receiver does instantiate (plus any bare-type-parameter
    // pattern, which no source form produces today), or, for
    // the abstract/no-candidate/unify-fail shapes, every
    // implementation of the contract. The escape is proven
    // exactly when all of them store; one call-only
    // implementation keeps the summary optimistic, because the
    // instantiation may select that one (a nested template
    // instantiated at the call-only type, the left of two
    // same-tailed shapes). Source forms of the unresolved
    // shapes are mostly rejected by sema already (unsatisfied
    // bound, duplicate impl) or resolve by qualified receiver;
    // this is the MIR-level proof for the ones that reach here,
    // and it never rejects a dispatch some implementation
    // would only call through.
    CalleeResolution boundDispatchResolution(
        const MirCallInst& call, const Substitution& subst,
        const std::set<std::string>& callerAbstractNames);

    // Callee resolution is fixed per (instance, call): the
    // substitution never changes and instances are never
    // removed, so the fixpoint's repeated scans reuse it
    // instead of rebuilding instance keys and rescanning bound
    // candidates. Only the parameter summaries read live.
    std::map<std::pair<size_t, const MirCallInst*>, CalleeResolution>
        resolutionCache;

    CalleeResolution calleeResolution(
        size_t instanceIndex, const MirCallInst& call);

    // The callee instance a call forwards to, under the caller's
    // substitution. A generic free call instantiates its
    // template at the stamped type arguments (substituted by the
    // caller's own), a resolved generic method unifies its impl
    // substitution from the receiver, an unresolved generic
    // method is bound dispatch, and an outlined closure body
    // inherits its creator's substitution.
    CalleeResolution calleeInstance(
        const MirCallInst& call, size_t callerFunction,
        const Substitution& subst,
        const std::set<std::string>& abstractNames);

    // Reachable instances, mirroring monomorphization:
    // ordinary functions are roots whether or not they are
    // called (admission validates every admitted function); a
    // generic template, generic-impl method, bound-contract
    // implementation, or outlined closure body is reachable
    // only through a reachable call that instantiates it, so an
    // uninstantiated template's creations are not reported and
    // a storing implementation no instantiation selects does
    // not poison a call-only instantiation.
    void discoverInstances();

    // True when handing a derived value to parameter `param` of
    // the resolved callee is not proven escaping: an optimistic
    // resolution, or at least one possible implementation whose
    // parameter does not (yet) escape. The fixpoint only marks
    // escapes, so a multi-candidate forwarding flips to proven
    // exactly when the last candidate is marked storing, and a
    // recursive forwarding cycle with no storing base never
    // flips.
    bool forwardsSafely(
        const CalleeResolution& callee, size_t param) const;

    // Tracks identities derived from `seed` inside one instance
    // of a function; true when a derived value escapes. The use
    // classification mirrors admission's derived_value_escapes
    // over LIR, with MIR binding initialization as the
    // local-slot store. Only the call classification is
    // instantiation-sensitive: forwarding is judged against the
    // callee instance this substitution selects.
    //
    // The tracking is flow-sensitive per literal: the derived
    // identities are a may-set over the CFG, generated at the
    // creation instruction (or at entry for a parameter seed),
    // propagated through binding initializers and local-slot
    // stores, and killed when the slot is rebound to a value
    // that is not derived. Two closure literals sharing one
    // slot in sequence therefore keep separate fates -- the
    // borrow literal that is only called does not poison the
    // `move` literal stored after the rebind, and the `move`
    // literal stored first does not launder the borrow literal
    // stored after it. Branch merges union the may-set (one
    // branch keeping the borrow literal is enough to prove the
    // escape at a store after the merge; both branches
    // rebinding to `move` leaves the slot clean), loop back
    // edges carry the set around (a store that receives the
    // `move` literal on the first iteration and the borrow
    // literal, rebound at the loop tail, on the second is
    // proven), and an alias taken before the rebind keeps its
    // own derived identity. Blocks no CFG path reaches are not
    // judged: a creation there never executes. A literal
    // branch condition takes only one CFG edge (mir_cfg.cpp),
    // so a store in a constant-dead branch is not judged
    // here; admission prunes the same edge, so `check` and
    // `build` agree on the dead store.
    //
    // `forwardingQueries`, when given, collects every
    // (callee instance, parameter) pair a derived value was
    // forwarded to on a non-escaping evaluation, so the
    // parameter fixpoint can re-evaluate only dependents of a
    // parameter that flips to escaping.
    bool derivedValueEscapes(
        size_t instanceIndex, const std::string& seed,
        std::optional<std::pair<size_t, size_t>> creation =
            std::nullopt,
        std::vector<std::pair<size_t, size_t>>* forwardingQueries =
            nullptr,
        bool carrierMode = false);

    // Fixpoint over instances: a parameter of an instance
    // escapes when the value derived from it escapes inside
    // that instance. Starting from non-escaping and only
    // marking escapes keeps forwarding and (mutual) recursion
    // admitted while a storing/returning callee instance
    // poisons every parameter that forwards to it -- and only
    // those: the same template at a call-only instantiation
    // stays clean. Every parameter is summarized: a generic
    // type parameter can be instantiated with a closure type,
    // and the summary is only consulted for a borrow-closure
    // argument, which type checking only admits where a closure
    // value fits.
    //
    // Worklist form: each non-escaping evaluation records the
    // (callee instance, parameter) pairs it forwarded a derived
    // value to, and a parameter flipping to escaping
    // re-evaluates only its recorded dependents. A forwarding
    // chain of any length therefore costs one evaluation per
    // hop per flip instead of a full rescan per hop, which is
    // what lets the instance breadth cap sit far above the old
    // 256 without a quadratic check on chain-shaped programs.
    void computeParamEscapes();
};

} // namespace closure_escape_detail

} // namespace claw::frontend::mir_analysis
