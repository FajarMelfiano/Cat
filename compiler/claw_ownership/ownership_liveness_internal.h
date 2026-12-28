#pragma once

// Internal last-use walker state shared by the liveness
// modules (ownership_liveness.cpp,
// ownership_liveness_alias.cpp, ownership_liveness_walk.cpp,
// and ownership_liveness_release.cpp), split out of
// ownership_liveness.cpp in the i49 modular lane.
#include "claw_ownership/ownership_internal.h"
#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace claw::frontend {

namespace ownership_detail {

bool spanBefore(const SourceSpan& left, const SourceSpan& right);


struct LastUseWalker {
    std::unordered_map<std::string, SourceSpan>& lastUseByName;
    std::unordered_set<std::string>& closureMentionedNames;
    std::unordered_set<std::string>& escapingUseNames;
    std::unordered_set<std::string>& loopConditionUseNames;
    std::unordered_map<std::string, std::vector<CarrierLivenessEvent>>& eventsByName;
    std::vector<CarrierExitEvent>& exits;
    FlatMemoMap<const void*, CarrierContextInfo>& contexts;
    FlatMemoMap<const void*, CarrierAltGroup>& altGroups;
    FlatMemoMap<const Stmt*, size_t>& stmtSequence;
    FlatMemoMap<const Stmt*, CarrierContextChain>& stmtContext;
    const SemanticAnalyzer* semantic = nullptr;
    // Local declarations whose plain-Span return is
    // proven writable from their body (ownership
    // checker precompute), so a successor alias through
    // such a call tracks exactly as the checker tags it.
    const std::unordered_set<std::string>*
        writableSpanIdentities = nullptr;
    // Synthetic parameter binding keys by name (see
    // OwnershipChecker::paramBindingKeys): a parameter
    // ident carries no backendBindingKey, so its use/kill
    // events would name no binding and a guard adopted
    // on the parameter could neither release at a slot
    // kill nor be kept by a slot use.
    const std::unordered_map<std::string, std::string>*
        paramBindingKeys = nullptr;
    std::string eventKey(const std::string& name,
                         const std::string& key) const;
    bool inClosure = false;
    // Escape classification for closure carriers: an identifier
    // use is non-escaping only in the positions expr()/stmt()
    // explicitly allow (direct call callee, a call argument the
    // callee cannot keep, a copy/call-result binding or rebind
    // whose new binding adopts the capture tokens). Every other
    // use may store, return, or capture the closure, so its
    // capture borrow stays lexical.
    bool identUseAllowed = false;
    // Set while walking the receiver of a builtin
    // header read (`len`/`is_empty`/`capacity`).
    bool metadataUse = false;
    bool callArgUseAllowed = false;
    bool inLoopCondition = false;
    // Projection segments of the place currently being
    // descended (`h.fs[0]` pushes `[]` then `fs`), so a
    // use event records its path inside the root binding
    // for the self-guard release. Scoped to place
    // descent: cleared for index subexpressions, call
    // callees that are method names, and closure bodies.
    std::vector<std::string> projectionStack;
    template <typename Body>
    void withProjection(const std::string& segment,
                        Body&& body) {
        projectionStack.push_back(segment);
        body();
        projectionStack.pop_back();
    }
    template <typename Body>
    void withClearedProjection(Body&& body) {
        std::vector<std::string> saved;
        saved.swap(projectionStack);
        body();
        projectionStack.swap(saved);
    }
    // Walk a place object: only a place-shaped object
    // continues the projection; anything else (a call
    // temporary) is walked with a cleared stack so its
    // inner uses record their own paths.
    void exprPlaceObject(const Expr* node);
    // Captures of the closure bodies currently being walked,
    // innermost last: (name, isMove). Sema's capture list is
    // authoritative: an identifier inside a closure body that
    // is not a capture (a parameter shadowing an outer
    // carrier, a body local, a plain function name) is not a
    // use of the outer binding and records nothing. A borrow
    // capture clones the carrier's guard onto the ultimate
    // owner (ownership_expressions.cpp), so the carrier's
    // own token may release at its direct last use while
    // the clone guards the owner for the closure's life; a
    // move capture transfers the guard to its clone the
    // same way.
    std::vector<std::pair<std::string, bool>> closureCaptures;
    // Parameter names of the closure bodies being walked,
    // innermost last: a parameter shadows any outer capture
    // of the same name for the whole body.
    std::vector<std::string> closureShadowNames;
    // Successor alias targets by binding name: the tracked
    // local owned roots a `ref mut` alias may point at
    // (`val r = ref mut fs`, an alias of an alias, a branch
    // alias naming two containers), recorded in walk order
    // and unioned across rebinds/shadows so a name that may
    // point at a parameter or unknown place on any path is
    // `unknown` and its successor store stays escaping.
    // The checker tags the stored closure's guard on the
    // same ultimate roots (successorUltimateRoots), so the
    // source freezes exactly until the container's last
    // use, as with the direct successor place.
    struct AliasInfo {
        std::unordered_set<std::string> rootKeys;
        bool unknown = false;
    };
    std::unordered_map<std::string, AliasInfo> aliasByName;
    // Return-source parameter indices of closure literals
    // bound in this body (`val id = |x: ref mut Vec[fn]| x`):
    // a call through the binding aliases exactly the named
    // argument places, like a named function's proven
    // view-return may-set. Definitions union across
    // shadows/rebinds and any unproven definition poisons
    // the name, so a tracked successor always has a checker
    // clone on an ultimate root guarding it.
    struct ClosureReturnSources {
        std::unordered_set<size_t> sources;
        bool unknown = false;
        // Every recorded definition returns a plain Span
        // proven writable (derived from a unique mutable
        // source), so a store through the call result is
        // a tracked successor like a named declaration's.
        bool writableSpan = false;
        bool writableSpanKnown = false;
    };
    std::unordered_map<std::string, ClosureReturnSources>
        closureReturnSourcesByName;

    std::optional<bool> capturedHere(const std::string& name) const;
    bool shadowedHere(const std::string& name) const;
    bool moveCapturedHere(const std::string& name) const;
    size_t nextSequence = 0;
    // Enclosing conditional/repeating bodies, outermost
    // first, as a shared immutable chain (see
    // CarrierContextChain): entering a body builds the
    // extended chain once, and every record inside it
    // shares that chain by pointer.
    CarrierContextChain context =
        std::make_shared<const std::vector<const void*>>();

    template <typename Body>
    void inContext(const void* id, CarrierContextInfo info, Body&& body) {
        info.startSequence = nextSequence;
        const CarrierContextChain outer = context;
        auto extended =
            std::make_shared<std::vector<const void*>>(*outer);
        extended->push_back(id);
        context = extended;
        body();
        context = outer;
        info.endSequence = nextSequence;
        contexts[id] = info;
    }

    // One `if`/`pick` branch group: every branch is recorded,
    // including a missing `else` as a null branch that keeps
    // the borrow live, so the proof cannot mistake a
    // conditional rebind for one that happens on every path.
    template <typename Branches>
    void altGroup(const void* groupId, std::optional<bool> literal,
                  std::vector<const void*> branchIds, Branches&& branches) {
        CarrierAltGroup group;
        group.branches = std::move(branchIds);
        group.literal = literal;
        group.startSequence = nextSequence;
        altGroups[groupId] = group;
        branches();
        altGroups[groupId].endSequence = nextSequence;
    }

    void altBranch(const void* groupId, const BlockStmt* branch);

    void noteUse(const IdentExpr* ident);

    void noteKill(const std::string& name,
                  const std::string& bindingKey,
                  std::vector<std::string> path = {});

    void noteExit(CarrierExitKind kind);

    // Deep closure containment through shape fields and
    // choice payloads, mirroring
    // OwnershipChecker::typeContainsFnDeep: a container
    // binding (`Holder`, `Maybe[fn]`) is a carrier whose
    // rebind/define kills its previous capture guard.
    bool containsFnDeep(const ResolvedType& type) const;

    // A plain `=` rebind of a borrow carrier kills its previous
    // borrow. Compound assignment and writing through a
    // `ref mut` carrier read the carrier instead; both stay
    // uses, for a plain pointee (`cell = 5`) and for an owned
    // one alike (`cell = Some(...)` replaces the owner's slot
    // and drops the old payload there, so the carrier must
    // keep its owner borrowed until the write). This mirrors
    // the writeThroughCarrier predicate in
    // ownership_statements.cpp through the shared sema
    // predicate; classifying only the scalar form as a
    // write-through released the borrow before an intervening
    // `pool.reset()`, which dropped the payload the later
    // write then dropped again.
    bool isCarrierRebind(const AssignStmt* assign) const;

    // Defining a carrier binding kills that binding's previous
    // borrow instance: a loop-local carrier is reborn each
    // iteration, so the next iteration's reads belong to the
    // new borrow. The binding key keeps a shadowed define
    // from killing the outer carrier.
    void noteDefine(const std::string& name, const std::string& bindingKey,
                    const ResolvedType* type);

    // Walk a binding/rebind value: a plain copy or a call whose
    // result the new binding holds adopts the closure's capture
    // tokens there, so closure uses inside it do not escape.
    // An `if`/`pick` merge is the same transfer through its
    // branch tails: adoptClosureValue clones the capture
    // tokens of every closure binding a tail mentions onto
    // the new binding (duplicateClosureCaptureTokens walks
    // the tails), so a tail copy does not escape either; the
    // condition/scrutinee and non-tail branch statements are
    // ordinary uses, and the alt-group context is recorded
    // exactly as in expr() so the flow proof still sees
    // which branch each use/kill sits in. Any other shape (a
    // container, a choice payload, a field) may store the
    // closure where no binding adopts it.
    void adoptedBlock(const BlockStmt* branch);

    void altBranchAdopted(const void* groupId,
                          const BlockStmt* branch);

    // A place that directly holds a closure value:
    // `holder.f`, `pair.inner.f`, `fs[0]`. Calling it or
    // copying it into an adopting binding does not let the
    // container escape; a method call (`runner.apply(...)`)
    // is not such a place, so its receiver stays an
    // ordinary (escaping) use.
    bool isDirectClosurePlace(const Expr* node) const;

    // Walk a direct closure place with its root binding as
    // a non-escaping use; index expressions are ordinary
    // uses.
    void exprRootAllowed(const Expr* node);

    // The root binding of a place (`holder.fs`, `bags[0]`,
    // `ref mut box`), or nullptr when the place is rooted
    // at a call/temporary instead of a named binding.
    const IdentExpr* placeRootIdent(const Expr* node) const;

    // Walk a container place whose root is a local owned
    // binding as a non-escaping use. Storing a closure
    // into such a place (`fs.push(...)`, `holder.f =
    // ...`, a helper's store-effect target `ref mut box`)
    // tags the capture guard with the root binding's key
    // in ownership_calls.cpp / ownership_statements.cpp,
    // so the guard ends at the root's last use exactly
    // like a container literal binding's does; marking
    // the store itself escaping kept the source frozen
    // until the container dropped even after its last
    // call (integrasi33 residual). A parameter/static
    // root has no local binding key and adopts no such
    // guard. A view/carrier root or projection
    // (`view[0] = ...` over a writable `Span[fn]`) stores
    // through an alias into storage that may outlive the
    // alias -- a parameter container the caller calls
    // after the source changes -- so it stays an ordinary
    // escaping use, as does any place whose root type is
    // unknown. The one exception is a known `ref mut`
    // alias of a tracked owned place (`val r = ref mut
    // fs; r.push(f)` / `stash(f, r)`): isTrackedSuccessor-
    // Place admits it and the checker tags the ultimate
    // root, so the guard ends at the container's last
    // use exactly as the direct place does.
    bool isOwnedPlace(const Expr* node) const;

    // The alias targets a binding value may point at.
    // Known shapes: a borrow of a tracked owned place, a
    // copy or reborrow of a known alias, an `if`/`pick`
    // merge of those, a writable-Span derivation
    // (`r.span()`, `pool.get_mut(id).span()`) and the
    // other builtin place derivations (`get_mut` /
    // `try_get_mut` / `get` / `try_get`) over a known
    // receiver, a call whose proven view-return may-set
    // names exactly the argument places the result may
    // alias, and a call through a closure literal whose
    // return sources were recorded at its binding. A
    // parameter/static place, an unproven call, or any
    // other shape is unknown and stays escaping: the
    // checker tags the stored closure's guard on the
    // same ultimate roots (successorUltimateRoots), so
    // tracked here must imply a clone guard there.
    AliasInfo aliasInfoOfPlace(const Expr* node) const;

    AliasInfo aliasInfoOfValue(const Expr* node) const;

    // The parameter indices a closure literal's result may
    // alias, or unknown when any return path is unproven.
    ClosureReturnSources closureReturnSourcesOf(
        const ClosureExpr* closure) const;

    void recordClosureReturnSources(const std::string& name,
                                    const Expr* value);

    void recordAlias(const std::string& name,
                     const AliasInfo& info);

    void recordUnknownAlias(const std::string& name);

    // Run `body` with `names` shadowed by unknown aliases
    // (closure parameters, pick pattern bindings, scan
    // items), restoring the outer entries afterwards so a
    // shadow inside one body does not poison the outer
    // alias of the same name.
    template <typename Body>
    void withUnknownAliases(
        const std::vector<std::string>& names, Body&& body) {
        std::vector<std::pair<std::string,
                              std::optional<AliasInfo>>>
            saved;
        for (const std::string& name : names) {
            const auto found = aliasByName.find(name);
            saved.push_back(
                {name, found == aliasByName.end()
                           ? std::nullopt
                           : std::optional<AliasInfo>(
                                 found->second)});
            aliasByName[name] = AliasInfo{{}, true};
        }
        body();
        for (const auto& [name, previous] : saved) {
            if (previous.has_value()) {
                aliasByName[name] = *previous;
            } else {
                aliasByName.erase(name);
            }
        }
    }

    // A store successor place whose ultimate container is
    // tracked in this frame: an owned place, or a place
    // through a known `ref mut` alias of one.
    bool isTrackedSuccessorPlace(const Expr* node) const;

    void placeRootAllowed(const Expr* node);

    // A type that may hold a closure: fn-deep through
    // shapes/choices, or a generic/unknown type that may
    // instantiate as one.
    bool mayContainFnDeep(const ResolvedType& type) const;

    // Walk a pick/try scrutinee or scan iterable: the payload
    // or item binding adopts a clone of the container's
    // capture guard (pick/try payload adoption, scan item
    // adoption in ownership_statements.cpp), so reading the
    // container here does not let it escape -- exactly like
    // copying it into an adopting binding. Without this, a
    // `Maybe[fn]` scrutinee and a `Vec[fn]` iterable stayed
    // escaping uses and their guard never released after the
    // pick/scan, even though the payload/item clone guarded
    // every later call. A call scrutinee is ordinary: its
    // arguments may be stored by the callee.
    void scrutineeValue(const Expr* node);

    void adoptedValue(const Expr* node);

    void expr(const Expr* node);

    void block(const BlockStmt* node);

    void stmt(const Stmt* node);
};

} // namespace ownership_detail

} // namespace claw::frontend
