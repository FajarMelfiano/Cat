#include "claw_ownership/ownership_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <functional>
#include <limits>
#include <string_view>

// Last-use borrow release: the borrow specification is dataflow
// (PRD section 22 point 5, Span; the same rule for every borrow
// carrier), so a borrow ends at the carrier binding's last use,
// not at the end of its lexical scope. The MIR borrow gate
// already proves the liveness-level property over the CFG; this
// pass stops the AST checker from rejecting the programs that
// property accepts (owner mutated after the view's last use,
// `data.push(...)` after a Span's last read, a view used only in
// one branch while the owner changes in the other).
//
// A plain rebind of the carrier (`view = data.span()`) kills the
// previous borrow: uses after the rebind read the new view, so
// they must not keep the old borrow alive across an owner
// mutation that happens before the rebind
// (`println(view[0]); data.push(4); view = data.span();
// println(view[3])`). The walker therefore records, per name,
// the sequence of uses and carrier-rebind kills, every
// return/stop/skip exit, and the structured context each event
// sits in (branch of an `if`/`pick` in statement or expression
// form, loop/scan body, `try` fail block, short-circuit right
// operand, closure body; plain blocks and `scope` are
// transparent because they always execute in sequence).
//
// Release before a statement is then a structured may-live
// proof over that event stream: starting with the old borrow
// live at the statement, is there any path that reads the
// carrier again without passing a kill of the exact same
// binding first? Branch groups evaluate every branch (a
// literal `if` condition evaluates only the branch that can
// run, the same boundary definite assignment trusts; `pick`
// is exhaustive, so exactly one branch runs and a branch
// with no rebind keeps the borrow live at the join). A
// loop/scan body evaluates once with the borrow live, which
// covers every later iteration because the may-live state is
// a single bit and a later iteration can only re-enter with
// that same bit; a conditional loop or a scan that may be
// empty also keeps the borrow live past it, an unconditional
// loop leaves only through `stop`/`return`, `loop false`
// never enters, and a scan over an Array or a provably
// non-empty range literal always enters. A
// `try` fail block may run and then diverges (the terminal
// fail block sema enforces), while the success path skips
// it. A short-circuit right operand may be skipped unless a
// literal left operand forces it. Return/stop/skip exits are
// tracked until they cross the repeat they target, so a
// branch that returns or stops without rebinding does not
// keep the borrow live at the join, while a stop path that
// still holds the old view does keep it live after the loop.
// A use in a rebind's own right-hand side is recorded before
// the kill, so `view = view` after a push still conflicts,
// and writing through a `ref mut` carrier (`cell = 5`,
// `cell = Some(...)`)
// is a use, never a kill, exactly as in
// ownership_statements.cpp. That use is recorded after the
// right-hand side, because the store through the carrier
// happens only once the value exists: recording it first
// made the borrow dead inside every branch of the value
// (`cell = if flag { pool.reset(); None } else { ... }`
// released the carrier in the branch, reset dropped the
// payload, and the store then dropped it again). Defining
// a carrier binding is a
// kill of that binding, so a loop-local carrier reborn each
// iteration does not keep the previous iteration's borrow
// alive; a shadowed same-name define or rebind has a
// different binding key and never kills the outer carrier.
//
// The analysis stays conservative, statement-granular, and
// name-based for uses:
//   - a carrier borrow-captured inside a closure body
//     releases at its direct last use only when every one
//     of its tokens has a capture-clone guard still active
//     on the ultimate owner (or that clone has provably
//     ended at a transient call / carrier rebind); without
//     such a clone the carrier's own token is the only
//     guard and stays lexical. A move capture transfers
//     the guard to a clone token tagged with the adopting
//     closure binding the same way;
//   - a carrier defined outside the current loop/scan body
//     releases inside it only through the flow proof, which
//     evaluates the body again for the next iteration, and
//     never when its name appears in a loop condition (the
//     condition use sits before the body, where a proof
//     starting inside the body cannot see it); the textual
//     last-use shortcut stays off inside a repeating body,
//     because a use textually before the statement runs again
//     on the next iteration;
//   - a token shared with another live binding (pick/try
//     carrier inheritance) never releases early;
//   - shadowing a name only extends the recorded uses, so a
//     shadowed use after the statement blocks the release;
//   - release only removes tokens the checker still holds
//     on the current path, found by the carrier binding key
//     stamped on each token at acquisition, so a token a
//     branch/loop join carried past its carrier's lexical
//     token still releases through that carrier alone.
// Those stay lexical rejects, never unsound.

namespace claw::frontend {

namespace {

bool spanBefore(const SourceSpan& left, const SourceSpan& right) {
    if (left.line != right.line) {
        return left.line < right.line;
    }
    return left.column < right.column;
}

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
                         const std::string& key) const {
        if (!key.empty() || !paramBindingKeys) {
            return key;
        }
        const auto it = paramBindingKeys->find(name);
        return it == paramBindingKeys->end()
                   ? key
                   : it->second;
    }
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
    void exprPlaceObject(const Expr* node) {
        if (dynamic_cast<const IdentExpr*>(node) ||
            dynamic_cast<const MemberExpr*>(node) ||
            dynamic_cast<const IndexExpr*>(node) ||
            dynamic_cast<const BorrowExpr*>(node)) {
            expr(node);
        } else {
            withClearedProjection([&] { expr(node); });
        }
    }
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

    std::optional<bool> capturedHere(const std::string& name) const {
        for (auto it = closureCaptures.rbegin();
             it != closureCaptures.rend(); ++it) {
            if (it->first == name) {
                return it->second;
            }
        }
        return std::nullopt;
    }
    bool shadowedHere(const std::string& name) const {
        return std::find(closureShadowNames.begin(),
                         closureShadowNames.end(), name) !=
               closureShadowNames.end();
    }
    bool moveCapturedHere(const std::string& name) const {
        const auto captured = capturedHere(name);
        return captured.has_value() && *captured;
    }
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

    void altBranch(const void* groupId, const BlockStmt* branch) {
        if (!branch) {
            return;
        }
        CarrierContextInfo info;
        info.kind = CarrierContextKind::AltBranch;
        info.group = groupId;
        inContext(branch, info, [&] { block(branch); });
    }

    void noteUse(const IdentExpr* ident) {
        if (inClosure &&
            (shadowedHere(ident->name) ||
             !capturedHere(ident->name).has_value())) {
            // Not a use of an outer binding: a shadowing
            // parameter/local or a plain name. Recording it
            // would pin the same-named outer carrier for the
            // whole scope (the shadow false-reject).
            return;
        }
        const bool moveCapture = inClosure && moveCapturedHere(ident->name);
        if (inClosure && !moveCapture) {
            closureMentionedNames.insert(ident->name);
        }
        if (!identUseAllowed && !moveCapture) {
            escapingUseNames.insert(ident->name);
        }
        if (inLoopCondition) {
            loopConditionUseNames.insert(ident->name);
        }
        const auto existing = lastUseByName.find(ident->name);
        if (existing == lastUseByName.end() ||
            spanBefore(existing->second, ident->span)) {
            lastUseByName[ident->name] = ident->span;
        }
        CarrierLivenessEvent event;
        event.sequence = nextSequence++;
        event.kind = CarrierEventKind::Use;
        event.bindingKey =
            eventKey(ident->name, ident->backendBindingKey);
        event.context = context;
        event.usePath.assign(projectionStack.rbegin(),
                             projectionStack.rend());
        event.metadataOnly = metadataUse;
        eventsByName[ident->name].push_back(
            std::move(event));
    }

    void noteKill(const std::string& name,
                  const std::string& bindingKey,
                  std::vector<std::string> path = {}) {
        if (inClosure && !shadowedHere(name)) {
            const auto captured = capturedHere(name);
            if (captured.has_value() && !*captured) {
                // A closure that rebinds the carrier captures
                // it; it may run after any later statement.
                closureMentionedNames.insert(name);
            }
        }
        CarrierLivenessEvent event;
        event.sequence = nextSequence++;
        event.kind = CarrierEventKind::Kill;
        event.bindingKey = eventKey(name, bindingKey);
        event.context = context;
        event.usePath = std::move(path);
        eventsByName[name].push_back(std::move(event));
    }

    void noteExit(CarrierExitKind kind) {
        if (inClosure) {
            // A closure's return is not the function's exit,
            // and the closure guard already blocks release
            // for every name it mentions.
            return;
        }
        exits.push_back(CarrierExitEvent{nextSequence++, kind, context});
    }

    // Deep closure containment through shape fields and
    // choice payloads, mirroring
    // OwnershipChecker::typeContainsFnDeep: a container
    // binding (`Holder`, `Maybe[fn]`) is a carrier whose
    // rebind/define kills its previous capture guard.
    bool containsFnDeep(const ResolvedType& type) const {
        // Shallowest explored depth per distinct type, checked
        // before the parameter walk (mirrors
        // OwnershipChecker::typeContainsFnDeep): the same
        // subterm arrives through both the type argument and
        // the substituted field of a nested generic, and
        // checking after the parameters cost 2^depth.
        std::unordered_map<std::string, int> visiting;
        const std::function<bool(const ResolvedType&, int)> contains =
            [&](const ResolvedType& candidate, int depth) -> bool {
            if (candidate.name == "Fn") {
                return true;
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
            if (depth >= 128 || !semantic) {
                return false;
            }
            ResolvedType base = candidate;
            base.viewKind.clear();
            base.viewScope.clear();
            if (const ShapeInfo* shape =
                    semantic->lookupShapeForType(base)) {
                const auto bindings =
                    buildTypeBindings(shape->typeParams, base.params);
                for (const auto& [fieldName, fieldType] : shape->fields) {
                    (void)fieldName;
                    if (contains(substituteType(fieldType, bindings),
                                 depth + 1)) {
                        return true;
                    }
                }
            }
            if (const ChoiceInfo* choice =
                    semantic->lookupChoiceForType(base)) {
                const auto bindings =
                    buildTypeBindings(choice->typeParams, base.params);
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
    bool isCarrierRebind(const AssignStmt* assign) const {
        if (assign->op != "=" || !semantic) {
            return false;
        }
        const auto* ident = dynamic_cast<const IdentExpr*>(assign->target.get());
        if (!ident || ident->backendBindingKey.empty()) {
            return false;
        }
        const ResolvedType* targetType = semantic->lookupExprType(assign->target.get());
        if (!targetType ||
            (!ownership_detail::isBorrowCarrierType(*targetType) &&
             !containsFnDeep(*targetType))) {
            return false;
        }
        const ResolvedType* valueType =
            assign->value ? semantic->lookupExprType(assign->value.get()) : nullptr;
        const auto* rhsBorrow =
            assign->value
                ? dynamic_cast<const BorrowExpr*>(assign->value.get())
                : nullptr;
        const bool writeThroughRefMut =
            valueType &&
            semantic->isRefMutWriteThrough(
                *targetType, *valueType,
                rhsBorrow && rhsBorrow->isMutable);
        return !writeThroughRefMut;
    }

    // Defining a carrier binding kills that binding's previous
    // borrow instance: a loop-local carrier is reborn each
    // iteration, so the next iteration's reads belong to the
    // new borrow. The binding key keeps a shadowed define
    // from killing the outer carrier.
    void noteDefine(const std::string& name, const std::string& bindingKey,
                    const ResolvedType* type) {
        if (bindingKey.empty() || !type ||
            (!ownership_detail::isBorrowCarrierType(*type) &&
             !containsFnDeep(*type))) {
            return;
        }
        noteKill(name, bindingKey);
    }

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
    void adoptedBlock(const BlockStmt* branch) {
        if (!branch) {
            return;
        }
        for (size_t i = 0; i < branch->statements.size(); ++i) {
            const Stmt* statement = branch->statements[i].get();
            const auto* tail =
                dynamic_cast<const ExprStmt*>(statement);
            if (i + 1 == branch->statements.size() && tail &&
                tail->expr) {
                stmtSequence[statement] = nextSequence++;
                stmtContext[statement] = context;
                adoptedValue(tail->expr.get());
            } else {
                stmt(statement);
            }
        }
    }

    void altBranchAdopted(const void* groupId,
                          const BlockStmt* branch) {
        if (!branch) {
            return;
        }
        CarrierContextInfo info;
        info.kind = CarrierContextKind::AltBranch;
        info.group = groupId;
        inContext(branch, info, [&] { adoptedBlock(branch); });
    }

    // A place that directly holds a closure value:
    // `holder.f`, `pair.inner.f`, `fs[0]`. Calling it or
    // copying it into an adopting binding does not let the
    // container escape; a method call (`runner.apply(...)`)
    // is not such a place, so its receiver stays an
    // ordinary (escaping) use.
    bool isDirectClosurePlace(const Expr* node) const {
        if (!semantic || !node) {
            return false;
        }
        const ResolvedType* type = semantic->lookupExprType(node);
        if (!type || type->name != "Fn") {
            return false;
        }
        if (dynamic_cast<const IndexExpr*>(node)) {
            return true;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(node)) {
            const ResolvedType* objectType =
                semantic->lookupExprType(member->object.get());
            if (!objectType) {
                return false;
            }
            ResolvedType base = *objectType;
            base.viewKind.clear();
            base.viewScope.clear();
            // A tuple projection (`pair.0`, `arr[0].0`,
            // `pair.inner.0`) holds the closure exactly as
            // a shape field does: calling it or copying it
            // into an adopting binding cannot keep the
            // tuple, so the tuple carrier's capture guard
            // ends at its last such use instead of staying
            // lexical (integrasi40 false-reject).
            if (base.name == "Tuple") {
                return true;
            }
            const ShapeInfo* shape =
                semantic->lookupShapeForType(base);
            return shape != nullptr &&
                   shape->fields.count(member->member) != 0;
        }
        return false;
    }

    // Walk a direct closure place with its root binding as
    // a non-escaping use; index expressions are ordinary
    // uses.
    void exprRootAllowed(const Expr* node) {
        if (dynamic_cast<const IdentExpr*>(node)) {
            const bool saved = identUseAllowed;
            identUseAllowed = true;
            expr(node);
            identUseAllowed = saved;
        } else if (const auto* member =
                       dynamic_cast<const MemberExpr*>(node)) {
            withProjection(member->member, [&] {
                exprRootAllowed(member->object.get());
            });
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(node)) {
            withProjection("[]", [&] {
                exprRootAllowed(index->object.get());
            });
            withClearedProjection(
                [&] { expr(index->index.get()); });
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(node)) {
            exprRootAllowed(borrow->target.get());
        } else {
            withClearedProjection([&] { expr(node); });
        }
    }

    // The root binding of a place (`holder.fs`, `bags[0]`,
    // `ref mut box`), or nullptr when the place is rooted
    // at a call/temporary instead of a named binding.
    const IdentExpr* placeRootIdent(const Expr* node) const {
        const Expr* current = node;
        while (current) {
            if (const auto* member =
                    dynamic_cast<const MemberExpr*>(current)) {
                current = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(current)) {
                current = index->object.get();
            } else if (const auto* borrow =
                           dynamic_cast<const BorrowExpr*>(current)) {
                current = borrow->target.get();
            } else {
                break;
            }
        }
        return dynamic_cast<const IdentExpr*>(current);
    }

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
    bool isOwnedPlace(const Expr* node) const {
        const IdentExpr* root = placeRootIdent(node);
        bool ownedPlace = root && !root->backendBindingKey.empty() &&
                          semantic != nullptr;
        const Expr* current = node;
        bool outermost = true;
        while (ownedPlace && current) {
            const ResolvedType* type =
                semantic->lookupExprType(current);
            if (!type || type->isUnknown()) {
                ownedPlace = false;
                break;
            }
            if (const auto* borrow =
                    dynamic_cast<const BorrowExpr*>(current)) {
                // The handed place itself (`ref mut box`):
                // the borrow is the argument, the owned
                // root under it is what adopts the guard.
                if (!outermost) {
                    ownedPlace = false;
                    break;
                }
                current = borrow->target.get();
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(current)) {
                current = member->object.get();
            } else if (const auto* index =
                           dynamic_cast<const IndexExpr*>(current)) {
                current = index->object.get();
            } else if (dynamic_cast<const IdentExpr*>(current)) {
                if (type->isView() ||
                    ownership_detail::isBorrowCarrierType(*type)) {
                    ownedPlace = false;
                }
                break;
            } else {
                ownedPlace = false;
                break;
            }
            outermost = false;
            // Every projection step must stay in owned
            // storage: crossing a view/carrier projection
            // (`holder.view[0] = ...`) stores into the
            // aliased storage, not the root's.
            if (current &&
                !dynamic_cast<const IdentExpr*>(current)) {
                const ResolvedType* stepType =
                    semantic->lookupExprType(current);
                if (!stepType || stepType->isView() ||
                    ownership_detail::isBorrowCarrierType(
                        *stepType)) {
                    ownedPlace = false;
                }
            }
        }
        return ownedPlace;
    }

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
    AliasInfo aliasInfoOfPlace(const Expr* node) const {
        AliasInfo info;
        if (!node) {
            info.unknown = true;
            return info;
        }
        if (isOwnedPlace(node)) {
            const IdentExpr* root = placeRootIdent(node);
            info.rootKeys.insert(root->backendBindingKey);
            return info;
        }
        if (const IdentExpr* root = placeRootIdent(node)) {
            const auto found = aliasByName.find(root->name);
            if (found != aliasByName.end()) {
                return found->second;
            }
            info.unknown = true;
            return info;
        }
        // A place rooted at a call (`pool.get_mut(id).fs`):
        // the call result's own alias targets.
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(node)) {
            return aliasInfoOfValue(member->object.get());
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(node)) {
            return aliasInfoOfValue(index->object.get());
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(node)) {
            return aliasInfoOfValue(borrow->target.get());
        }
        return aliasInfoOfValue(node);
    }

    AliasInfo aliasInfoOfValue(const Expr* node) const {
        AliasInfo info;
        if (!node) {
            info.unknown = true;
            return info;
        }
        if (dynamic_cast<const BorrowExpr*>(node) ||
            dynamic_cast<const MemberExpr*>(node) ||
            dynamic_cast<const IndexExpr*>(node)) {
            return aliasInfoOfPlace(node);
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            const ResolvedType* type =
                semantic ? semantic->lookupExprType(node)
                         : nullptr;
            if (type && (type->isView() ||
                         ownership_detail::
                             isBorrowCarrierType(*type))) {
                const auto found = aliasByName.find(ident->name);
                if (found != aliasByName.end()) {
                    return found->second;
                }
                info.unknown = true;
                return info;
            }
            if (!ident->backendBindingKey.empty()) {
                info.rootKeys.insert(ident->backendBindingKey);
                return info;
            }
            info.unknown = true;
            return info;
        }
        const auto tailOf = [](const BlockStmt* block)
            -> const Expr* {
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
        };
        const auto merge = [&](const Expr* tail) {
            const AliasInfo branch = aliasInfoOfValue(tail);
            info.rootKeys.insert(branch.rootKeys.begin(),
                                 branch.rootKeys.end());
            info.unknown = info.unknown || branch.unknown;
        };
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            merge(tailOf(ifExpr->thenBlock.get()));
            merge(tailOf(ifExpr->elseBlock.get()));
            return info;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(node)) {
            if (pick->branches.empty()) {
                info.unknown = true;
                return info;
            }
            for (const PickBranch& branch : pick->branches) {
                merge(tailOf(branch.body.get()));
            }
            return info;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            if (!semantic) {
                info.unknown = true;
                return info;
            }
            const auto methodSignature =
                semantic->lookupMethodSignature(
                    call->callee.get());
            const FunctionSignature* signature = nullptr;
            std::vector<const Expr*> inputs;
            if (methodSignature.has_value()) {
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                if (!member) {
                    info.unknown = true;
                    return info;
                }
                if (methodSignature->isBuiltin &&
                    (methodSignature->name == "span" ||
                     methodSignature->name == "try_span" ||
                     methodSignature->name == "get_mut" ||
                     methodSignature->name ==
                         "try_get_mut")) {
                    // The derived view aliases the
                    // receiver place itself. A Span
                    // derivation is a tracked successor
                    // only from a proven `ref mut`
                    // receiver: a shared Span's store is
                    // rejected by the mutable-proof check,
                    // and handing it to a `ref mut Span`
                    // helper must stay escaping because
                    // the checker tags no ultimate-root
                    // clone for a shared token.
                    if (methodSignature->name == "span" ||
                        methodSignature->name ==
                            "try_span") {
                        const ResolvedType* receiverType =
                            semantic->lookupExprType(
                                member->object.get());
                        if (!receiverType ||
                            receiverType->viewKind !=
                                "ref mut") {
                            info.unknown = true;
                            return info;
                        }
                    }
                    return aliasInfoOfPlace(
                        member->object.get());
                }
                signature = &methodSignature->function;
                inputs.push_back(member->object.get());
            } else {
                signature = semantic->lookupCallableSignature(
                    call->callee.get());
            }
            for (const auto& arg : call->args) {
                inputs.push_back(arg.get());
            }
            // A plain `Span` (or `Maybe[Span]`) returned
            // from a call is a tracked successor only
            // with a body proof that every return path
            // derives it from a unique mutable source
            // (the exported signature flag, the local
            // declaration precompute, or a recorded
            // closure literal); without that proof it may
            // be a shared view and stays escaping, exactly
            // as a plain Span parameter does. A shared
            // `ref` result likewise cannot be a store
            // successor. `ref mut` / `Maybe[ref mut]` /
            // `Result[ref mut, _]` results alias a
            // successor place the checker can tag.
            const ResolvedType* resultType =
                semantic->lookupExprType(node);
            const bool plainSpanResult =
                resultType &&
                ((resultType->name == "Span" &&
                  !resultType->isView()) ||
                 ((resultType->name == "Maybe" ||
                   resultType->name == "Result") &&
                  !resultType->params.empty() &&
                  resultType->params.front().name ==
                      "Span" &&
                  !resultType->params.front().isView()));
            bool provenWritableSpan = false;
            if (plainSpanResult && signature &&
                (signature->viewReturnProvenWritableSpan ||
                 (writableSpanIdentities &&
                  writableSpanIdentities->count(
                      signature->identity)))) {
                provenWritableSpan = true;
            }
            if (plainSpanResult && !provenWritableSpan) {
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    const auto found =
                        closureReturnSourcesByName.find(
                            calleeIdent->name);
                    provenWritableSpan =
                        found !=
                            closureReturnSourcesByName
                                .end() &&
                        found->second.writableSpanKnown &&
                        found->second.writableSpan;
                }
            }
            const bool successorResult =
                resultType &&
                (resultType->viewKind == "ref mut" ||
                 provenWritableSpan ||
                 ((resultType->name == "Maybe" ||
                   resultType->name == "Result") &&
                  !resultType->params.empty() &&
                  resultType->params.front().viewKind ==
                      "ref mut"));
            if (!successorResult) {
                info.unknown = true;
                return info;
            }
            if (signature &&
                !signature->externalInfo.has_value() &&
                signature->viewReturnSourceProven &&
                signature->hasViewReturnSourceSummary() &&
                !signature->viewReturnSources().empty()) {
                for (const size_t source :
                     signature->viewReturnSources()) {
                    if (source >= inputs.size()) {
                        info.unknown = true;
                        continue;
                    }
                    merge(inputs[source]);
                }
                return info;
            }
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    closureReturnSourcesByName.find(
                        calleeIdent->name);
                if (found !=
                        closureReturnSourcesByName.end() &&
                    !found->second.unknown &&
                    !found->second.sources.empty()) {
                    for (const size_t source :
                         found->second.sources) {
                        if (source >= call->args.size()) {
                            info.unknown = true;
                            continue;
                        }
                        merge(call->args[source].get());
                    }
                    return info;
                }
            }
            info.unknown = true;
            return info;
        }
        info.unknown = true;
        return info;
    }

    // The parameter indices a closure literal's result may
    // alias, or unknown when any return path is unproven.
    ClosureReturnSources closureReturnSourcesOf(
        const ClosureExpr* closure) const {
        ClosureReturnSources result;
        if (!closure) {
            result.unknown = true;
            return result;
        }
        std::vector<std::string> params;
        for (const ClosureParam& param : closure->params) {
            params.push_back(param.name);
        }
        const std::function<void(const Expr*)> classify =
            [&](const Expr* node) {
                if (!node || result.unknown) {
                    if (!node) {
                        result.unknown = true;
                    }
                    return;
                }
                const IdentExpr* root = placeRootIdent(node);
                if (root &&
                    (dynamic_cast<const IdentExpr*>(node) ||
                     dynamic_cast<const BorrowExpr*>(node) ||
                     dynamic_cast<const MemberExpr*>(node) ||
                     dynamic_cast<const IndexExpr*>(node))) {
                    const auto found = std::find(
                        params.begin(), params.end(),
                        root->name);
                    if (found == params.end()) {
                        result.unknown = true;
                        return;
                    }
                    result.sources.insert(
                        static_cast<size_t>(
                            found - params.begin()));
                    return;
                }
                if (const auto* ifExpr =
                        dynamic_cast<const IfExpr*>(node)) {
                    const auto tailOf =
                        [](const BlockStmt* block)
                        -> const Expr* {
                        if (!block ||
                            block->statements.size() != 1) {
                            return nullptr;
                        }
                        const auto* tail =
                            dynamic_cast<const ExprStmt*>(
                                block->statements.back()
                                    .get());
                        return tail ? tail->expr.get()
                                    : nullptr;
                    };
                    classify(tailOf(ifExpr->thenBlock.get()));
                    classify(tailOf(ifExpr->elseBlock.get()));
                    return;
                }
                if (const auto* call =
                        dynamic_cast<const CallExpr*>(node)) {
                    if (!semantic) {
                        result.unknown = true;
                        return;
                    }
                    const auto methodSignature =
                        semantic->lookupMethodSignature(
                            call->callee.get());
                    if (methodSignature.has_value()) {
                        const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                call->callee.get());
                        if (member &&
                            methodSignature->isBuiltin &&
                            (methodSignature->name ==
                                 "span" ||
                             methodSignature->name ==
                                 "try_span" ||
                             methodSignature->name ==
                                 "get" ||
                             methodSignature->name ==
                                 "get_mut" ||
                             methodSignature->name ==
                                 "try_get" ||
                             methodSignature->name ==
                                 "try_get_mut")) {
                            classify(member->object.get());
                            return;
                        }
                    }
                    const FunctionSignature* signature =
                        methodSignature.has_value()
                            ? &methodSignature->function
                            : semantic
                                  ->lookupCallableSignature(
                                      call->callee.get());
                    std::vector<const Expr*> inputs;
                    if (methodSignature.has_value()) {
                        const auto* member =
                            dynamic_cast<const MemberExpr*>(
                                call->callee.get());
                        if (!member) {
                            result.unknown = true;
                            return;
                        }
                        inputs.push_back(
                            member->object.get());
                    }
                    for (const auto& arg : call->args) {
                        inputs.push_back(arg.get());
                    }
                    if (signature &&
                        !signature->externalInfo
                             .has_value() &&
                        signature
                            ->viewReturnSourceProven &&
                        signature
                            ->hasViewReturnSourceSummary() &&
                        !signature->viewReturnSources()
                             .empty()) {
                        for (const size_t source :
                             signature
                                 ->viewReturnSources()) {
                            if (source >= inputs.size()) {
                                result.unknown = true;
                                return;
                            }
                            classify(inputs[source]);
                        }
                        return;
                    }
                    // `Some(x)` / `Ok(x)` payload wrap.
                    if (const auto* calleeIdent =
                            dynamic_cast<const IdentExpr*>(
                                call->callee.get())) {
                        if ((calleeIdent->name == "Some" ||
                             calleeIdent->name == "Ok") &&
                            call->args.size() == 1) {
                            classify(call->args[0].get());
                            return;
                        }
                    }
                    result.unknown = true;
                    return;
                }
                result.unknown = true;
            };
        // Only a single-tail body proves the alias: a
        // body with other statements could also store
        // through the parameter place into a captured
        // container before returning it, and that escape
        // has no summary here.
        if (closure->bodyExpr) {
            classify(closure->bodyExpr.get());
        } else if (closure->bodyBlock &&
                   closure->bodyBlock->statements.size() ==
                       1) {
            const Stmt* only =
                closure->bodyBlock->statements.front().get();
            if (const auto* ret =
                    dynamic_cast<const ReturnStmt*>(only)) {
                classify(ret->value.get());
            } else if (const auto* tail =
                           dynamic_cast<const ExprStmt*>(
                               only)) {
                classify(tail->expr.get());
            } else {
                result.unknown = true;
            }
        } else {
            result.unknown = true;
        }
        if (result.sources.empty()) {
            result.unknown = true;
        }
        // Writable proof for a plain-Span result: the
        // same single-tail body, classified for a unique
        // mutable derivation. A body with other
        // statements stays unproven here exactly as its
        // alias sources do.
        const std::function<bool(const Expr*)>
            classifyWritable = [&](const Expr* node) -> bool {
            if (!node || !semantic) {
                return false;
            }
            const ResolvedType* type =
                semantic->lookupExprType(node);
            if (!type ||
                !((type->name == "Span" &&
                   !type->isView()) ||
                  ((type->name == "Maybe" ||
                    type->name == "Result") &&
                   !type->params.empty() &&
                   type->params.front().name == "Span" &&
                   !type->params.front().isView()))) {
                return false;
            }
            if (const auto* call =
                    dynamic_cast<const CallExpr*>(node)) {
                if (const auto* calleeIdent =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    if ((calleeIdent->name == "Some" ||
                         calleeIdent->name == "Ok") &&
                        call->args.size() == 1) {
                        return classifyWritable(
                            call->args[0].get());
                    }
                    const auto found =
                        closureReturnSourcesByName.find(
                            calleeIdent->name);
                    if (found !=
                        closureReturnSourcesByName.end()) {
                        return found->second
                                   .writableSpanKnown &&
                            found->second.writableSpan;
                    }
                }
                const auto methodSignature =
                    semantic->lookupMethodSignature(
                        call->callee.get());
                if (methodSignature.has_value() &&
                    methodSignature->isBuiltin &&
                    (methodSignature->name == "span" ||
                     methodSignature->name ==
                         "try_span")) {
                    const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get());
                    if (!member) {
                        return false;
                    }
                    const ResolvedType* receiverType =
                        semantic->lookupExprType(
                            member->object.get());
                    if (receiverType &&
                        receiverType->viewKind ==
                            "ref mut") {
                        return true;
                    }
                    if (const IdentExpr* root =
                            placeRootIdent(
                                member->object.get())) {
                        for (const ClosureParam& param :
                             closure->params) {
                            if (param.name == root->name &&
                                param.type &&
                                param.type->viewKind ==
                                    "ref mut") {
                                return true;
                            }
                        }
                    }
                    return classifyWritable(
                        member->object.get());
                }
                const FunctionSignature* signature =
                    methodSignature.has_value()
                        ? &methodSignature->function
                        : semantic->lookupCallableSignature(
                              call->callee.get());
                return signature &&
                    (signature
                         ->viewReturnProvenWritableSpan ||
                     (writableSpanIdentities &&
                      writableSpanIdentities->count(
                          signature->identity)));
            }
            if (const auto* ifExpr =
                    dynamic_cast<const IfExpr*>(node)) {
                const auto tailOf =
                    [](const BlockStmt* block)
                    -> const Expr* {
                    if (!block ||
                        block->statements.size() != 1) {
                        return nullptr;
                    }
                    const auto* tail =
                        dynamic_cast<const ExprStmt*>(
                            block->statements.back().get());
                    return tail ? tail->expr.get()
                                : nullptr;
                };
                return classifyWritable(
                           tailOf(ifExpr->thenBlock.get())) &&
                    classifyWritable(
                        tailOf(ifExpr->elseBlock.get()));
            }
            return false;
        };
        const Expr* tail = nullptr;
        if (closure->bodyExpr) {
            tail = closure->bodyExpr.get();
        } else if (closure->bodyBlock &&
                   closure->bodyBlock->statements.size() ==
                       1) {
            const Stmt* only =
                closure->bodyBlock->statements.front().get();
            if (const auto* ret =
                    dynamic_cast<const ReturnStmt*>(only)) {
                tail = ret->value.get();
            } else if (const auto* exprStmt =
                           dynamic_cast<const ExprStmt*>(
                               only)) {
                tail = exprStmt->expr.get();
            }
        }
        result.writableSpanKnown = true;
        result.writableSpan =
            tail && classifyWritable(tail);
        return result;
    }

    void recordClosureReturnSources(const std::string& name,
                                    const Expr* value) {
        if (name.empty() || name == "_") {
            return;
        }
        const ResolvedType* valueType =
            semantic && value
                ? semantic->lookupExprType(value)
                : nullptr;
        if (!valueType || valueType->name != "Fn") {
            return;
        }
        ClosureReturnSources incoming;
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(value)) {
            incoming = closureReturnSourcesOf(closure);
        } else if (const auto* ident =
                       dynamic_cast<const IdentExpr*>(value)) {
            const auto found =
                closureReturnSourcesByName.find(ident->name);
            if (found != closureReturnSourcesByName.end()) {
                incoming = found->second;
            } else {
                incoming.unknown = true;
            }
        } else {
            incoming.unknown = true;
        }
        ClosureReturnSources& slot =
            closureReturnSourcesByName[name];
        slot.sources.insert(incoming.sources.begin(),
                            incoming.sources.end());
        slot.unknown = slot.unknown || incoming.unknown;
        if (!slot.writableSpanKnown) {
            slot.writableSpanKnown =
                incoming.writableSpanKnown;
            slot.writableSpan = incoming.writableSpan;
        } else {
            slot.writableSpan = slot.writableSpan &&
                incoming.writableSpanKnown &&
                incoming.writableSpan;
        }
    }

    void recordAlias(const std::string& name,
                     const AliasInfo& info) {
        AliasInfo& slot = aliasByName[name];
        slot.rootKeys.insert(info.rootKeys.begin(),
                             info.rootKeys.end());
        slot.unknown = slot.unknown || info.unknown;
    }

    void recordUnknownAlias(const std::string& name) {
        if (!name.empty() && name != "_") {
            aliasByName[name].unknown = true;
        }
    }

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
    bool isTrackedSuccessorPlace(const Expr* node) const {
        if (isOwnedPlace(node)) {
            return true;
        }
        const IdentExpr* root = placeRootIdent(node);
        if (!root) {
            return false;
        }
        const auto found = aliasByName.find(root->name);
        return found != aliasByName.end() &&
               !found->second.unknown &&
               !found->second.rootKeys.empty();
    }

    void placeRootAllowed(const Expr* node) {
        if (isTrackedSuccessorPlace(node)) {
            exprRootAllowed(node);
        } else {
            expr(node);
        }
    }

    // A type that may hold a closure: fn-deep through
    // shapes/choices, or a generic/unknown type that may
    // instantiate as one.
    bool mayContainFnDeep(const ResolvedType& type) const {
        if (type.isGeneric || type.isUnknown()) {
            return true;
        }
        for (const ResolvedType& param : type.params) {
            if (mayContainFnDeep(param)) {
                return true;
            }
        }
        return containsFnDeep(type);
    }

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
    void scrutineeValue(const Expr* node) {
        if (dynamic_cast<const IdentExpr*>(node)) {
            const bool saved = identUseAllowed;
            identUseAllowed = true;
            expr(node);
            identUseAllowed = saved;
        } else if (dynamic_cast<const MemberExpr*>(node) ||
                   dynamic_cast<const IndexExpr*>(node)) {
            exprRootAllowed(node);
        } else {
            expr(node);
        }
    }

    void adoptedValue(const Expr* node) {
        if (!node) {
            return;
        }
        if (dynamic_cast<const IdentExpr*>(node)) {
            const bool saved = identUseAllowed;
            identUseAllowed = true;
            expr(node);
            identUseAllowed = saved;
        } else if (isDirectClosurePlace(node)) {
            // `val g = holder.f` / `val g = fs[0]`: the new
            // binding adopts the capture tokens
            // (duplicateClosureCaptureTokens clones them
            // onto it), so the container does not escape.
            exprRootAllowed(node);
        } else if (dynamic_cast<const BorrowExpr*>(node)) {
            // `val r = ref fs` / `r = ref mut bag.fs`: the
            // alias binding adopts a clone of the
            // container's capture guards
            // (adoptClosureValue), so the container does
            // not escape untracked and its guard ends at
            // this last use while the clone guards the
            // source until the alias's last use -- exactly
            // like a Span alias. A parameter root has no
            // local binding key and no guard this frame may
            // release, so it stays an ordinary escaping
            // use and the caller's container stays frozen
            // for the whole call.
            const IdentExpr* root = placeRootIdent(node);
            if (root && !root->backendBindingKey.empty()) {
                exprRootAllowed(node);
            } else {
                expr(node);
            }
        } else if (dynamic_cast<const CallExpr*>(node)) {
            const bool saved = callArgUseAllowed;
            callArgUseAllowed = true;
            expr(node);
            callArgUseAllowed = saved;
        } else if (const auto* ifExpr =
                       dynamic_cast<const IfExpr*>(node)) {
            expr(ifExpr->condition.get());
            altGroup(ifExpr,
                     ownership_detail::literalBoolCondition(
                         ifExpr->condition.get()),
                     {ifExpr->thenBlock.get(),
                      ifExpr->elseBlock.get()},
                     [&] {
                         altBranchAdopted(ifExpr,
                                          ifExpr->thenBlock.get());
                         altBranchAdopted(ifExpr,
                                          ifExpr->elseBlock.get());
                     });
        } else if (const auto* pick =
                       dynamic_cast<const PickExpr*>(node)) {
            scrutineeValue(pick->value.get());
            std::vector<const void*> branchIds;
            for (const PickBranch& branch : pick->branches) {
                branchIds.push_back(branch.body.get());
            }
            altGroup(pick, std::nullopt, std::move(branchIds),
                     [&] {
                         for (const PickBranch& branch :
                              pick->branches) {
                             withUnknownAliases(
                                 branch.bindings, [&] {
                                     altBranchAdopted(
                                         pick,
                                         branch.body.get());
                                 });
                         }
                     });
        } else {
            expr(node);
        }
    }

    void expr(const Expr* node) {
        if (!node) {
            return;
        }
        if (const auto* ident = dynamic_cast<const IdentExpr*>(node)) {
            noteUse(ident);
        } else if (const auto* tuple = dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) expr(element.get());
        } else if (const auto* array = dynamic_cast<const ArrayExpr*>(node)) {
            for (const auto& element : array->elements) expr(element.get());
        } else if (const auto* binary = dynamic_cast<const BinaryExpr*>(node)) {
            expr(binary->left.get());
            if (binary->op == "and" || binary->op == "or") {
                // The right operand may never evaluate, so a
                // rebind inside it only kills on the paths
                // that reach it. A literal left operand
                // decides: `true and ...` / `false or ...`
                // always evaluate it, the opposite never.
                CarrierContextInfo info;
                info.kind = CarrierContextKind::Optional;
                const auto literal =
                    ownership_detail::literalBoolCondition(binary->left.get());
                if (literal.has_value()) {
                    const bool evaluatesRight =
                        binary->op == "and" ? *literal : !*literal;
                    info.neverEnters = !evaluatesRight;
                    info.maySkip = !evaluatesRight;
                } else {
                    info.maySkip = true;
                }
                inContext(binary->right.get(), info,
                          [&] { expr(binary->right.get()); });
            } else {
                expr(binary->right.get());
            }
        } else if (const auto* unary = dynamic_cast<const UnaryExpr*>(node)) {
            expr(unary->operand.get());
        } else if (const auto* call = dynamic_cast<const CallExpr*>(node)) {
            // A direct call of the closure binding cannot keep
            // it. A closure passed as an argument to a named
            // function or method whose result holds no closure
            // (`apply(mul, 14)`, `fs.push(mul)`,
            // `arena.alloc(mul)`) likewise ends with the call:
            // storing it clones its guard onto the receiver or
            // `ref mut` target (see argCannotEscape below). A
            // result holding a closure may be the argument
            // itself, so those escape unless a binding adopts
            // the result (callArgUseAllowed, set by
            // adoptedValue).
            const std::optional<MethodSignature> methodSignature =
                semantic ? semantic->lookupMethodSignature(
                               call->callee.get())
                         : std::nullopt;
            if (dynamic_cast<const IdentExpr*>(call->callee.get())) {
                const bool saved = identUseAllowed;
                identUseAllowed = true;
                expr(call->callee.get());
                identUseAllowed = saved;
            } else if (isDirectClosurePlace(call->callee.get())) {
                // `holder.f()` / `fs[0]()`: calling the stored
                // closure cannot keep the container.
                exprRootAllowed(call->callee.get());
            } else if (methodSignature.has_value() &&
                       dynamic_cast<const MemberExpr*>(
                           call->callee.get())) {
                // A named method cannot keep its receiver
                // untracked: a storing builtin (`fs.push(...)`,
                // `arena.alloc(...)`) tags the stored
                // closure's guard with the receiver root, a
                // reading builtin (`fs.len()`, `fs.pop()`)
                // hands any closure it extracts to the
                // result, whose receiving binding adopts a
                // clone, a user method whose store effect
                // names `self` (`holder.stash(...)`) adopts
                // the same way, an unproven summary adopts
                // conservatively onto every `ref mut` target,
                // and a proven non-storing method
                // (`holder.call_it()`) can only call the
                // stored closure, extract it into a
                // clone-guarded place, or return it under
                // its provenance summary. Those receiver
                // uses do not let the container escape; a
                // foreign method has no such summary and
                // stays escaping.
                const auto* member = dynamic_cast<const MemberExpr*>(
                    call->callee.get());
                if (!methodSignature->function.externalInfo
                         .has_value()) {
                    const bool metadata =
                        methodSignature->isBuiltin &&
                        call->args.empty() &&
                        (member->member == "len" ||
                         member->member == "is_empty" ||
                         member->member == "capacity");
                    const bool savedMetadata = metadataUse;
                    metadataUse = metadata;
                    placeRootAllowed(member->object.get());
                    metadataUse = savedMetadata;
                } else {
                    expr(member->object.get());
                }
            } else if (const auto* member =
                           dynamic_cast<const MemberExpr*>(
                               call->callee.get())) {
                // A callee member here is a method name,
                // not a field projection: the receiver is
                // a whole-root use for path purposes.
                withClearedProjection([&] {
                    exprPlaceObject(member->object.get());
                });
            } else {
                expr(call->callee.get());
            }
            const ResolvedType* resultType =
                semantic ? semantic->lookupExprType(node) : nullptr;
            const FunctionSignature* callSignature =
                methodSignature.has_value()
                    ? &methodSignature->function
                    : (semantic ? semantic->lookupCallableSignature(
                                      call->callee.get())
                                : nullptr);
            const bool namedCallee =
                callSignature != nullptr &&
                !callSignature->externalInfo.has_value();
            // A closure/container argument handed to a named
            // function or method whose result holds no
            // closure cannot escape untracked, even beside a
            // `ref mut` argument it could be stored through
            // (`apply(f, ref mut out)`, `stash(f, ref mut
            // box)`), when every place it could be stored
            // into is a tracked local owned place: a proven
            // store effect tags the stored closure's guard
            // with the target root, an unproven summary
            // adopts conservatively onto every such target,
            // and the provenance-parameter check owns any
            // mutation of the captured owner inside the
            // callee. The argument's own guard therefore
            // ends at this last use while a clone guards
            // any successor. A successor rooted at a
            // parameter or through an untracked alias
            // (`box.push(f)` over a parameter `box`,
            // `stash(f, box)` forwarding a parameter place)
            // adopts no clone this frame can release, so
            // the argument stays escaping and its guard
            // freezes the source for the rest of the frame
            // -- the caller may call the stored closure
            // after this frame changes the owner. A closure
            // or foreign callee has no summary either, so
            // its arguments stay escaping.
            bool successorsTracked = true;
            if (methodSignature.has_value()) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            call->callee.get())) {
                    const ResolvedType* receiverType =
                        semantic ? semantic->lookupExprType(
                                       member->object.get())
                                 : nullptr;
                    if (!receiverType ||
                        (mayContainFnDeep(*receiverType) &&
                         !isTrackedSuccessorPlace(member->object.get()))) {
                        successorsTracked = false;
                    }
                }
            }
            for (const auto& arg : call->args) {
                const ResolvedType* argType =
                    semantic ? semantic->lookupExprType(arg.get())
                             : nullptr;
                if (argType && argType->viewKind == "ref mut" &&
                    mayContainFnDeep(*argType) &&
                    !isTrackedSuccessorPlace(arg.get())) {
                    successorsTracked = false;
                }
            }
            const bool argCannotEscape =
                callArgUseAllowed ||
                (namedCallee && successorsTracked && resultType &&
                 !ownership_detail::typeContainsFn(*resultType));
            // A `ref`/`ref mut` fn-container place handed to
            // a named function or method (`call_first(ref
            // fs)`, `stash(ref text, ref mut box)`,
            // `extract(ref mut box, ref mut out)`) does not
            // let the container escape untracked, by the
            // same store-effect/adoption argument: a closure
            // extracted into another place clones its guard
            // there, and a returned closure's provenance
            // binds the receiving binding. The source
            // therefore freezes exactly while the container
            // (or a clone-guarded successor) may still be
            // called, and releases at its last use.
            // A closure literal with recorded return
            // sources (`val id = |x: ref mut Vec[fn]| x`)
            // is the same tracked hand-off as a named
            // callee: its single-tail body can only alias
            // the argument place into the result, whose
            // receiving binding adopts the guard clone.
            bool recordedClosureCallee = false;
            if (const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get())) {
                const auto found =
                    closureReturnSourcesByName.find(
                        calleeIdent->name);
                recordedClosureCallee =
                    found !=
                        closureReturnSourcesByName.end() &&
                    !found->second.unknown &&
                    !found->second.sources.empty();
            }
            for (const auto& arg : call->args) {
                const ResolvedType* argType =
                    semantic ? semantic->lookupExprType(arg.get())
                             : nullptr;
                if ((namedCallee || recordedClosureCallee) &&
                    argType &&
                    (argType->viewKind == "ref" ||
                     argType->viewKind == "ref mut") &&
                    containsFnDeep(*argType)) {
                    placeRootAllowed(arg.get());
                } else if (argType && argType->isPlain() &&
                           dynamic_cast<const IdentExpr*>(
                               arg.get())) {
                    // A plain value (`Id[fn]`, a scalar) is
                    // copied into the call: it holds no
                    // closure the callee could keep, even
                    // when its type mentions `fn` in a type
                    // argument (`arena.try_get(id)`), so the
                    // guard tagged on the binding ends at
                    // this last use like any carrier's.
                    const bool saved = identUseAllowed;
                    identUseAllowed = true;
                    expr(arg.get());
                    identUseAllowed = saved;
                } else if (argCannotEscape &&
                           dynamic_cast<const IdentExpr*>(
                               arg.get())) {
                    const bool saved = identUseAllowed;
                    identUseAllowed = true;
                    expr(arg.get());
                    identUseAllowed = saved;
                } else {
                    expr(arg.get());
                }
            }
        } else if (const auto* member = dynamic_cast<const MemberExpr*>(node)) {
            // Reading a plain field (`tuple.1`, a scalar
            // shape field) copies plain data out: it
            // cannot keep the carrier aggregate or any
            // closure inside it, so the root use does
            // not escape and the carrier guard ends at
            // this last use. A view/carrier/Fn-deep
            // field read stays ordinary.
            const ResolvedType* fieldType =
                semantic ? semantic->lookupExprType(node)
                         : nullptr;
            if (fieldType && !fieldType->isView() &&
                !ownership_detail::isBorrowCarrierType(
                    *fieldType) &&
                !containsFnDeep(*fieldType)) {
                exprRootAllowed(member);
            } else {
                withProjection(member->member, [&] {
                    exprPlaceObject(member->object.get());
                });
            }
        } else if (const auto* index = dynamic_cast<const IndexExpr*>(node)) {
            withProjection("[]", [&] {
                exprPlaceObject(index->object.get());
            });
            withClearedProjection(
                [&] { expr(index->index.get()); });
        } else if (const auto* borrow = dynamic_cast<const BorrowExpr*>(node)) {
            exprPlaceObject(borrow->target.get());
        } else if (const auto* closure = dynamic_cast<const ClosureExpr*>(node)) {
            // Sema's capture list is authoritative; only a
            // borrow capture marks the carrier
            // closure-mentioned, and a parameter of the same
            // name shadows the outer carrier in the body.
            const size_t captureDepth = closureCaptures.size();
            const size_t shadowDepth = closureShadowNames.size();
            for (const ClosureCapture& capture : closure->captures) {
                if (!closure->isMove) {
                    closureMentionedNames.insert(capture.name);
                }
                closureCaptures.push_back({capture.name, closure->isMove});
            }
            for (const ClosureParam& param : closure->params) {
                closureShadowNames.push_back(param.name);
            }
            const bool outer = inClosure;
            inClosure = true;
            CarrierContextInfo info;
            info.kind = CarrierContextKind::Closure;
            std::vector<std::string> paramNames;
            for (const ClosureParam& param : closure->params) {
                paramNames.push_back(param.name);
            }
            withUnknownAliases(paramNames, [&] {
                inContext(closure, info, [&] {
                    withClearedProjection([&] {
                        expr(closure->bodyExpr.get());
                        block(closure->bodyBlock.get());
                    });
                });
            });
            inClosure = outer;
            closureCaptures.resize(captureDepth);
            closureShadowNames.resize(shadowDepth);
        } else if (const auto* fstring = dynamic_cast<const FStringExpr*>(node)) {
            for (const FStringPart& part : fstring->parts) expr(part.expr.get());
        } else if (const auto* shape = dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const ShapeInitField& field : shape->fields) expr(field.value.get());
        } else if (const auto* ifExpr = dynamic_cast<const IfExpr*>(node)) {
            expr(ifExpr->condition.get());
            altGroup(ifExpr,
                     ownership_detail::literalBoolCondition(ifExpr->condition.get()),
                     {ifExpr->thenBlock.get(), ifExpr->elseBlock.get()},
                     [&] {
                         altBranch(ifExpr, ifExpr->thenBlock.get());
                         altBranch(ifExpr, ifExpr->elseBlock.get());
                     });
        } else if (const auto* pick = dynamic_cast<const PickExpr*>(node)) {
            scrutineeValue(pick->value.get());
            std::vector<const void*> branchIds;
            for (const PickBranch& branch : pick->branches) {
                branchIds.push_back(branch.body.get());
            }
            altGroup(pick, std::nullopt, std::move(branchIds), [&] {
                for (const PickBranch& branch : pick->branches) {
                    withUnknownAliases(branch.bindings, [&] {
                        altBranch(pick, branch.body.get());
                    });
                }
            });
        }
        // Literals carry no identifier use. Every other Expr
        // subclass above is enumerated; a new subclass must be
        // added here or its uses would be invisible to release.
    }

    void block(const BlockStmt* node) {
        if (!node) {
            return;
        }
        for (const auto& statement : node->statements) {
            stmt(statement.get());
        }
    }

    void stmt(const Stmt* node) {
        if (!node) {
            return;
        }
        stmtSequence[node] = nextSequence++;
        stmtContext[node] = context;
        if (const auto* blockStmt = dynamic_cast<const BlockStmt*>(node)) {
            block(blockStmt);
        } else if (const auto* exprStmt = dynamic_cast<const ExprStmt*>(node)) {
            expr(exprStmt->expr.get());
        } else if (const auto* returnStmt = dynamic_cast<const ReturnStmt*>(node)) {
            expr(returnStmt->value.get());
            noteExit(CarrierExitKind::Return);
        } else if (const auto* assign = dynamic_cast<const AssignStmt*>(node)) {
            if (isCarrierRebind(assign)) {
                // The right-hand side is evaluated before the
                // rebind kills the old borrow, so its uses are
                // recorded first: `view = view` reads the old
                // view and must keep it live until the kill.
                const AliasInfo aliasInfo =
                    aliasInfoOfValue(assign->value.get());
                adoptedValue(assign->value.get());
                const auto* target =
                    dynamic_cast<const IdentExpr*>(assign->target.get());
                recordAlias(target->name, aliasInfo);
                recordClosureReturnSources(
                    target->name, assign->value.get());
                noteKill(target->name, target->backendBindingKey);
            } else {
                // The target is a use too: writing through a
                // carrier (`cell = 5`) reads the carrier
                // binding, and a place target (`bags[0].value
                // = ...`) reads its root place. Both reads
                // happen at the store, after the right-hand
                // side has evaluated, so they are recorded
                // after it: an owner mutation in any branch
                // of the value (`cell = if flag {
                // pool.reset(); None } else { ... }`) then
                // still sees the carrier borrow live, exactly
                // as the same mutation in a preceding
                // statement does. A field/index place target
                // rooted at a local binding (`holder.f =
                // ...`, `fs[0] = ...`) adopts the stored
                // closure's guard on that root, so the root
                // use is non-escaping like a storing
                // method's receiver; a plain ident target
                // (write-through carrier) stays ordinary.
                expr(assign->value.get());
                if (dynamic_cast<const MemberExpr*>(
                        assign->target.get()) ||
                    dynamic_cast<const IndexExpr*>(
                        assign->target.get())) {
                    placeRootAllowed(assign->target.get());
                    // A whole-field replacement
                    // (`self.fs = vec[]`, `h.inner.fs =
                    // ...`) drops every closure stored
                    // under that field, so it kills a
                    // self-store guard on a slot inside
                    // it exactly as a binding rebind
                    // kills the whole root. An index
                    // target (`fs[0] = ...`) replaces
                    // one element only; sibling elements
                    // may still hold the guarded
                    // closure, so it kills nothing.
                    if (assign->op == "=") {
                        std::vector<std::string> path;
                        const Expr* place =
                            assign->target.get();
                        while (const auto* member =
                                   dynamic_cast<
                                       const MemberExpr*>(
                                       place)) {
                            path.insert(path.begin(),
                                        member->member);
                            place = member->object.get();
                        }
                        if (const auto* root =
                                dynamic_cast<
                                    const IdentExpr*>(
                                    place);
                            root && !path.empty()) {
                            noteKill(
                                root->name,
                                root->backendBindingKey,
                                std::move(path));
                        }
                    }
                } else {
                    expr(assign->target.get());
                }
            }
        } else if (const auto* binding = dynamic_cast<const BindingStmt*>(node)) {
            const AliasInfo aliasInfo =
                aliasInfoOfValue(binding->value.get());
            adoptedValue(binding->value.get());
            if (binding->tuplePattern) {
                const std::function<void(const PickPattern*)>
                    markUnknown = [&](const PickPattern* pattern) {
                        if (!pattern) {
                            return;
                        }
                        if (pattern->kind ==
                            PickPatternKind::Binding) {
                            recordUnknownAlias(pattern->name);
                        }
                        for (const auto& element :
                             pattern->elements) {
                            markUnknown(element.get());
                        }
                    };
                markUnknown(binding->tuplePattern.get());
            } else {
                recordAlias(binding->name, aliasInfo);
                recordClosureReturnSources(
                    binding->name, binding->value.get());
            }
            if (semantic && !binding->tuplePattern) {
                const auto typeIt =
                    semantic->result().bindingTypes.find(binding);
                if (typeIt != semantic->result().bindingTypes.end()) {
                    noteDefine(binding->name, binding->backendBindingKey,
                               &typeIt->second);
                }
            }
        } else if (const auto* tryStmt = dynamic_cast<const TryStmt*>(node)) {
            // The unwrapped payload aliases exactly what
            // the scrutinee value aliases (`try
            // m.get_mut(ref k)` binds a `ref mut` place
            // into `m`), so a successor store through it
            // is tracked like the direct place.
            const AliasInfo aliasInfo =
                aliasInfoOfValue(tryStmt->expr.get());
            scrutineeValue(tryStmt->expr.get());
            recordAlias(tryStmt->name, aliasInfo);
            if (tryStmt->failBlock) {
                CarrierContextInfo info;
                info.kind = CarrierContextKind::TryFail;
                withUnknownAliases({tryStmt->failName}, [&] {
                    inContext(tryStmt->failBlock.get(), info,
                              [&] {
                                  block(tryStmt->failBlock.get());
                              });
                });
            }
            if (semantic) {
                const auto typeIt =
                    semantic->result().tryBindingTypes.find(tryStmt);
                if (typeIt != semantic->result().tryBindingTypes.end()) {
                    noteDefine(tryStmt->name, tryStmt->backendBindingKey,
                               &typeIt->second);
                }
            }
        } else if (const auto* ifStmt = dynamic_cast<const IfStmt*>(node)) {
            expr(ifStmt->condition.get());
            altGroup(ifStmt,
                     ownership_detail::literalBoolCondition(ifStmt->condition.get()),
                     {ifStmt->thenBlock.get(), ifStmt->elseBlock.get()},
                     [&] {
                         altBranch(ifStmt, ifStmt->thenBlock.get());
                         altBranch(ifStmt, ifStmt->elseBlock.get());
                     });
        } else if (const auto* loop = dynamic_cast<const LoopStmt*>(node)) {
            const bool savedCondition = inLoopCondition;
            inLoopCondition = true;
            expr(loop->condition.get());
            inLoopCondition = savedCondition;
            CarrierContextInfo info;
            info.kind = CarrierContextKind::Repeat;
            const auto literal = loop->condition
                ? ownership_detail::literalBoolCondition(loop->condition.get())
                : std::optional<bool>(true);
            info.neverEnters = literal.has_value() && !*literal;
            info.maySkip = !literal.has_value();
            // A conditional loop leaves at its condition; an
            // unconditional one leaves only through stop/return.
            info.fallthroughExits = !literal.has_value();
            inContext(loop->body.get(), info, [&] { block(loop->body.get()); });
        } else if (const auto* scan = dynamic_cast<const ScanStmt*>(node)) {
            scrutineeValue(scan->iterable.get());
            CarrierContextInfo info;
            info.kind = CarrierContextKind::Repeat;
            const ResolvedType* iterableType =
                semantic ? semantic->lookupExprType(scan->iterable.get())
                         : nullptr;
            // A scan over an Array always has an element to
            // enter with, and so does a scan over a provably
            // non-empty range/vec/string literal; any other
            // scan may be empty. Every scan ends after its
            // last item.
            info.maySkip = (!iterableType ||
                            iterableType->name != "Array") &&
                           !scanIterableLiteralMustEnter(scan->iterable.get());
            info.fallthroughExits = true;
            withUnknownAliases(
                {scan->itemName, scan->indexName}, [&] {
                    inContext(scan->body.get(), info, [&] {
                        if (semantic) {
                            const auto typeIt = semantic->result()
                                                    .scanItemTypes
                                                    .find(scan);
                            if (typeIt !=
                                semantic->result()
                                    .scanItemTypes.end()) {
                                noteDefine(
                                    scan->itemName,
                                    scan->itemBindingKey,
                                    &typeIt->second);
                            }
                        }
                        block(scan->body.get());
                    });
                });
        } else if (const auto* scoped = dynamic_cast<const ScopeStmt*>(node)) {
            block(scoped->body.get());
        } else if (const auto* pick = dynamic_cast<const PickStmt*>(node)) {
            scrutineeValue(pick->value.get());
            std::vector<const void*> branchIds;
            for (const PickBranch& branch : pick->branches) {
                branchIds.push_back(branch.body.get());
            }
            altGroup(pick, std::nullopt, std::move(branchIds), [&] {
                for (const PickBranch& branch : pick->branches) {
                    withUnknownAliases(branch.bindings, [&] {
                        altBranch(pick, branch.body.get());
                    });
                }
            });
        } else if (const auto* raw = dynamic_cast<const RawStmt*>(node)) {
            block(raw->body.get());
        } else if (dynamic_cast<const StopStmt*>(node)) {
            noteExit(CarrierExitKind::Stop);
        } else if (dynamic_cast<const SkipStmt*>(node)) {
            noteExit(CarrierExitKind::Skip);
        }
    }
};

} // namespace

void OwnershipChecker::collectLastUses(const BlockStmt* body) {
    lastUseByName.clear();
    closureMentionedNames.clear();
    escapingUseNames.clear();
    loopConditionUseNames.clear();
    carrierEventsByName.clear();
    carrierExits.clear();
    carrierContexts.clear();
    carrierAltGroups.clear();
    stmtSequence.clear();
    stmtContext.clear();
    ++walkerGeneration;
    flowSegmentCache.clear();
    flowSharedSegmentCache.clear();
    flowChainFailsClosed.clear();
    releasedLexicalGuards.clear();
    hasSelfGuardTokens = false;
    LastUseWalker walker{lastUseByName, closureMentionedNames,
                         escapingUseNames, loopConditionUseNames,
                         carrierEventsByName, carrierExits, carrierContexts,
                         carrierAltGroups, stmtSequence, stmtContext,
                         semantic};
    walker.writableSpanIdentities =
        &writableSpanIdentities;
    walker.paramBindingKeys = &paramBindingKeys;
    walker.block(body);
    carrierNameInfo.clear();
    for (const auto& [name, span] : lastUseByName) {
        CarrierNameInfo& info = carrierNameInfo[name];
        info.hasLastUse = true;
        info.lastUse = span;
    }
    for (const std::string& name : closureMentionedNames) {
        carrierNameInfo[name].closureMentioned = true;
    }
    for (const std::string& name : escapingUseNames) {
        carrierNameInfo[name].escaping = true;
    }
    for (const std::string& name : loopConditionUseNames) {
        carrierNameInfo[name].loopCondition = true;
    }
    for (const auto& [name, events] : carrierEventsByName) {
        CarrierNameInfo& info = carrierNameInfo[name];
        info.hasEvents = true;
        for (const CarrierLivenessEvent& event : events) {
            if (event.kind == CarrierEventKind::Use) {
                info.hasUseEvent = true;
                info.lastUseSequence =
                    std::max(info.lastUseSequence, event.sequence);
            }
        }
    }
}

void OwnershipChecker::releaseDeadLexicalBorrows(const Stmt* stmt) {
    if (!stmt || !stmt->span.isValid()) {
        return;
    }
    const size_t* stmtSeq = stmtSequence.find(stmt);
    const CarrierContextChain* stmtCtx =
        stmtContext.find(stmt);
    const bool haveStmtPos = stmtSeq != nullptr &&
                             stmtCtx != nullptr;

    // Phase 0: self-store guards with a named slot
    // (`h.arm()` stored into `h.fs[]`, guarding `h.xs`)
    // release once no later use touches that slot or
    // the whole root, even while a disjoint sibling is
    // still used: after the stored closure's last call,
    // pushing the sibling cannot stale a buffer nothing
    // reads again (call-then-push). The proof is the
    // carrier flow proof over the root's events filtered
    // to whole-root and slot-overlapping uses plus
    // kills of the exact binding, so a later call,
    // extraction, alias derivation, whole-root hand-off,
    // or a loop back edge to any of those keeps the
    // guard. A clone on an alias/extraction carrier is
    // not released here (its carrier is not the root
    // binding; it keeps its own liveness and still
    // conflicts), and a closure-mentioned root never
    // releases early: a captured root may be read when
    // the closure runs, after any later statement.
    // Inside the storing frame itself the root may be a
    // `ref mut` parameter (`self` in `arm`, an explicit
    // `h: ref mut Holder`): no later slot use in this
    // frame proves nothing, because the caller owns the
    // root and may call the stored closure after return.
    // The proof then counts function exit as a slot use,
    // so only a kill of the slot (a whole-field
    // replacement, a whole-binding rebind) on every path
    // before exit releases the guard there
    // (integrasi47 audit).
    if (haveStmtPos && hasSelfGuardTokens) {
        const auto pathsOverlap =
            [](const std::vector<std::string>& left,
               const std::vector<std::string>& right) {
                const size_t common =
                    std::min(left.size(), right.size());
                for (size_t i = 0; i < common; ++i) {
                    if (left[i] != right[i]) {
                        return false;
                    }
                }
                return true;
            };
        for (auto& [name, state] : varStates) {
            if (state.backendBindingKey.empty()) {
                continue;
            }
            const auto infoIt = carrierNameInfo.find(name);
            if (infoIt != carrierNameInfo.end() &&
                infoIt->second.closureMentioned) {
                continue;
            }
            const auto eventsIt =
                carrierEventsByName.find(name);
            if (eventsIt == carrierEventsByName.end()) {
                continue;
            }
            std::vector<size_t> deadIds;
            for (const BorrowToken& token :
                 state.activeBorrows) {
                if (!token.selfGuard ||
                    !token.carrierAccessPath.has_value() ||
                    token.carrierBindingKey !=
                        state.backendBindingKey.str()) {
                    continue;
                }
                std::vector<CarrierLivenessEvent> filtered;
                for (const CarrierLivenessEvent& event :
                     eventsIt->second) {
                    if (event.bindingKey !=
                        state.backendBindingKey.str()) {
                        continue;
                    }
                    if (event.metadataOnly &&
                        event.usePath.size() <
                            token.carrierAccessPath->size() &&
                        pathsOverlap(
                            event.usePath,
                            *token.carrierAccessPath)) {
                        continue;
                    }
                    if (event.kind ==
                        CarrierEventKind::Kill) {
                        // A kill releases this guard only
                        // when the place it kills contains
                        // the slot: a whole-binding rebind
                        // (empty path) or a whole-field
                        // replacement above the slot.
                        if (event.usePath.size() <=
                                token.carrierAccessPath
                                    ->size() &&
                            pathsOverlap(
                                event.usePath,
                                *token.carrierAccessPath)) {
                            filtered.push_back(event);
                        }
                        continue;
                    }
                    if (event.usePath.empty() ||
                        pathsOverlap(
                            event.usePath,
                            *token.carrierAccessPath)) {
                        filtered.push_back(event);
                    }
                }
                std::string cacheKey =
                    state.backendBindingKey.str() +
                    "|selfguard|";
                for (const std::string& segment :
                     *token.carrierAccessPath) {
                    cacheKey += segment;
                    cacheKey += '/';
                }
                const bool exitIsUse =
                    state.isParameter &&
                    state.type->viewKind == "ref mut";
                if (ownership_detail::carrierNoUseBeforeKill(
                        filtered, carrierExits,
                        carrierContexts, carrierAltGroups,
                        state.backendBindingKey.str(),
                        *stmtSeq, **stmtCtx,
                        flowSegmentCache[cacheKey],
                        flowSharedSegmentCache,
                        flowPrefixScratch,
                        flowChainFailsClosed, exitIsUse)) {
                    deadIds.push_back(token.borrowId);
                }
            }
            if (!deadIds.empty()) {
                state.activeBorrows.eraseIf(
                    [&](const BorrowToken& token) {
                        return std::find(
                                   deadIds.begin(),
                                   deadIds.end(),
                                   token.borrowId) !=
                               deadIds.end();
                    });
            }
        }
    }

    // Phase 1: decide which carriers are dead at this
    // statement (textual last use, cached proof, or a
    // fresh flow proof). The proof is a pure query, so
    // evaluating it before the token guards below only
    // fills its cache earlier; a carrier the guards veto
    // keeps exactly the state it had. Deciding first
    // means the token indices of phase 2 are built only
    // for carriers that can actually release, and only
    // over those carriers: building full indices
    // (hashing every binding and every active token)
    // at nearly every statement was the dominant
    // carrier-per-level cost, because a must-enter scan
    // makes every outer carrier proof-dead at its entry
    // statement even after an outer level already
    // released its token.
    struct Candidate {
        // Views into varStates: the map is not mutated
        // while candidates are decided, and phase 3 only
        // resets lexical borrows / erases tokens, so the
        // key and binding-key strings stay put. Copying
        // both strings per candidate per statement was
        // allocation traffic at carrier-per-level nesting.
        std::string_view name;
        std::string_view backendBindingKey;
        SharedLexicalBorrow lexicalToken;
        std::vector<size_t> borrowIds;
        bool closureGuard = false;
        bool sharedWithOther = false;
        // A `ref mut` parameter carrier: its ordinary
        // tokens release at last use like any carrier's
        // (a held-claim guard on `p: ref mut Pool` ends
        // when `p` is last read), but a self-store guard
        // tagged with it escapes to the caller and is
        // kept out of this candidate's release set;
        // phase 0 and the whole-field kill decide it.
        bool keepSelfGuards = false;
    };
    std::vector<Candidate> candidates;
    for (auto& [name, state] : varStates) {
        // A borrow carrier, a closure binding, or a container
        // holding a closure (`Holder`, `Vec[fn]`, `Maybe[fn]`)
        // is a carrier: its tagged capture tokens end at its
        // last use exactly like a `ref` carrier's token.
        // Cached on the shared type: asking the carrier
        // test (several string compares) for every
        // binding at every statement was a quadratic
        // term of its own at carrier-per-level nesting.
        bool carrierType;
        if (const auto cached = state.type.cachedCarrier()) {
            carrierType = *cached;
        } else {
            carrierType =
                ownership_detail::isBorrowCarrierType(
                    state.type);
            state.type.setCachedCarrier(carrierType);
        }
        // fn-deep is only consulted for non-carrier
        // containers and the escaping guard below; asking
        // it for every carrier at every statement made
        // release quadratic in live carriers before any
        // proof ran.
        std::optional<bool> fnDeepCache;
        const auto fnDeep = [&]() {
            if (!fnDeepCache.has_value()) {
                fnDeepCache = typeContainsFnDeep(state.type);
            }
            return *fnDeepCache;
        };
        if (state.isClosureCapture || state.backendBindingKey.empty() ||
            (!carrierType && !fnDeep())) {
            continue;
        }
        if (!state.carrierInfoResolved) {
            const auto infoIt = carrierNameInfo.find(name);
            state.carrierInfoResolved = true;
            state.hasCarrierInfo =
                infoIt != carrierNameInfo.end();
            if (state.hasCarrierInfo) {
                state.carrierInfo = infoIt->second;
            }
        }
        const CarrierNameInfo* info =
            state.hasCarrierInfo ? &state.carrierInfo
                                 : nullptr;
        // A carrier defined outside this repeating body: the
        // next iteration may read it again, so only the flow
        // proof below (which re-evaluates the body for the
        // back edge) may release it here, and a loop-condition
        // use of its name blocks even that.
        const bool outerCarrierInLoop =
            state.definedLoopDepth < loopDepth;
        if (outerCarrierInLoop && info && info->loopCondition) {
            continue;
        }
        // The textual shortcut is only sound when no use
        // event sits after this statement in walker order:
        // a write-through target use is recorded after the
        // value it stores, so its span (`cell = if flag {
        // pool.reset(); None } else { ... }`, the target on
        // an earlier line than the branch) is textually
        // before the branch statement while the use itself
        // runs after it. Such a carrier falls through to
        // the flow proof, which sees the deferred use.
        const bool useEventAfterStmt =
            haveStmtPos && info && info->hasUseEvent &&
            info->lastUseSequence > *stmtSeq;
        const bool escapingParamCarrier =
            state.isParameter &&
            state.type->viewKind == "ref mut";
        const bool textualDead =
            !outerCarrierInLoop && !useEventAfterStmt &&
            (!info || !info->hasLastUse ||
             spanBefore(info->lastUse, stmt->span));
        bool dead = textualDead;
        if (!textualDead) {
            // Flow-aware release: no path from this statement
            // reads the carrier before a kill of the exact same
            // binding, so every later use reads a new borrow (or
            // the carrier is dead on that path).
            if (!haveStmtPos || !info || !info->hasEvents) {
                continue;
            }
            // A cached true proof also answers a
            // statement in a descendant structured
            // context inside its validity window: every
            // path from the deeper statement, prefixed
            // by the path that reached it, is a path
            // from the proved statement, and the window
            // (until the next kill of this binding or
            // exit) guarantees the prefix contains no
            // kill that would make the deeper borrow a
            // different one. A false proof does not
            // transfer (its witness may run through a
            // sibling branch), and neither does a true
            // proof to a shallower or sibling context.
            // At carrier-per-level nesting this answers
            // every outer carrier at every inner level
            // from the one proof at the outermost scan.
            const bool proofCacheHit =
                state.proofValid &&
                state.proofGeneration == walkerGeneration &&
                *stmtSeq < state.proofValidUntil &&
                ((state.proofContextSize ==
                      (*stmtCtx)->size() &&
                  state.proofInnermost ==
                      ((*stmtCtx)->empty()
                           ? nullptr
                           : (*stmtCtx)->back())) ||
                 (state.proofResult &&
                  state.proofContextSize <=
                      (*stmtCtx)->size() &&
                  (state.proofContextSize == 0 ||
                   (**stmtCtx)
                           [state.proofContextSize - 1] ==
                       state.proofInnermost)));
            if (proofCacheHit) {
                if (!state.proofResult) {
                    continue;
                }
                dead = true;
            } else {
                const auto events =
                    carrierEventsByName.find(name);
                if (events == carrierEventsByName.end()) {
                    continue;
                }
                const bool noUseBeforeKill =
                    ownership_detail::carrierNoUseBeforeKill(
                        events->second, carrierExits,
                        carrierContexts, carrierAltGroups,
                        state.backendBindingKey.str(),
                        *stmtSeq, **stmtCtx,
                        flowSegmentCache
                            [state.backendBindingKey.str()],
                        flowSharedSegmentCache,
                        flowPrefixScratch,
                        flowChainFailsClosed);
                // Valid until the next event that can change
                // the answer: any event after a false result,
                // the next kill of this binding after a true
                // one (see the proof cache on TrackedVar).
                size_t validUntil =
                    std::numeric_limits<size_t>::max();
                for (const CarrierLivenessEvent& event :
                     events->second) {
                    if (event.sequence <= *stmtSeq) {
                        continue;
                    }
                    if (!noUseBeforeKill ||
                        (event.kind ==
                             CarrierEventKind::Kill &&
                         event.bindingKey ==
                             state.backendBindingKey)) {
                        validUntil = event.sequence;
                        break;
                    }
                }
                for (const CarrierExitEvent& exit :
                     carrierExits) {
                    if (exit.sequence > *stmtSeq) {
                        validUntil =
                            std::min(validUntil, exit.sequence);
                        break;
                    }
                }
                state.proofValid = true;
                state.proofResult = noUseBeforeKill;
                state.proofInnermost =
                    (*stmtCtx)->empty()
                        ? nullptr
                        : (*stmtCtx)->back();
                state.proofContextSize =
                    (*stmtCtx)->size();
                state.proofValidUntil = validUntil;
                state.proofGeneration = walkerGeneration;
                dead = noUseBeforeKill;
            }
        }
        if (!dead) {
            continue;
        }
        Candidate candidate;
        candidate.name = name;
        candidate.backendBindingKey =
            state.backendBindingKey.str();
        candidate.lexicalToken = state.lexicalBorrow;
        // A closure-mentioned or escaping carrier may still
        // release its own tokens when every token is guarded
        // by a clone that stays active on the ultimate owner
        // (a borrow-capture clone, a copy/store adoption
        // clone) or whose clone has provably ended (a
        // transient call, a carrier rebind). Without such a
        // clone the carrier's token is the only guard on an
        // owner a stored/returned/captured closure may read
        // after any later statement, so it stays lexical.
        candidate.closureGuard =
            info && (info->closureMentioned ||
                     (info->escaping && fnDeep()));
        candidate.keepSelfGuards = escapingParamCarrier;
        if (candidate.lexicalToken.has_value() &&
            candidate.lexicalToken->borrowId != 0) {
            candidate.borrowIds.push_back(
                candidate.lexicalToken->borrowId);
        }
        candidates.push_back(std::move(candidate));
    }
    if (candidates.empty()) {
        return;
    }

    // Phase 2: each candidate's active tokens -- the one
    // it still holds lexically (seeded above), plus every
    // token it acquired that a branch/loop join carried
    // past the point where the lexical token was merged
    // away or replaced by another path's token. The
    // carrier binding key on the token keeps an alias
    // carrier's equal token out of this set. One scan
    // over the bindings and their active tokens answers
    // every candidate at once, keyed by candidate
    // carrier key / borrow id, instead of indexing all
    // bindings and tokens whether they can release or
    // not.
    {
        // Open-addressing candidate table: one
        // allocation, no per-entry node, rebuilt per
        // statement over candidates only.
        size_t capacity = 16;
        while (capacity < candidates.size() * 2) {
            capacity *= 2;
        }
        std::vector<std::pair<std::string_view, size_t>>
            candidateByKey(
                capacity,
                {std::string_view{},
                 std::numeric_limits<size_t>::max()});
        const size_t mask = capacity - 1;
        const auto slotOf = [&](std::string_view key) {
            size_t slot =
                std::hash<std::string_view>{}(key) & mask;
            while (candidateByKey[slot].second !=
                       std::numeric_limits<size_t>::max() &&
                   candidateByKey[slot].first != key) {
                slot = (slot + 1) & mask;
            }
            return slot;
        };
        // Several candidates can share one carrier key
        // (an inherited token's bindings); chain them
        // so every one collects the key's token ids,
        // exactly as the old key index answered each.
        std::vector<size_t> nextCandidate(
            candidates.size(),
            std::numeric_limits<size_t>::max());
        for (size_t i = 0; i < candidates.size(); ++i) {
            std::pair<std::string_view, size_t>& entry =
                candidateByKey[slotOf(
                    candidates[i].backendBindingKey)];
            nextCandidate[i] = entry.second;
            entry = {candidates[i].backendBindingKey, i};
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    if (active.carrierBindingKey.empty() ||
                        active.borrowId == 0) {
                        return;
                    }
                    size_t found =
                        candidateByKey
                            [slotOf(active.carrierBindingKey)]
                                .second;
                    while (found !=
                           std::numeric_limits<
                               size_t>::max()) {
                        if (active.selfGuard &&
                            candidates[found]
                                .keepSelfGuards) {
                            found = nextCandidate[found];
                            continue;
                        }
                        std::vector<size_t>& ids =
                            candidates[found].borrowIds;
                        if (std::find(
                                ids.begin(), ids.end(),
                                active.borrowId) ==
                            ids.end()) {
                            ids.push_back(active.borrowId);
                        }
                        found = nextCandidate[found];
                    }
                });
        }
    }
    // A token shared with another live binding (a pick
    // branch binding or a try binding inheriting the
    // carrier's token) stays until scope end, since
    // releasing through one name would unprotect the
    // other. The closure guard needs, per candidate
    // token, whether some active token is a reborrow
    // descendant of it. Both are one scan each, over
    // candidate ids only.
    size_t totalCandidateIds = 0;
    for (const Candidate& candidate : candidates) {
        totalCandidateIds += candidate.borrowIds.size();
    }
    size_t idCapacity = 16;
    while (idCapacity < totalCandidateIds * 2) {
        idCapacity *= 2;
    }
    std::vector<std::pair<size_t, size_t>> candidateById(
        idCapacity,
        {std::numeric_limits<size_t>::max(),
         std::numeric_limits<size_t>::max()});
    const size_t idMask = idCapacity - 1;
    const auto idSlotOf = [&](size_t id) {
        size_t slot = (id * 0x9e3779b97f4a7c15ULL) & idMask;
        while (candidateById[slot].first !=
                   std::numeric_limits<size_t>::max() &&
               candidateById[slot].first != id) {
            slot = (slot + 1) & idMask;
        }
        return slot;
    };
    for (size_t i = 0; i < candidates.size(); ++i) {
        for (const size_t id : candidates[i].borrowIds) {
            std::pair<size_t, size_t>& entry =
                candidateById[idSlotOf(id)];
            if (entry.first ==
                std::numeric_limits<size_t>::max()) {
                entry = {id, i};
            } else if (entry.second != i) {
                // One token id in several candidates is
                // a shared token: every holder is vetoed,
                // not only the first one indexed. The
                // holder scan below then only has to
                // catch a non-candidate holder of a
                // single-candidate token.
                candidates[entry.second].sharedWithOther =
                    true;
                candidates[i].sharedWithOther = true;
            }
        }
    }
    const auto candidateIndexOf = [&](size_t id) {
        return candidateById[idSlotOf(id)].second;
    };
    if (totalCandidateIds != 0) {
        for (const auto& [name, state] : varStates) {
            if (!state.lexicalBorrow.has_value() ||
                state.lexicalBorrow->borrowId == 0) {
                continue;
            }
            const size_t found = candidateIndexOf(
                state.lexicalBorrow->borrowId);
            if (found !=
                    std::numeric_limits<size_t>::max() &&
                candidates[found].name !=
                    std::string_view(name)) {
                candidates[found].sharedWithOther = true;
            }
        }
    }
    std::unordered_set<size_t> descendantAncestorIds;
    const bool anyClosureGuard = std::any_of(
        candidates.begin(), candidates.end(),
        [](const Candidate& candidate) {
            return candidate.closureGuard &&
                   !candidate.borrowIds.empty();
        });
    if (anyClosureGuard && totalCandidateIds != 0) {
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    for (const size_t ancestor :
                         active.reborrowAncestorIds) {
                        if (ancestor != active.borrowId &&
                            candidateIndexOf(ancestor) !=
                                std::numeric_limits<
                                    size_t>::max()) {
                            descendantAncestorIds.insert(
                                ancestor);
                        }
                    }
                });
        }
    }

    std::vector<const Candidate*> dead;
    for (const Candidate& candidate : candidates) {
        if (candidate.borrowIds.empty() &&
            !candidate.lexicalToken.has_value()) {
            continue;
        }
        if (candidate.closureGuard) {
            bool guarded = !candidate.borrowIds.empty();
            for (const size_t borrowId :
                 candidate.borrowIds) {
                if (endedCaptureSourceIds.count(borrowId)) {
                    continue;
                }
                if (!descendantAncestorIds.count(borrowId)) {
                    guarded = false;
                    break;
                }
            }
            if (!guarded) {
                continue;
            }
        }
        if (candidate.sharedWithOther) {
            continue;
        }
        dead.push_back(&candidate);
    }
    if (dead.empty()) {
        return;
    }

    // Phase 3: release every dead carrier's tokens in
    // one pass. The released tokens are capture clones
    // whose guard has provably ended on every path from
    // here (last use, or no use before a kill): record
    // their source tokens as ended, exactly as a rebind
    // kill does, so the source carrier (`sa` captured by
    // a closure stored in a loop, its clone released at
    // the loop tail) may release at its own last use
    // instead of staying lexical forever. Recording is
    // a set insert over ancestors, so batching every
    // dead carrier's ending tokens records exactly the
    // per-carrier sequence's set.
    size_t totalDeadIds = 0;
    for (const Candidate* candidate : dead) {
        totalDeadIds += candidate->borrowIds.size();
    }
    size_t deadCapacity = 16;
    while (deadCapacity < totalDeadIds * 2) {
        deadCapacity *= 2;
    }
    std::vector<size_t> deadIds(
        deadCapacity, std::numeric_limits<size_t>::max());
    const size_t deadMask = deadCapacity - 1;
    const auto deadSlotOf = [&](size_t id) {
        size_t slot =
            (id * 0x9e3779b97f4a7c15ULL) & deadMask;
        while (deadIds[slot] !=
                   std::numeric_limits<size_t>::max() &&
               deadIds[slot] != id) {
            slot = (slot + 1) & deadMask;
        }
        return slot;
    };
    for (const Candidate* candidate : dead) {
        for (const size_t id : candidate->borrowIds) {
            deadIds[deadSlotOf(id)] = id;
        }
    }
    const auto isDeadId = [&](size_t id) {
        return deadIds[deadSlotOf(id)] == id;
    };
    if (totalDeadIds != 0) {
        std::vector<BorrowToken> ending;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.forEachToken(
                [&](const BorrowToken& active) {
                    if (isDeadId(active.borrowId)) {
                        ending.push_back(active);
                    }
                });
        }
        noteCaptureTokensEnded(ending);
    }
    for (const Candidate* carrier : dead) {
        const auto it =
            varStates.find(std::string(carrier->name));
        if (it != varStates.end() &&
            it->second.lexicalBorrow.has_value() &&
            carrier->lexicalToken.has_value() &&
            it->second.lexicalBorrow->borrowId ==
                carrier->lexicalToken->borrowId) {
            BorrowToken released = *carrier->lexicalToken;
            if (released.carrierBindingKey.empty()) {
                released.carrierBindingKey =
                    it->second.backendBindingKey;
            }
            if (!released.carrierBindingKey.empty()) {
                releasedLexicalGuards
                    [released.carrierBindingKey] =
                    SharedBorrowToken::make(
                        released);
            }
            it->second.lexicalBorrow.reset();
        }
    }
    // Release by exact borrow id: two shared borrows of
    // one owner hold equal tokens, and equality release
    // could drop the wrong carrier's token.
    if (totalDeadIds != 0) {
        for (auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            if (ownerState.activeBorrows.empty()) {
                continue;
            }
            ownerState.activeBorrows.eraseIf(
                [&](const BorrowToken& active) {
                    return isDeadId(active.borrowId);
                });
        }
    }
    // A lexical token without an id (transient
    // acquisition) releases by equality on its root, as
    // before.
    for (const Candidate* carrier : dead) {
        if (carrier->lexicalToken.has_value() &&
            carrier->lexicalToken->borrowId == 0) {
            const BorrowToken& token =
                *carrier->lexicalToken;
            const auto rootIt =
                varStates.find(borrowTokenRootEntryKey(token));
            if (rootIt != varStates.end() &&
                rootIt->second.bindingIdentity ==
                    token.rootBindingIdentity) {
                rootIt->second.activeBorrows.eraseLastEqual(
                    token);
            }
        }
    }
}

} // namespace claw::frontend
