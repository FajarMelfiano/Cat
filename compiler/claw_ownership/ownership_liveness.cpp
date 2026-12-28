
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


#include "claw_ownership/ownership_internal.h"
#include "claw_ownership/ownership_liveness_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/range_literal.h"

#include <algorithm>
#include <functional>
#include <limits>
#include <string_view>

namespace claw::frontend {

using namespace ownership_detail;

namespace ownership_detail {

bool spanBefore(const SourceSpan& left, const SourceSpan& right) {
    if (left.line != right.line) {
        return left.line < right.line;
    }
    return left.column < right.column;
}

std::string LastUseWalker::eventKey(const std::string& name,
                     const std::string& key) const {
    if (!key.empty() || !paramBindingKeys) {
        return key;
    }
    const auto it = paramBindingKeys->find(name);
    return it == paramBindingKeys->end()
               ? key
               : it->second;
}

// Walk a place object: only a place-shaped object
// continues the projection; anything else (a call
// temporary) is walked with a cleared stack so its
// inner uses record their own paths.
void LastUseWalker::exprPlaceObject(const Expr* node) {
    if (dynamic_cast<const IdentExpr*>(node) ||
        dynamic_cast<const MemberExpr*>(node) ||
        dynamic_cast<const IndexExpr*>(node) ||
        dynamic_cast<const BorrowExpr*>(node)) {
        expr(node);
    } else {
        withClearedProjection([&] { expr(node); });
    }
}


std::optional<bool> LastUseWalker::capturedHere(const std::string& name) const {
    for (auto it = closureCaptures.rbegin();
         it != closureCaptures.rend(); ++it) {
        if (it->first == name) {
            return it->second;
        }
    }
    return std::nullopt;
}

bool LastUseWalker::shadowedHere(const std::string& name) const {
    return std::find(closureShadowNames.begin(),
                     closureShadowNames.end(), name) !=
           closureShadowNames.end();
}

bool LastUseWalker::moveCapturedHere(const std::string& name) const {
    const auto captured = capturedHere(name);
    return captured.has_value() && *captured;
}


void LastUseWalker::altBranch(const void* groupId, const BlockStmt* branch) {
    if (!branch) {
        return;
    }
    CarrierContextInfo info;
    info.kind = CarrierContextKind::AltBranch;
    info.group = groupId;
    inContext(branch, info, [&] { block(branch); });
}


void LastUseWalker::noteUse(const IdentExpr* ident) {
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


void LastUseWalker::noteKill(const std::string& name,
              const std::string& bindingKey,
              std::vector<std::string> path ) {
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


void LastUseWalker::noteExit(CarrierExitKind kind) {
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
bool LastUseWalker::containsFnDeep(const ResolvedType& type) const {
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
bool LastUseWalker::isCarrierRebind(const AssignStmt* assign) const {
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
void LastUseWalker::noteDefine(const std::string& name, const std::string& bindingKey,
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
void LastUseWalker::adoptedBlock(const BlockStmt* branch) {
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


void LastUseWalker::altBranchAdopted(const void* groupId,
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
bool LastUseWalker::isDirectClosurePlace(const Expr* node) const {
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
void LastUseWalker::exprRootAllowed(const Expr* node) {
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
const IdentExpr* LastUseWalker::placeRootIdent(const Expr* node) const {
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
bool LastUseWalker::isOwnedPlace(const Expr* node) const {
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

} // namespace ownership_detail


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

} // namespace claw::frontend
