#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

// Borrow-capture closure carriers: a closure that captures by
// borrow holds one shared borrow token per capture on the
// captured owner. Tagging those tokens with the closure
// binding's key makes the binding a borrow carrier like a
// `ref`/`Span` binding, so the dataflow last-use release ends
// the capture borrow at the closure's last use instead of the
// lexical scope end. The walker guards the release with the
// escaping-use set, so a closure that is stored, returned, or
// captured keeps its capture borrow lexical.
void OwnershipChecker::tagPendingClosureCaptures(
    const std::string& carrierKey, size_t frameDepth) {
    if (carrierKey.empty()) {
        return;
    }
    std::unordered_set<size_t> borrowIds;
    for (size_t frame = frameDepth;
         frame < pendingClosureCaptureFrames.size(); ++frame) {
        for (const size_t borrowId : pendingClosureCaptureFrames[frame].borrowIds) {
            borrowIds.insert(borrowId);
        }
    }
    if (borrowIds.empty()) {
        return;
    }
    for (auto& [ownerName, ownerState] : varStates) {
        (void)ownerName;
        ownerState.activeBorrows.updateIf(
            [&](const BorrowToken& active) {
                return borrowIds.count(active.borrowId) != 0;
            },
            [&](BorrowToken& active) {
                active.carrierBindingKey = carrierKey;
            });
    }
    for (auto& [orphan, ownerDepth] : orphanedCaptureTokens) {
        (void)ownerDepth;
        if (borrowIds.count(orphan.borrowId)) {
            orphan.carrierBindingKey = carrierKey;
        }
    }
}

void OwnershipChecker::markAggregateTransfers(
    const std::vector<Expr*>& elements) {
    // A parameter element's ident carries no backend key
    // in the main pass; its tracked state does.
    const auto elementKeyOf =
        [&](const IdentExpr* ident) -> std::string {
        if (!ident->backendBindingKey.empty()) {
            return ident->backendBindingKey;
        }
        const auto stateIt = varStates.find(ident->name);
        return stateIt == varStates.end()
            ? std::string{}
            : stateIt->second.backendBindingKey.str();
    };
    std::unordered_set<std::string> elementKeys;
    for (Expr* element : elements) {
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(element)) {
            const std::string key = elementKeyOf(ident);
            if (!key.empty()) {
                elementKeys.insert(key);
            }
        }
    }
    if (elements.size() < 2 || elementKeys.empty()) {
        return;
    }
    for (Expr* element : elements) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(element);
        if (!ident) {
            continue;
        }
        const std::string makerKey = elementKeyOf(ident);
        const auto stateIt = varStates.find(ident->name);
        if (stateIt == varStates.end() ||
            stateIt->second.activeBorrows.empty()) {
            continue;
        }
        // Every live borrow of the maker must be a derived
        // closure guard whose carrier is another element
        // of this same aggregate; any other borrow (a
        // view, a closure staying outside) still conflicts
        // with the move exactly as before.
        bool transferable = true;
        bool derivedTogether = false;
        for (const BorrowToken& token :
             stateIt->second.activeBorrows) {
            // The maker's own provenance seed token is
            // carried by the maker itself and travels with
            // it; every other live borrow must be a derived
            // guard whose carrier is another element.
            if (!makerKey.empty() &&
                token.carrierBindingKey == makerKey &&
                token.rootBindingIdentity ==
                    stateIt->second.bindingIdentity) {
                continue;
            }
            if (!elementKeys.count(token.carrierBindingKey) ||
                (!makerKey.empty() &&
                 token.carrierBindingKey == makerKey)) {
                transferable = false;
                break;
            }
            derivedTogether = true;
        }
        transferable = transferable && derivedTogether;
        if (!transferable) {
            continue;
        }
        aggregateTransferIdents.insert(element);
        for (const BorrowToken& token :
             stateIt->second.activeBorrows) {
            pendingAggregateTransferTokens.push_back(token);
        }
    }
}

void OwnershipChecker::markSelfGuardedTransfer(
    Expr* value, const std::string& adoptedCarrierKey) {
    const auto* ident = dynamic_cast<const IdentExpr*>(value);
    if (!ident || ident->backendBindingKey.empty()) {
        return;
    }
    const auto stateIt = varStates.find(ident->name);
    if (stateIt == varStates.end() ||
        stateIt->second.activeBorrows.empty()) {
        return;
    }
    // Moving a self-guarded maker/result aggregate whole
    // (`val q = p`, `return p`) transfers the pair
    // together; the guard root already names the
    // aggregate, so only the move conflict is exempted.
    for (const BorrowToken& token :
         stateIt->second.activeBorrows) {
        if (token.carrierBindingKey ==
            ident->backendBindingKey) {
            continue;
        }
        // A binding statement adopts the source's guards
        // onto the new binding before checking the move
        // (consuming the source clears them), so a clone
        // tagged with exactly that new binding's key is
        // the pre-adopted guard travelling with the
        // aggregate, not an outside borrow blocking it.
        // Any other carrier (a scan view, a live alias)
        // still blocks the move.
        if (adoptedCarrierKey.empty() ||
            token.carrierBindingKey != adoptedCarrierKey) {
            return;
        }
    }
    aggregateTransferIdents.insert(value);
}

bool OwnershipChecker::consumeAggregateTransfer(
    const Expr* ident) {
    return aggregateTransferIdents.erase(ident) != 0;
}

void OwnershipChecker::markPlainMakerTransfer(
    Expr* value, const std::string& targetName,
    size_t targetDepth, bool targetIsParameter) {
    pendingPlainMakerTransfers.clear();
    if (!value || targetIsParameter ||
        targetName == "_") {
        // A discard binding (`val _ = Bag { fs:
        // vec[m] }`) drops its value at the end of
        // the statement, not at scope exit, so it is
        // not a keeping place: the guarded element
        // keeps the ordinary move conflict while its
        // carrier is still used afterwards
        // (integrasi58 audit: the discard form
        // passed check where dropping the same
        // aggregate through a helper argument or an
        // inner scope already conflicted). A discard
        // after the carrier's last use stays legal
        // through the ordinary liveness release.
        return;
    }
    // Collect the element idents a plain move or an
    // aggregate literal wrap moves into the target
    // binding: the value itself, tuple/Array/Vec
    // elements, shape fields, and the payload of a
    // `Some`/`Ok`/`Err`/choice-variant/`Anchor.new`
    // constructor, recursively. The tail value of an
    // `if`/`pick` branch is the same grammar: the
    // branch tail moves straight into the target
    // binding, so a sibling kept by one branch's
    // literal (`Bag { fs: vec[m] }`) while another
    // branch stores it and hands the replaced element
    // back (`bags.replace(0, Bag { fs: vec[m] })`)
    // retargets its guard to the target exactly as
    // the direct wrap does; the bound-result store
    // call itself is a leaf here, because the store
    // mechanism retargets the element it stores to
    // the container and this same target, and
    // collecting its argument would exempt a move
    // that mechanism may still reject. A set/map
    // literal is a proven wrap only when no entry can
    // drop: a single entry, or every key/element a
    // distinct literal (canonical decimal int, string,
    // char, or bool), so no duplicate replaces or
    // drops an entry that may own a sibling closure's
    // environment. A user call, a condition or
    // scrutinee, a non-tail branch statement, a
    // set/map literal with possibly-duplicate keys, or
    // any other shape is not a proven wrap and keeps
    // the ordinary move conflict.
    std::vector<IdentExpr*> elements;
    bool provenWrap = true;
    const std::function<void(Expr*)> collect =
        [&](Expr* node) {
            if (!node || !provenWrap) {
                return;
            }
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(node)) {
                elements.push_back(ident);
                return;
            }
            if (auto* tuple =
                    dynamic_cast<TupleExpr*>(node)) {
                for (auto& element : tuple->elements) {
                    collect(element.get());
                }
                return;
            }
            if (auto* array =
                    dynamic_cast<ArrayExpr*>(node)) {
                if (array->isSet || array->isMap) {
                    // The literal key/element identity, or
                    // empty when the node is not a literal
                    // whose equality is textual: canonical
                    // decimal ints (optionally negated),
                    // strings, chars, and bools. Other
                    // spellings (hex, underscores, suffixes,
                    // floats) stay unproven rather than
                    // guessed equal or distinct.
                    const auto literalKey =
                        [](const Expr* key) -> std::string {
                        if (const auto* boolean =
                                dynamic_cast<const BoolExpr*>(
                                    key)) {
                            return boolean->value ? "b:1"
                                                  : "b:0";
                        }
                        if (const auto* text =
                                dynamic_cast<const StringExpr*>(
                                    key)) {
                            return "s:" + text->value;
                        }
                        if (const auto* ch =
                                dynamic_cast<const CharExpr*>(
                                    key)) {
                            return "c:" +
                                std::to_string(ch->value);
                        }
                        const IntExpr* integer =
                            dynamic_cast<const IntExpr*>(key);
                        std::string sign;
                        if (const auto* unary =
                                dynamic_cast<const UnaryExpr*>(
                                    key);
                            unary && unary->op == "-") {
                            integer = dynamic_cast<
                                const IntExpr*>(
                                unary->operand.get());
                            sign = "-";
                        }
                        if (!integer || integer->value.empty() ||
                            !std::all_of(
                                integer->value.begin(),
                                integer->value.end(),
                                [](char c) {
                                    return c >= '0' &&
                                           c <= '9';
                                }) ||
                            (integer->value.size() > 1 &&
                             integer->value.front() == '0')) {
                            return {};
                        }
                        return "i:" + sign + integer->value;
                    };
                    const size_t stride =
                        array->isMap ? 2 : 1;
                    if (array->elements.size() % stride != 0) {
                        provenWrap = false;
                        return;
                    }
                    if (array->elements.size() > stride) {
                        std::set<std::string> seen;
                        for (size_t i = 0;
                             i < array->elements.size();
                             i += stride) {
                            const std::string key =
                                literalKey(
                                    array->elements[i].get());
                            if (key.empty() ||
                                !seen.insert(key).second) {
                                provenWrap = false;
                                return;
                            }
                        }
                    }
                }
                for (auto& element : array->elements) {
                    collect(element.get());
                }
                return;
            }
            if (auto* shapeInit =
                    dynamic_cast<ShapeInitExpr*>(node)) {
                for (auto& field : shapeInit->fields) {
                    collect(field.value.get());
                }
                return;
            }
            if (auto* call =
                    dynamic_cast<CallExpr*>(node)) {
                // A bound-result store whose result this
                // target keeps is a leaf: the store
                // mechanism retargets the stored element
                // to the container and this target (see
                // the grammar note above).
                const auto method =
                    resolveMethodSignature(
                        call->callee.get());
                if (method.has_value() &&
                    method->isBuiltin &&
                    (method->name == "try_push" ||
                     method->name == "insert" ||
                     method->name == "replace")) {
                    return;
                }
                const ResolvedType callType =
                    typeOfExpr(node);
                bool constructor = false;
                if (const auto* callee =
                        dynamic_cast<const IdentExpr*>(
                            call->callee.get())) {
                    constructor =
                        (callType.name == "Maybe" &&
                         callee->name == "Some") ||
                        (callType.name == "Result" &&
                         (callee->name == "Ok" ||
                          callee->name == "Err"));
                } else if (const auto* member =
                               dynamic_cast<
                                   const MemberExpr*>(
                                   call->callee.get())) {
                    if (callType.name == "Anchor" &&
                        member->member == "new") {
                        constructor = true;
                    } else if (semantic) {
                        ResolvedType base = callType;
                        base.viewKind.clear();
                        base.viewScope.clear();
                        if (const ChoiceInfo* choice =
                                semantic
                                    ->lookupChoiceForType(
                                        base)) {
                            constructor =
                                choice->variants.count(
                                    member->member) != 0;
                        }
                    }
                }
                if (!constructor) {
                    provenWrap = false;
                    return;
                }
                for (auto& arg : call->args) {
                    collect(arg.get());
                }
                return;
            }
            // An `if`/`pick` branch tail value moves
            // straight into the target binding; the
            // condition, the scrutinee, and non-tail
            // branch statements stay outside the
            // grammar, and a branch without a tail
            // value is not a proven wrap.
            const auto collectBranchTail =
                [&](const BlockStmt* block) {
                    if (!block ||
                        block->statements.empty()) {
                        provenWrap = false;
                        return;
                    }
                    if (auto* tail =
                            dynamic_cast<ExprStmt*>(
                                block->statements.back()
                                    .get())) {
                        collect(tail->expr.get());
                    } else {
                        provenWrap = false;
                    }
                };
            if (auto* ifExpr =
                    dynamic_cast<IfExpr*>(node)) {
                collectBranchTail(
                    ifExpr->thenBlock.get());
                collectBranchTail(
                    ifExpr->elseBlock.get());
                return;
            }
            if (auto* pickExpr =
                    dynamic_cast<PickExpr*>(node)) {
                if (pickExpr->branches.empty()) {
                    provenWrap = false;
                    return;
                }
                for (auto& branch :
                     pickExpr->branches) {
                    collectBranchTail(
                        branch.body.get());
                }
                return;
            }
            // A non-capturing closure literal beside the
            // guarded element (`map { 1: m, 2: || true }`)
            // owns no environment the guard tracks; a
            // capturing one may hold the sibling itself.
            if (const auto* closure =
                    dynamic_cast<ClosureExpr*>(node)) {
                if (!closure->captures.empty()) {
                    provenWrap = false;
                }
                return;
            }
            // A scalar literal or other unguarded leaf
            // beside the guarded element (`(m, 1)`) moves
            // nothing the guard tracks.
            if (typeContainsFnDeep(typeOfExpr(node)) ||
                isBorrowCarrierType(typeOfExpr(node))) {
                provenWrap = false;
            }
        };
    collect(value);
    if (!provenWrap || elements.empty()) {
        return;
    }
    const bool plainMove =
        dynamic_cast<IdentExpr*>(value) != nullptr;
    if (plainMove &&
        typeOfExpr(value).name != "Fn") {
        // A plain move of a non-closure guarded element
        // (`val text2 = text` while `f` views it) keeps
        // the ordinary conflict; only the wrap forms
        // above retarget those guards.
        return;
    }
    std::unordered_set<std::string> elementKeys;
    for (const IdentExpr* element : elements) {
        const auto stateIt = varStates.find(element->name);
        const std::string key =
            !element->backendBindingKey.empty()
                ? element->backendBindingKey
                : (stateIt == varStates.end()
                       ? std::string{}
                       : stateIt->second.backendBindingKey
                             .str());
        if (!key.empty()) {
            elementKeys.insert(key);
        }
    }
    static const std::unordered_set<std::string>
        heapStable = {"Fn",    "Anchor", "String", "Vec",
                      "Queue", "Map",    "Set",    "Arena"};
    // Every live borrow of a guarded element must be a
    // derived guard (carrier is another binding, root
    // is the element) or the element's own provenance
    // seed. A capture whose source is a view binding of
    // the element itself (`val s = text.as_str()`, `f`
    // captures `s`, wrap `text`) qualifies: the view
    // bits point into the heap-stable buffer the wrap
    // moves without changing its address, and the
    // retargeted guard freezes the target binding. Any
    // other borrow (a `ref mut` view, an envguard stamp
    // naming an aggregate that owns the environment, a
    // carrier that is itself an element of this same
    // aggregate -- that pair travels through
    // markAggregateTransfers instead) keeps the
    // ordinary move conflict.
    const auto captureSourceOk =
        [&](const BorrowToken& token,
            const TrackedVar& element) {
            if (token.captureSourceBindingIdentity.empty() ||
                token.captureSourceBindingIdentity ==
                    element.bindingIdentity) {
                return true;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                    token.captureSourceBindingIdentity) {
                    continue;
                }
                // The source's lexical borrow may already
                // be released at its last use (`val s =
                // text.as_str()` captured by the sibling,
                // then the element moves): the token
                // root is the heap-stable element itself
                // and the guard retargets to the adopter,
                // so dropping the source view/copy handle
                // cannot free storage the element still
                // holds in the adopter.
                return (state.lexicalBorrow.has_value() &&
                        state.lexicalBorrow
                                ->rootBindingIdentity ==
                            element.bindingIdentity) ||
                    state.type->isView() ||
                    isBorrowCarrierType(state.type) ||
                    typeContainsFnDeep(state.type);
            }
            // Source binding already gone (scope exited
            // after its last use): same argument.
            return true;
        };
    std::vector<BorrowToken> derived;
    std::vector<IdentExpr*> guarded;
    for (IdentExpr* element : elements) {
        const auto elementIt =
            varStates.find(element->name);
        if (elementIt == varStates.end() ||
            elementIt->second.activeBorrows.empty()) {
            continue;
        }
        const TrackedVar& state = elementIt->second;
        if (state.type->isView() ||
            state.type->isGeneric ||
            !heapStable.count(state.type->name)) {
            return;
        }
        const std::string elementKey =
            element->backendBindingKey.empty()
                ? state.backendBindingKey.str()
                : element->backendBindingKey;
        bool elementGuarded = false;
        for (const BorrowToken& token :
             state.activeBorrows) {
            if (token.carrierBindingKey == elementKey &&
                token.rootBindingIdentity ==
                    state.bindingIdentity) {
                continue;
            }
            if (token.viewKind != "ref" ||
                token.rootBindingIdentity !=
                    state.bindingIdentity ||
                token.carrierBindingKey.empty() ||
                token.carrierBindingKey == elementKey ||
                elementKeys.count(
                    token.carrierBindingKey) ||
                token.reservedPlace ||
                token.heldClaimGuard ||
                !captureSourceOk(token, state)) {
                return;
            }
            derived.push_back(token);
            elementGuarded = true;
        }
        if (elementGuarded) {
            guarded.push_back(element);
        }
    }
    if (derived.empty()) {
        return;
    }
    // The capture source view itself (`s` in
    // `val s = text.as_str()`) may still be used after
    // the element moves: it needs the same retargeted
    // guard, or dropping the adopter while `s` is live
    // would free the buffer `s` points into.
    {
        std::vector<BorrowToken> sourceGuards;
        for (const BorrowToken& token : derived) {
            if (token.captureSourceBindingIdentity
                    .empty()) {
                continue;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                        token
                            .captureSourceBindingIdentity ||
                    state.backendBindingKey.empty() ||
                    state.backendBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool present = false;
                for (const BorrowToken& existing :
                     derived) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                for (const BorrowToken& existing :
                     sourceGuards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                if (!present) {
                    BorrowToken clone = token;
                    clone.borrowId = nextBorrowId++;
                    clone.carrierBindingKey =
                        state.backendBindingKey;
                    sourceGuards.push_back(
                        std::move(clone));
                }
            }
        }
        derived.insert(derived.end(),
                       sourceGuards.begin(),
                       sourceGuards.end());
    }
    // A target that shadows the carrier binding
    // (`val f = Some(m)`) would hide the carrier the
    // retargeted guard names; keep the conflict there.
    for (const BorrowToken& token : derived) {
        for (const auto& [name, state] : varStates) {
            if (state.backendBindingKey ==
                    token.carrierBindingKey &&
                name == targetName) {
                return;
            }
        }
    }
    // The receiving binding must outlive every derived
    // result and every successor the result already
    // escaped into (a container holding a guard clone),
    // or sit in a narrower scope only outside a loop:
    // exitScope then rejects a carrier still used after
    // the target drops, which is exactly the dangerous
    // narrower-scope form, while a carrier whose last
    // use is inside the scope stays exact.
    const auto depthOfKey =
        [&](const std::string& key) -> std::optional<size_t> {
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey == key) {
                if (state.isParameter) {
                    return std::nullopt;
                }
                const auto position =
                    findBindingPosition(state.bindingIdentity);
                if (position.has_value()) {
                    return position->first;
                }
                return std::nullopt;
            }
        }
        return std::nullopt;
    };
    for (const BorrowToken& token : derived) {
        const auto carrierDepth =
            depthOfKey(token.carrierBindingKey);
        if (!carrierDepth.has_value() ||
            (targetDepth > *carrierDepth &&
             loopDepth > 0)) {
            return;
        }
        // Guard clones of the derived result (its capture
        // tokens cloned onto a successor container) name
        // the result's capture tokens as ancestors; the
        // successor must not outlive the target either,
        // under the same narrower-scope rule.
        std::unordered_set<size_t> captureIds;
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (active.carrierBindingKey ==
                    token.carrierBindingKey) {
                    captureIds.insert(active.borrowId);
                }
            }
        }
        for (const auto& [ownerName, ownerState] : varStates) {
            (void)ownerName;
            for (const BorrowToken& active :
                 ownerState.activeBorrows) {
                if (active.carrierBindingKey.empty() ||
                    active.carrierBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool cloneOfResult = false;
                for (const size_t ancestor :
                     active.reborrowAncestorIds) {
                    cloneOfResult = cloneOfResult ||
                        captureIds.count(ancestor) != 0;
                }
                if (!cloneOfResult) {
                    continue;
                }
                const auto successorDepth =
                    depthOfKey(active.carrierBindingKey);
                if (successorDepth.has_value() &&
                    targetDepth > *successorDepth &&
                    loopDepth > 0) {
                    return;
                }
            }
        }
    }
    for (IdentExpr* element : guarded) {
        aggregateTransferIdents.insert(element);
    }
    for (const BorrowToken& token : derived) {
        pendingPlainMakerTransfers.push_back(
            {token, targetName});
    }
}

// Bound-result store calls nested in a keeping
// aggregate grammar: the call itself, a shape/tuple/
// array/Map/Set literal element or field, a
// one-payload wrapper constructor argument
// (`Some(...)`, `Ok(...)`, `Anchor.new(...)`), or
// the tail value of an `if`/`pick` branch
// (`val old = if c { bags.replace(...) } else
// { ... }`): the handed-back element moves
// straight from the branch tail into the keeping
// place, exactly as the direct form does, and no
// statement after the tail can consume it first.
// A bound extraction kept intact (`val gone =
// table.remove(ref key)`) and a proven helper
// bound-result store or extraction (`val r =
// stash_try(bag, ref mut bags)`, `val gone =
// take_pop(ref mut bags)`) are the same keeping
// shape (integrasi60 residual); a helper call's
// arguments are not walked, because a bound store
// nested in its value argument keeps its element
// in the helper's target, which the helper marking
// registers itself. A consuming call, projection,
// closure, condition, scrutinee, or non-tail
// branch statement between the store and the
// keeping place drops or hides the handed-back
// element, so the walk stops there and that form
// keeps the move conflict.
void OwnershipChecker::collectBoundStoreCalls(
    Expr* expr, std::vector<const Expr*>& calls) {
    if (!expr) {
        return;
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        const auto method = resolveMethodSignature(
            call->callee.get());
        if (method.has_value() && method->isBuiltin &&
            (method->name == "try_push" ||
             method->name == "insert" ||
             method->name == "replace" ||
             (method->name == "pop" &&
              (method->receiverType.name == "Vec" ||
               method->receiverType.name == "Queue")) ||
             (method->name == "remove" &&
              method->receiverType.name == "Map"))) {
            calls.push_back(call);
            for (auto& arg : call->args) {
                collectBoundStoreCalls(arg.get(),
                                       calls);
            }
            return;
        }
        if (helperCallHandsBack(call)) {
            calls.push_back(call);
            return;
        }
        bool wrapper = false;
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get())) {
            wrapper =
                !ident->name.empty() &&
                ident->name.front() >= 'A' &&
                ident->name.front() <= 'Z';
        } else if (const auto* member =
                       dynamic_cast<const MemberExpr*>(
                           call->callee.get())) {
            wrapper = member->member == "new";
        }
        if (wrapper) {
            for (auto& arg : call->args) {
                collectBoundStoreCalls(arg.get(),
                                       calls);
            }
        }
        return;
    }
    if (auto* shape =
            dynamic_cast<ShapeInitExpr*>(expr)) {
        for (auto& field : shape->fields) {
            collectBoundStoreCalls(
                field.value.get(), calls);
        }
        return;
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        for (auto& element : tuple->elements) {
            collectBoundStoreCalls(element.get(),
                                   calls);
        }
        return;
    }
    if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
        for (auto& element : array->elements) {
            collectBoundStoreCalls(element.get(),
                                   calls);
        }
        return;
    }
    const auto collectBranchTail =
        [this, &calls](const BlockStmt* block) {
            if (!block || block->statements.empty()) {
                return;
            }
            if (auto* tail = dynamic_cast<ExprStmt*>(
                    block->statements.back().get())) {
                collectBoundStoreCalls(tail->expr.get(),
                                       calls);
            }
        };
    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        collectBranchTail(ifExpr->thenBlock.get());
        collectBranchTail(ifExpr->elseBlock.get());
        return;
    }
    if (auto* pickExpr =
            dynamic_cast<PickExpr*>(expr)) {
        for (auto& branch : pickExpr->branches) {
            collectBranchTail(branch.body.get());
        }
        return;
    }
}

std::vector<const Expr*>
OwnershipChecker::registerBoundStoreTargets(
    Expr* value, const std::string& targetName) {
    std::vector<const Expr*> calls;
    collectBoundStoreCalls(value, calls);
    std::vector<const Expr*> registered;
    for (const Expr* call : calls) {
        // The outermost keeping context wins: a store
        // nested in another keeping store's value
        // argument (`val old = bags.replace(1,
        // bags.replace(0, ...))`) is already
        // registered against the keeping place when
        // the outer store's argument registration
        // would retarget it to the container, and
        // applying its pending guard transfer there
        // consumed it before the keeping place ever
        // took the guard -- popping the keeping place
        // before the carrier's last use then passed
        // (integrasi56 audit). Only newly registered
        // calls are returned, so the inner context
        // neither applies nor unregisters a target it
        // did not create.
        if (boundStoreTargets.emplace(call, targetName)
                .second) {
            registered.push_back(call);
        }
    }
    return registered;
}

void OwnershipChecker::unregisterBoundStoreTargets(
    const std::vector<const Expr*>& calls,
    const std::string& targetName) {
    for (const Expr* call : calls) {
        const auto found = boundStoreTargets.find(call);
        if (found != boundStoreTargets.end() &&
            found->second == targetName) {
            boundStoreTargets.erase(found);
        }
    }
}

void OwnershipChecker::markStoredSiblingTransfer(
    CallExpr* call, Expr* arg) {
    if (!call || !arg) {
        return;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    if (!methodSignature.has_value() ||
        !methodSignature->isBuiltin ||
        (methodSignature->name != "push" &&
         methodSignature->name != "try_push" &&
         methodSignature->name != "alloc" &&
         methodSignature->name != "insert" &&
         methodSignature->name != "replace")) {
        return;
    }
    // Stores that keep the element until the container
    // itself is mutated or dropped: growth `push`
    // (Vec/Queue) and `alloc` (Arena/Pool) outright.
    // `try_push` keeps it in the container or hands it
    // back in the result, and `Map.insert` /
    // `Vec.replace` / `Array.replace` keep it in the
    // container and hand the replaced old element out
    // in the result, so those qualify only when a
    // keeping context holds that result
    // (boundStoreTargets: a direct, aggregate, or
    // branch-tail bind/assign, a place assign, or a
    // keeping store argument) and the guard can
    // retarget to both
    // places: the carrier may borrow the stored
    // element's environment or the old element's, so
    // consuming either place before its last use
    // conflicts.
    // `try_alloc` can drop the element on failure and
    // `Set.insert` drops the incoming element on a
    // duplicate, so those keep the move conflict, as
    // does the key argument of `Map.insert` (a
    // duplicate key drops the incoming key): only the
    // value argument (index 1) of insert/replace is a
    // stored sibling.
    const bool boundResult =
        methodSignature->name == "try_push" ||
        methodSignature->name == "insert" ||
        methodSignature->name == "replace";
    const auto boundTarget =
        boundStoreTargets.find(call);
    const bool keepingResult =
        boundTarget != boundStoreTargets.end();
    const std::string boundTargetName =
        keepingResult ? boundTarget->second
                      : std::string{};
    if (boundResult && keepingResult &&
        boundTargetName != "_") {
        ownershipResult.keepingExtractionCalls.insert(
            call);
    }
    if ((methodSignature->name == "insert" ||
         methodSignature->name == "replace") &&
        (call->args.size() != 2 ||
         call->args[1].get() != arg)) {
        return;
    }
    const std::string receiverName =
        methodSignature->receiverType.name;
    const bool storingReceiver =
        ((methodSignature->name == "push" ||
          methodSignature->name == "try_push") &&
         (receiverName == "Vec" ||
          receiverName == "Queue")) ||
        (methodSignature->name == "alloc" &&
         (receiverName == "Arena" ||
          receiverName == "Pool")) ||
        (methodSignature->name == "insert" &&
         receiverName == "Map") ||
        (methodSignature->name == "replace" &&
         (receiverName == "Vec" ||
          receiverName == "Array"));
    if (!storingReceiver) {
        return;
    }
    const auto* member =
        dynamic_cast<const MemberExpr*>(call->callee.get());
    if (!member) {
        return;
    }
    const Expr* root = member->object.get();
    while (root) {
        if (const auto* innerMember =
                dynamic_cast<const MemberExpr*>(root)) {
            root = innerMember->object.get();
        } else if (const auto* innerIndex =
                       dynamic_cast<const IndexExpr*>(
                           root)) {
            root = innerIndex->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           root)) {
            root = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* rootIdent =
        dynamic_cast<const IdentExpr*>(root);
    if (!rootIdent) {
        return;
    }
    // A second bound-result store into a container an
    // earlier sibling store already froze
    // (`val old1 = bags.replace(0, Bag { fs: vec[m] })`
    // then `val old2 = bags.replace(1, Bag { fs:
    // vec[m2] })`, the branch-tail and two-store
    // aggregate forms alike) keeps every frozen
    // element reachable exactly as the first store
    // did: the element this store hands back lands
    // in the keeping place the bound result names,
    // and the element it stores stays in the
    // container under the guard already there. The
    // receiver borrow is therefore exempt from the
    // earlier guards (node-scoped to this receiver,
    // so an argument that mutates the container
    // first still conflicts), and each earlier guard
    // also retargets to the keeping place, so
    // consuming the handed-back element before the
    // earlier carrier's last use conflicts whether
    // or not it is the frozen element (the index or
    // key is not tracked). A discard binding is not
    // a keeping context for this clone either:
    // `val _ = bags2.replace(0, ...)` after a nested
    // store froze `bags2` drops the handed-back
    // element at the end of the statement, so the
    // receiver keeps the ordinary conflict with the
    // earlier guards instead of the exemption
    // (integrasi58 audit: the discard overwrite of
    // every intermediate container passed check
    // where popping it already conflicted; the
    // first-store discard stays exact because no
    // earlier guard is cloned). `try_push` hands the
    // incoming element back and drops nothing stored,
    // so growth exemption already covers it and no
    // earlier guard clones to its result.
    if (boundResult &&
        methodSignature->name != "try_push" &&
        keepingResult && boundTargetName != "_") {
        std::vector<BorrowToken> earlierGuards;
        std::vector<size_t> exemptIds;
        const auto receiverPlace =
            placeRootAndPath(member->object.get());
        collectStoredGuardExemptions(
            rootIdent->name, earlierGuards, exemptIds,
            receiverPlace.has_value()
                ? receiverPlace->second
                : std::vector<std::string>{});
        for (const size_t guardId : exemptIds) {
            siblingStoreGuardExemptions.insert(
                {member->object.get(), guardId});
        }
        if (!earlierGuards.empty() &&
            !boundResultOldHarmlessCalls.count(call)) {
            pendingBoundStoreTransfers.push_back(
                {call, earlierGuards, boundTargetName});
        }
    }
    if (boundResult &&
        methodSignature->name == "try_push" &&
        !keepingResult) {
        // A consuming call drops the handed-back
        // element exactly as a discard binding does
        // (`drop_maybe(makers.try_push(m))`): the
        // guarded element keeps the ordinary move
        // conflict, exactly one CAT0202. The store
        // still decides the provenance alias, so the
        // exemption entry is recorded without
        // retargeting the guard -- the pair check
        // must not re-report the same drop at the
        // receiver, and a consuming store after the
        // carrier's last call stays exact through the
        // no-guard exemption (integrasi60 residual;
        // the consuming form reported two CAT0202).
        std::vector<Expr*> guardedElements;
        if (collectGuardedElements(arg,
                                   guardedElements)) {
            const auto containerIt =
                varStates.find(rootIdent->name);
            for (Expr* element : guardedElements) {
                const auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        element);
                if (!ident ||
                    containerIt == varStates.end()) {
                    continue;
                }
                const auto elementIt =
                    varStates.find(ident->name);
                if (elementIt != varStates.end() &&
                    !elementIt->second
                         .bindingIdentity.empty() &&
                    !containerIt->second
                         .bindingIdentity.empty()) {
                    storedSiblingExemptions.insert(
                        {call,
                         elementIt->second
                             .bindingIdentity,
                         containerIt->second
                             .bindingIdentity});
                }
            }
        }
        recordNoGuardStoreExemptions(call, arg,
                                     rootIdent, false);
        return;
    }
    // The stored value is the guarded sibling itself
    // (`makers.push(m)`) or an aggregate literal
    // wrapping it (`bags.push(Bag { fs: vec[m] })`,
    // `arena.alloc(BagMap { fs: map { 1: m } })`):
    // every guarded element the literal moves
    // retargets its guard to the container exactly
    // as the plain form and the assign form do
    // (integrasi52 audit; the nested form rejected
    // CAT0202 where the direct binding literal and
    // the plain store were exact). A value shape
    // outside the aggregate grammar keeps the
    // ordinary move conflict.
    std::vector<Expr*> guardedElements;
    if (!collectGuardedElements(arg, guardedElements)) {
        return;
    }
    for (Expr* element : guardedElements) {
        // A consuming insert/replace (no keeping
        // context) always stores the incoming
        // element and hands the old one to the
        // consuming call: the incoming guard
        // retargets to the container alone, and an
        // earlier guard on the container keeps the
        // ordinary extracting conflict at the
        // receiver, exactly as the discard form
        // (integrasi60 residual).
        const auto receiverPlace =
            placeRootAndPath(member->object.get());
        retargetSiblingGuards(
            element, rootIdent, boundResult, call,
            nullptr,
            boundResult && keepingResult &&
                    !boundResultOldHarmlessCalls.count(
                        call)
                ? boundTargetName
                : std::string{},
            receiverPlace.has_value()
                ? receiverPlace->second
                : std::vector<std::string>{});
    }
    // A maker whose carrier's last use already passed
    // has no live guard to retarget; the proven
    // keeping store still decides its provenance
    // alias exactly (integrasi59 residual).
    recordNoGuardStoreExemptions(
        call, arg, rootIdent,
        !boundResult ||
            (keepingResult &&
             boundTargetName != "_") ||
            ((methodSignature->name == "insert" ||
              methodSignature->name == "replace") &&
             !keepingResult));
    if (boundResult &&
        methodSignature->name == "try_push" &&
        keepingResult && boundTargetName == "_") {
        // A discard binding is not a keeping place for
        // `try_push` (integrasi59 residual, beside the
        // integrasi58 discard audit): unlike
        // `insert`/`replace`, which always store the
        // incoming element and hand the old one to the
        // discard, `try_push` may hand the incoming
        // element itself back, and the discard drops
        // it at the end of the statement -- before a
        // still-live carrier's last call, which then
        // reads the freed environment. The guarded
        // element keeps the ordinary move conflict
        // (exactly one CAT0202; the retargeted guard
        // and its exemption entry stay, so the
        // provenance pair check does not re-report
        // it). A discard after the carrier's last call
        // stays exact through the no-guard exemption
        // above.
        for (Expr* element : guardedElements) {
            aggregateTransferIdents.erase(element);
        }
    }
}

bool OwnershipChecker::retargetSiblingGuards(
    Expr* arg, const IdentExpr* rootIdent,
    bool boundResult, const Expr* storeCall,
    const void* exemptNode,
    const std::string& boundTargetName,
    const std::vector<std::string>& targetPath) {
    const auto* ident = dynamic_cast<const IdentExpr*>(arg);
    if (!ident || !rootIdent ||
        rootIdent->name == ident->name) {
        return false;
    }
    const auto argIt = varStates.find(ident->name);
    if (argIt == varStates.end() ||
        argIt->second.activeBorrows.empty()) {
        return false;
    }
    const TrackedVar& element = argIt->second;
    // The move itself must not stale a captured view:
    // only a heap-stable element (closure environment,
    // Anchor cell, String/Vec/Queue/Map/Set/Arena
    // buffer) keeps every address a carrier may hold
    // when its header copies into the container. An
    // inline shape/tuple/Pool element moves its fields
    // with it, so it keeps the ordinary conflict.
    static const std::unordered_set<std::string>
        heapStable = {"Fn",    "Anchor", "String", "Vec",
                      "Queue", "Map",    "Set",    "Arena"};
    if (element.type->isView() ||
        element.type->isGeneric ||
        !heapStable.count(element.type->name)) {
        return false;
    }
    const std::string elementKey =
        ident->backendBindingKey.empty()
            ? element.backendBindingKey.str()
            : ident->backendBindingKey;
    // Every live borrow of the element must be a shared
    // guard a named carrier holds on the element itself:
    // a `ref mut` view, a reserved place, or an
    // extracted aggregate copy keeps the conflict. A
    // capture whose source is a view binding of the
    // element itself (`val s = text.as_str()`, `f`
    // captures `s`, then `texts.push(text)`) qualifies:
    // the view bits point into the heap-stable buffer
    // the store moves without changing its address, and
    // the retargeted guard freezes the container.
    const auto captureSourceOk =
        [&](const BorrowToken& token) {
            if (token.captureSourceBindingIdentity
                    .empty() ||
                token.captureSourceBindingIdentity ==
                    element.bindingIdentity) {
                return true;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                    token.captureSourceBindingIdentity) {
                    continue;
                }
                // The source's lexical borrow may already
                // be released at its last use (`val s =
                // text.as_str()` captured by the sibling,
                // then the element moves): the token
                // root is the heap-stable element itself
                // and the guard retargets to the adopter,
                // so dropping the source view/copy handle
                // cannot free storage the element still
                // holds in the adopter.
                return (state.lexicalBorrow.has_value() &&
                        state.lexicalBorrow
                                ->rootBindingIdentity ==
                            element.bindingIdentity) ||
                    state.type->isView() ||
                    isBorrowCarrierType(state.type) ||
                    typeContainsFnDeep(state.type);
            }
            // Source binding already gone (scope exited
            // after its last use): same argument.
            return true;
        };
    std::vector<BorrowToken> guards;
    for (const BorrowToken& token : element.activeBorrows) {
        if (token.viewKind != "ref" ||
            token.carrierBindingKey.empty() ||
            token.carrierBindingKey == elementKey ||
            token.rootBindingIdentity !=
                element.bindingIdentity ||
            token.reservedPlace || token.heldClaimGuard ||
            !captureSourceOk(token)) {
            return false;
        }
        guards.push_back(token);
    }
    if (guards.empty()) {
        return false;
    }
    // Same capture-source guard as the wrap form: the
    // source view may outlive the store, so it guards
    // the container too.
    {
        std::vector<BorrowToken> sourceGuards;
        for (const BorrowToken& token : guards) {
            if (token.captureSourceBindingIdentity
                    .empty()) {
                continue;
            }
            for (const auto& [name, state] : varStates) {
                (void)name;
                if (state.bindingIdentity !=
                        token
                            .captureSourceBindingIdentity ||
                    state.backendBindingKey.empty() ||
                    state.backendBindingKey ==
                        token.carrierBindingKey) {
                    continue;
                }
                bool present = false;
                for (const BorrowToken& existing :
                     guards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                for (const BorrowToken& existing :
                     sourceGuards) {
                    present = present ||
                        existing.carrierBindingKey ==
                            state.backendBindingKey;
                }
                if (!present) {
                    BorrowToken clone = token;
                    clone.borrowId = nextBorrowId++;
                    clone.carrierBindingKey =
                        state.backendBindingKey;
                    sourceGuards.push_back(
                        std::move(clone));
                }
            }
        }
        guards.insert(guards.end(),
                      sourceGuards.begin(),
                      sourceGuards.end());
    }
    // The container must be a proven local place (an
    // owned binding, or a `ref mut` alias resolving to
    // local roots) or a direct parameter place
    // (`makers.push(m)` with `makers: ref mut Vec[...]`
    // a parameter, or a field of one): the element then
    // lives in the caller's container, which this frame
    // can only reach through the parameter, so the
    // retargeted guard freezes every mutation of it
    // here except growth. That is exact only while the
    // carrier itself provably does not escape this
    // frame -- a returned or stored-out carrier could
    // be called after the caller drops the element --
    // so an escaping or closure-mentioned carrier keeps
    // the conflict for a parameter container. A static
    // or unknown container may drop the element where
    // the carrier cannot be guarded at all.
    // The guard names the container place inside
    // the ultimate root (`shelf.bags`, not just
    // `shelf`), so mutating a disjoint field stays
    // exact and an emptying extraction from that
    // field erases exactly this guard, never a
    // sibling field's (integrasi62 residual).
    std::vector<std::tuple<std::string, std::string,
                           std::vector<std::string>>>
        targets;
    for (const auto& [key, name, placePath] :
         successorUltimatePlaces(rootIdent)) {
        const auto parsed =
            parseHarmlessPlacePath(placePath);
        std::vector<std::string> guardPath =
            parsed.has_value() ? *parsed
                               : std::vector<
                                     std::string>{};
        if (parsed.has_value()) {
            guardPath.insert(guardPath.end(),
                             targetPath.begin(),
                             targetPath.end());
        }
        const auto target =
            std::tuple{key, name, guardPath};
        if (std::find(targets.begin(), targets.end(),
                      target) == targets.end()) {
            targets.push_back(target);
        }
    }
    bool parameterContainer = false;
    if (targets.empty()) {
        const auto rootIt = varStates.find(rootIdent->name);
        // A parameter state carries no backend binding
        // key; the name plus bindingIdentity below are
        // the identity the guard retargets to.
        if (rootIt == varStates.end() ||
            !rootIt->second.isParameter) {
            return false;
        }
        parameterContainer = true;
        targets.push_back(
            {rootIt->second.backendBindingKey.str(),
             rootIdent->name, targetPath});
        for (const BorrowToken& guard : guards) {
            for (const auto& [name, state] : varStates) {
                if (state.backendBindingKey !=
                    guard.carrierBindingKey) {
                    continue;
                }
                const auto infoIt =
                    carrierNameInfo.find(name);
                if (infoIt != carrierNameInfo.end() &&
                    (infoIt->second.escaping ||
                     infoIt->second.closureMentioned)) {
                    return false;
                }
            }
        }
    }
    // The container must drop no earlier than the
    // carrier's scope, or sit in an inner scope only
    // outside a loop: exitScope then rejects a carrier
    // still used after the inner container drops, which
    // is exactly the dangerous inner-scope form, while
    // a carrier whose last use is inside the scope
    // stays exact. A carrier already stored in this
    // same container fits by construction, and a
    // parameter container drops in the caller's frame
    // under the non-escaping carrier rule above.
    for (const BorrowToken& guard : guards) {
        std::optional<size_t> carrierDepth;
        for (const auto& [name, state] : varStates) {
            (void)name;
            if (state.backendBindingKey ==
                guard.carrierBindingKey) {
                if (const auto position =
                        findBindingPosition(
                            state.bindingIdentity)) {
                    carrierDepth = position->first;
                }
                break;
            }
        }
        for (const auto& [targetKey, targetName,
                          targetGuardPath] : targets) {
            if (guard.carrierBindingKey == targetKey ||
                parameterContainer) {
                continue;
            }
            const auto targetIt = varStates.find(targetName);
            if (targetIt == varStates.end() ||
                targetIt->second.isParameter) {
                return false;
            }
            const auto targetPosition = findBindingPosition(
                targetIt->second.bindingIdentity);
            if (!targetPosition.has_value() ||
                (carrierDepth.has_value() &&
                 targetPosition->first > *carrierDepth &&
                 loopDepth > 0) ||
                (!carrierDepth.has_value() &&
                 loopDepth > 0)) {
                return false;
            }
        }
    }
    // Retarget every guard root to the container
    // binding(s): from here the container is the owner
    // the carrier freezes. The element binding's own
    // token list clears with its move below.
    for (const auto& [targetKey, targetName,
                          targetGuardPath] : targets) {
        (void)targetKey;
        const auto targetIt = varStates.find(targetName);
        if (targetIt == varStates.end()) {
            continue;
        }
        for (const BorrowToken& guard : guards) {
            BorrowToken retargeted = guard;
            retargeted.rootName = targetName;
            retargeted.rootBindingIdentity =
                targetIt->second.bindingIdentity;
            retargeted.accessPath = targetGuardPath;
            retargeted.storedElementGuard = true;
            retargeted.borrowId = nextBorrowId++;
            retargeted.reborrowAncestorIds.push_back(
                guard.borrowId);
            const BorrowToken* presentToken = nullptr;
            for (const BorrowToken& active :
                 targetIt->second.activeBorrows) {
                if (active.storedElementGuard &&
                    active.carrierBindingKey ==
                        retargeted.carrierBindingKey &&
                    active.rootBindingIdentity ==
                        retargeted.rootBindingIdentity &&
                    active.accessPath ==
                        retargeted.accessPath) {
                    presentToken = &active;
                }
            }
            if (boundResult) {
                // The deferred receiver borrow of this
                // very store must not conflict with the
                // guard it just retargeted to the
                // container (see boundStoreGuardExemptIds).
                boundStoreGuardExemptIds.insert(
                    presentToken ? presentToken->borrowId
                                 : retargeted.borrowId);
            }
            if (exemptNode) {
                // The assign/helper store itself must
                // not conflict with the guard it just
                // retargeted (see
                // siblingStoreGuardExemptions).
                siblingStoreGuardExemptions.insert(
                    {exemptNode,
                     presentToken
                         ? presentToken->borrowId
                         : retargeted.borrowId});
            }
            if (!presentToken) {
                targetIt->second.activeBorrows.push_back(
                    std::move(retargeted));
            }
        }
    }
    aggregateTransferIdents.insert(arg);
    if (storeCall) {
        for (const auto& [targetKey, targetName,
                          targetGuardPath] : targets) {
            (void)targetKey;
            (void)targetGuardPath;
            const auto targetIt =
                varStates.find(targetName);
            if (targetIt != varStates.end()) {
                storedSiblingExemptions.insert(
                    {storeCall, element.bindingIdentity,
                     targetIt->second.bindingIdentity});
            }
        }
    }
    if (boundResult && !boundTargetName.empty()) {
        // The element may instead land in the bound
        // result (`try_push` failure), or the replaced
        // old element lands there (`insert`/`replace`):
        // the same guard retargets there too once that
        // binding exists, so consuming the handed-back
        // element before the carrier's last use
        // conflicts exactly as dropping the container
        // would.
        pendingBoundStoreTransfers.push_back(
            {storeCall, guards, boundTargetName});
    }
    return true;
}

} // namespace claw::frontend
