#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

namespace claw::frontend {

using namespace ownership_detail;

bool OwnershipChecker::collectGuardedElements(
    Expr* value, std::vector<Expr*>& guardedElementsOut) {
    bool valueShapeOk = true;
    const std::function<void(Expr*)> collectValue =
        [&](Expr* node) {
            if (!node || !valueShapeOk) {
                return;
            }
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(node)) {
                const auto elementIt =
                    varStates.find(ident->name);
                if (elementIt != varStates.end() &&
                    !elementIt->second.activeBorrows
                         .empty()) {
                    guardedElementsOut.push_back(node);
                }
                return;
            }
            if (auto* array =
                    dynamic_cast<ArrayExpr*>(node)) {
                const size_t guardedBefore =
                    guardedElementsOut.size();
                for (size_t i = 0;
                     i < array->elements.size(); ++i) {
                    if (array->isMap && i % 2 == 0) {
                        // A map key is not a stored
                        // sibling; it only must not call
                        // user code while the guard
                        // retargets.
                        if (harmlessExprMayCall(
                                array->elements[i]
                                    .get())) {
                            valueShapeOk = false;
                        }
                        continue;
                    }
                    collectValue(
                        array->elements[i].get());
                }
                // A Map/Set literal drops a duplicate
                // entry at construction: wrapping the
                // guarded sibling in one whose keys are
                // not proven distinct literals could
                // drop the sibling itself before the
                // store lands (the wrap-literal rule
                // markPlainMakerTransfer already
                // applies to binding targets).
                if ((array->isMap || array->isSet) &&
                    guardedElementsOut.size() >
                        guardedBefore) {
                    const size_t stride =
                        array->isMap ? 2 : 1;
                    if (array->elements.size() > stride) {
                        std::set<std::string> seen;
                        for (size_t i = 0;
                             i < array->elements.size();
                             i += stride) {
                            const Expr* key =
                                array->elements[i].get();
                            std::string spelling;
                            if (const auto* boolean =
                                    dynamic_cast<
                                        const BoolExpr*>(
                                        key)) {
                                spelling =
                                    boolean->value
                                        ? "b:1"
                                        : "b:0";
                            } else if (
                                const auto* text =
                                    dynamic_cast<
                                        const StringExpr*>(
                                        key)) {
                                spelling =
                                    "s:" + text->value;
                            } else if (
                                const auto* ch =
                                    dynamic_cast<
                                        const CharExpr*>(
                                        key)) {
                                spelling =
                                    "c:" +
                                    std::to_string(
                                        ch->value);
                            } else {
                                const IntExpr* integer =
                                    dynamic_cast<
                                        const IntExpr*>(
                                        key);
                                std::string sign;
                                if (const auto* unary =
                                        dynamic_cast<
                                            const UnaryExpr*>(
                                            key);
                                    unary &&
                                    unary->op == "-") {
                                    integer = dynamic_cast<
                                        const IntExpr*>(
                                        unary->operand
                                            .get());
                                    sign = "-";
                                }
                                if (integer &&
                                    !integer->value
                                         .empty() &&
                                    std::all_of(
                                        integer->value
                                            .begin(),
                                        integer->value
                                            .end(),
                                        [](char c) {
                                            return c >=
                                                       '0' &&
                                                c <= '9';
                                        }) &&
                                    !(integer->value
                                              .size() >
                                          1 &&
                                      integer->value
                                              .front() ==
                                          '0')) {
                                    spelling = "i:" + sign +
                                               integer
                                                   ->value;
                                }
                            }
                            if (spelling.empty() ||
                                !seen.insert(spelling)
                                     .second) {
                                valueShapeOk = false;
                                break;
                            }
                        }
                    }
                }
                return;
            }
            if (auto* shape =
                    dynamic_cast<ShapeInitExpr*>(node)) {
                for (auto& field : shape->fields) {
                    collectValue(field.value.get());
                }
                return;
            }
            if (auto* tuple =
                    dynamic_cast<TupleExpr*>(node)) {
                for (auto& element : tuple->elements) {
                    collectValue(element.get());
                }
                return;
            }
            if (auto* call =
                    dynamic_cast<CallExpr*>(node)) {
                // A bound-result store whose result the
                // keeping place holds is a leaf: the
                // store mechanism retargets the element
                // it stores to its container and the
                // keeping place, so only the guarded
                // elements the other branches keep in
                // the handed-back value itself collect
                // here (integrasi56 residual).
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
                const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        call->callee.get());
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        call->callee.get());
                const bool wrapperCall =
                    call->args.size() == 1 &&
                    ((calleeIdent &&
                      (calleeIdent->name == "Some" ||
                       calleeIdent->name == "Ok" ||
                       calleeIdent->name == "Err")) ||
                     (member && member->member == "new" &&
                      typeOfExpr(node).name ==
                          "Anchor"));
                if (wrapperCall) {
                    collectValue(call->args.front().get());
                    return;
                }
                valueShapeOk = false;
                return;
            }
            // An `if`/`pick` branch tail value moves
            // straight into the keeping place, exactly
            // as the direct aggregate literal does; the
            // condition, the scrutinee, and non-tail
            // branch statements stay outside the
            // grammar, and a branch without a tail
            // value leaves it.
            const auto collectBranchTail =
                [&](const BlockStmt* block) {
                    if (!block ||
                        block->statements.empty()) {
                        valueShapeOk = false;
                        return;
                    }
                    if (auto* tail =
                            dynamic_cast<ExprStmt*>(
                                block->statements.back()
                                    .get())) {
                        collectValue(tail->expr.get());
                    } else {
                        valueShapeOk = false;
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
                    valueShapeOk = false;
                    return;
                }
                for (auto& branch :
                     pickExpr->branches) {
                    collectBranchTail(
                        branch.body.get());
                }
                return;
            }
            if (const auto* closure =
                    dynamic_cast<const ClosureExpr*>(
                        node)) {
                // A move-capture maker literal leaf
                // (`makers.push(move || make_show(
                // ref text))`, integrasi61 residual)
                // moves its captures into the
                // container with its environment,
                // exactly as the bound maker does; the
                // keeping-store exemption records its
                // capture owners. A borrow-capture
                // literal never stores (CAT0114), so
                // it stays outside the grammar.
                if (!closure->captures.empty() &&
                    !closure->isMove) {
                    valueShapeOk = false;
                }
                return;
            }
            if (dynamic_cast<const BoolExpr*>(node) ||
                dynamic_cast<const IntExpr*>(node) ||
                dynamic_cast<const FloatExpr*>(node) ||
                dynamic_cast<const CharExpr*>(node) ||
                dynamic_cast<const StringExpr*>(node)) {
                return;
            }
            valueShapeOk = false;
        };
    collectValue(value);
    return valueShapeOk;
}

bool OwnershipChecker::markAssignSiblingTransfer(
    AssignStmt* assign) {
    if (assign) {
        // A re-marked assign (loop second pass) must
        // re-prove the harmless place; drop any proof
        // an earlier pass recorded for this node.
        harmlessAssignPreexistingGuards.erase(assign);
    }
    if (!assign || assign->op != "=" || !assign->value ||
        !assign->target) {
        return false;
    }
    // The stored value is the guarded sibling itself
    // (`makers[0] = m`) or an aggregate literal wrapping
    // it (`makers[0] = vec[m]`, `g = vec[m]` through a
    // slot carrier, `outer.bag = Bag { f: m }`,
    // `makers[0] = Some(m)`): the old value at the
    // place must be wholly known harmless, and every
    // guarded element the literal moves retargets its
    // guard to the container exactly as the plain form
    // does. A value shape outside that grammar (a call
    // result, a projection, a capturing closure leaf)
    // keeps the ordinary move conflict.
    std::vector<Expr*> guardedElements;
    if (!collectGuardedElements(assign->value.get(),
                                guardedElements)) {
        return false;
    }
    // A write-through carrier binding target (`g = m`
    // where `g` is the `try_get_mut`/`get_mut` payload)
    // names the element slot itself; its ultimate
    // place decides below exactly as a Span element
    // place does. The guard retargets to the ultimate
    // container, not to the payload binding that dies
    // at the end of the `pick` (integrasi47 residual).
    const bool identCarrierTarget =
        dynamic_cast<const IdentExpr*>(
            assign->target.get()) != nullptr;
    if (!identCarrierTarget &&
        !dynamic_cast<const MemberExpr*>(
            assign->target.get()) &&
        !dynamic_cast<const IndexExpr*>(
            assign->target.get())) {
        return false;
    }
    // Target place path and root binding.
    std::vector<std::string> path;
    const Expr* place = assign->target.get();
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            // A literal index names its exact element
            // place (`[1]`), so a second assign there
            // keeps the first element's guard; any
            // other index is the every-element place.
            if (const auto* literal =
                    dynamic_cast<const IntExpr*>(
                        index->index.get())) {
                path.insert(path.begin(),
                            "[" +
                                literal->value +
                                "]");
            } else {
                path.insert(path.begin(), "[]");
            }
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* rootIdent =
        dynamic_cast<const IdentExpr*>(place);
    if (!rootIdent) {
        return false;
    }
    const auto rootIt = varStates.find(rootIdent->name);
    if (rootIt == varStates.end()) {
        return false;
    }
    const auto harmlessAt =
        [&](const std::string& name,
            const std::vector<std::string>& fullPath) {
            const auto it = varStates.find(name);
            if (it == varStates.end() ||
                !it->second.knownHarmlessPlaces
                     .has_value()) {
                return false;
            }
            // A literal-index place matches its exact
            // proof or the every-element `[]` proof.
            for (const auto& place :
                 *it->second.knownHarmlessPlaces) {
                if (place.size() != fullPath.size()) {
                    continue;
                }
                bool matches = true;
                for (size_t i = 0; i < place.size();
                     ++i) {
                    if (place[i] != fullPath[i] &&
                        !(place[i] == "[]" &&
                          fullPath[i].size() > 2 &&
                          fullPath[i].front() == '[')) {
                        matches = false;
                        break;
                    }
                }
                if (matches) {
                    return true;
                }
            }
            return false;
        };
    // The old value at `fullPath` is wholly known
    // harmless for the shape of the new value: the
    // place itself is a known harmless element, or
    // every element/field/payload the new value's
    // shape names is. A container value needs the
    // every-element proof (dropping the old container
    // drops all of it, not only the index a literal
    // names); a shape value needs each field; a
    // wrapper value needs its payload place.
    const std::function<bool(
        const Expr*, const std::string&,
        const std::vector<std::string>&)>
        oldHarmless =
            [&](const Expr* node, const std::string& name,
                const std::vector<std::string>& fullPath)
            -> bool {
        if (harmlessAt(name, fullPath)) {
            return true;
        }
        // A branch value drops the same old place on
        // every path, so every branch tail must prove
        // it harmless; a bound-result store tail
        // proves it by its result type's shape, the
        // same decomposition the literal tail spells
        // out (integrasi56 residual).
        const auto branchTailHarmless =
            [&](const BlockStmt* block) {
                if (!block ||
                    block->statements.empty()) {
                    return false;
                }
                const auto* tail =
                    dynamic_cast<const ExprStmt*>(
                        block->statements.back().get());
                return tail &&
                    oldHarmless(tail->expr.get(), name,
                                fullPath);
            };
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(node)) {
            return branchTailHarmless(
                       ifExpr->thenBlock.get()) &&
                branchTailHarmless(
                    ifExpr->elseBlock.get());
        }
        if (const auto* pickExpr =
                dynamic_cast<const PickExpr*>(node)) {
            if (pickExpr->branches.empty()) {
                return false;
            }
            for (const auto& branch :
                 pickExpr->branches) {
                if (!branchTailHarmless(
                        branch.body.get())) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(node)) {
            (void)array;
            std::vector<std::string> elementPlace =
                fullPath;
            elementPlace.push_back("[]");
            return harmlessAt(name, elementPlace);
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const auto& field : shape->fields) {
                std::vector<std::string> fieldPlace =
                    fullPath;
                fieldPlace.push_back(field.name);
                if (!oldHarmless(field.value.get(), name,
                                 fieldPlace)) {
                    return false;
                }
            }
            return !shape->fields.empty();
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (size_t i = 0; i < tuple->elements.size();
                 ++i) {
                std::vector<std::string> elementPlace =
                    fullPath;
                elementPlace.push_back(std::to_string(i));
                if (!oldHarmless(
                        tuple->elements[i].get(), name,
                        elementPlace)) {
                    return false;
                }
            }
            return !tuple->elements.empty();
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            const auto method =
                resolveMethodSignature(
                    call->callee.get());
            if (method.has_value() &&
                method->isBuiltin &&
                (method->name == "try_push" ||
                 method->name == "insert" ||
                 method->name == "replace")) {
                // The handed-back result's type names
                // the subplaces dropping the old value
                // reaches, exactly as a literal of that
                // type would spell them.
                const std::function<bool(
                    const ResolvedType&,
                    const std::vector<std::string>&,
                    size_t)>
                    typeHarmless =
                        [&](const ResolvedType& type,
                            const std::vector<
                                std::string>& path,
                            size_t depth) -> bool {
                    if (harmlessAt(name, path)) {
                        return true;
                    }
                    if (depth >= 64) {
                        return false;
                    }
                    if (semantic) {
                        if (const ShapeInfo* shape =
                                semantic
                                    ->lookupShapeForType(
                                        type)) {
                            if (shape->fields.empty()) {
                                return false;
                            }
                            const auto bindings =
                                buildTypeBindings(
                                    shape->typeParams,
                                    type.params);
                            for (const auto&
                                     [fieldName,
                                      fieldType] :
                                 shape->fields) {
                                std::vector<std::string>
                                    fieldPlace = path;
                                fieldPlace.push_back(
                                    fieldName);
                                if (!typeHarmless(
                                        substituteType(
                                            fieldType,
                                            bindings),
                                        fieldPlace,
                                        depth + 1)) {
                                    return false;
                                }
                            }
                            return true;
                        }
                    }
                    if (type.name == "Tuple") {
                        if (type.params.empty()) {
                            return false;
                        }
                        for (size_t i = 0;
                             i < type.params.size();
                             ++i) {
                            std::vector<std::string>
                                elementPlace = path;
                            elementPlace.push_back(
                                std::to_string(i));
                            if (!typeHarmless(
                                    type.params[i],
                                    elementPlace,
                                    depth + 1)) {
                                return false;
                            }
                        }
                        return true;
                    }
                    static const std::unordered_set<
                        std::string>
                        payloadTypes = {
                            "Vec",   "Array", "Queue",
                            "Set",   "Arena", "Pool",
                            "Maybe", "Result", "Anchor"};
                    const bool mapType =
                        type.name == "Map";
                    if ((payloadTypes.count(type.name) &&
                         !type.params.empty()) ||
                        (mapType &&
                         type.params.size() >= 2)) {
                        std::vector<std::string>
                            payloadPlace = path;
                        payloadPlace.push_back("[]");
                        return typeHarmless(
                            type.params[mapType ? 1 : 0],
                            payloadPlace, depth + 1);
                    }
                    return false;
                };
                return typeHarmless(typeOfExpr(node),
                                    fullPath, 0);
            }
            // Only the wrapper shapes collectValue
            // admitted reach here.
            if (call->args.size() != 1) {
                return false;
            }
            std::vector<std::string> payloadPlace =
                fullPath;
            payloadPlace.push_back("[]");
            return oldHarmless(call->args.front().get(),
                               name, payloadPlace);
        }
        return false;
    };
    // Retarget every guarded element the value moves.
    // No guarded element (a harmless literal assign
    // into a known place) is exact by the exemption
    // alone; a guarded element whose guard shape does
    // not qualify keeps the move conflict.
    const auto retargetAll = [&]() {
        bool allRetargeted = true;
        for (Expr* element : guardedElements) {
            allRetargeted =
                retargetSiblingGuards(element, rootIdent,
                                      false, nullptr,
                                      assign, "", path) &&
                allRetargeted;
        }
        return allRetargeted;
    };
    if (identCarrierTarget &&
        rootIt->second.type->viewKind != "ref mut") {
        // A plain rebind of an owned/view binding is
        // not a slot store.
        return false;
    }
    if (!rootIt->second.type->isView() &&
        !isBorrowCarrierType(rootIt->second.type)) {
        // Direct place of an owned local (`makers[0]`,
        // `bag.f`): the old element must be known
        // harmless. A parameter root carries no known
        // places, so it keeps the conflict.
        if (oldHarmless(assign->value.get(),
                        rootIdent->name, path)) {
            // An earlier sibling store into a disjoint
            // known-harmless place froze this container
            // with its guard; replacing this place's
            // known literal drops nothing that guard
            // protects, so this assign is exempt from
            // that guard (a later change still
            // conflicts), whether or not the new value
            // itself carries a guard to retarget.
            auto& preexisting =
                harmlessAssignPreexistingGuards[assign];
            for (const BorrowToken& active :
                 rootIt->second.activeBorrows) {
                if (active.storedElementGuard) {
                    preexisting.insert(active.borrowId);
                }
                // The stored-element guard, and the
                // capture-guard clone tagged with the
                // container itself for a closure an
                // earlier store placed in a disjoint
                // element: neither protects the known
                // literal this assign replaces.
                if (active.storedElementGuard ||
                    (active.viewKind == "ref" &&
                     !active.reservedPlace &&
                     !active.heldClaimGuard &&
                     active.carrierBindingKey ==
                         rootIt->second
                             .backendBindingKey.str())) {
                    siblingStoreGuardExemptions.insert(
                        {assign, active.borrowId});
                    siblingStoreGuardExemptions.insert(
                        {assign->target.get(),
                         active.borrowId});
                    siblingStoreGuardExemptions.insert(
                        {rootIdent, active.borrowId});
                }
            }
            return retargetAll();
        }
        return false;
    }
    // Carrier place (`v[0]` through a writable Span):
    // every ultimate root the carrier may write must
    // hold a known harmless element at the composed
    // place, or the old element it drops is unknown.
    const auto ultimates =
        successorUltimatePlaces(rootIdent);
    if (ultimates.empty()) {
        return false;
    }
    for (const auto& [key, name, placePath] : ultimates) {
        (void)key;
        const auto parsed =
            parseHarmlessPlacePath(placePath);
        if (!parsed.has_value()) {
            return false;
        }
        std::vector<std::string> full = *parsed;
        full.insert(full.end(), path.begin(), path.end());
        // A slot carrier derivation (`get_mut` payload)
        // may name the container without the element
        // step, so an inner assign (`g[0] = m` over a
        // Map slot holding a Vec) composes with the
        // step inserted between the ultimate place and
        // the assign path. Either composition proving
        // the old value wholly harmless is exact: the
        // inserted-step place is the every-slot proof
        // for exactly that inner element.
        std::vector<std::string> slotFull = *parsed;
        slotFull.push_back("[]");
        slotFull.insert(slotFull.end(), path.begin(),
                        path.end());
        if (!oldHarmless(assign->value.get(), name,
                         full) &&
            !oldHarmless(assign->value.get(), name,
                         slotFull)) {
            // The carrier derivation (`try_get_mut` /
            // `get_mut` payload) names the container
            // place, not the element step: the slot's
            // old element is the every-element place
            // inside it. A whole-container alias
            // (`val g = ref mut makers; g = other`)
            // replacing the container with a plain
            // binding takes no element step -- only a
            // non-container pointee does -- while an
            // aggregate literal value proves the old
            // container wholly harmless element by
            // element at the element place, which is
            // exactly what dropping it needs.
            static const std::unordered_set<std::string>
                containerPointees = {"Vec", "Array", "Map",
                                     "Set", "Queue",
                                     "Arena", "Pool",
                                     "Span"};
            std::vector<std::string> elementPlace = full;
            elementPlace.push_back("[]");
            const bool aggregateValue =
                !dynamic_cast<const IdentExpr*>(
                    assign->value.get());
            if (!identCarrierTarget ||
                (!aggregateValue &&
                 containerPointees.count(
                     rootIt->second.type->name)) ||
                !oldHarmless(assign->value.get(), name,
                             elementPlace)) {
                return false;
            }
        }
    }
    auto& preexisting =
        harmlessAssignPreexistingGuards[assign];
    for (const auto& [key, name, placePath] : ultimates) {
        (void)placePath;
        const auto it = varStates.find(name);
        if (it == varStates.end()) {
            continue;
        }
        for (const BorrowToken& active :
             it->second.activeBorrows) {
            if (active.storedElementGuard) {
                preexisting.insert(active.borrowId);
            }
            if (active.storedElementGuard ||
                (active.viewKind == "ref" &&
                 !active.reservedPlace &&
                 !active.heldClaimGuard &&
                 active.carrierBindingKey == key)) {
                siblingStoreGuardExemptions.insert(
                    {assign, active.borrowId});
                siblingStoreGuardExemptions.insert(
                    {assign->target.get(),
                     active.borrowId});
                siblingStoreGuardExemptions.insert(
                    {rootIdent, active.borrowId});
            }
        }
    }
    return retargetAll();
}

namespace {

// Input expressions in parameter order (self first
// for a method), matching FnDecl::params.
std::vector<Expr*> helperCallInputs(
    CallExpr* call,
    const std::optional<MethodSignature>& method) {
    std::vector<Expr*> inputs;
    if (method.has_value()) {
        if (const auto* member =
                dynamic_cast<MemberExpr*>(
                    call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (auto& input : call->args) {
        inputs.push_back(input.get());
    }
    return inputs;
}

const IdentExpr* placeRootIdent(const Expr* place) {
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    return dynamic_cast<const IdentExpr*>(place);
}

} // namespace

void OwnershipChecker::collectStoredGuardExemptions(
    const std::string& rootName,
    std::vector<BorrowToken>& cloneGuards,
    std::vector<size_t>& exemptIds,
    const std::vector<std::string>& placePath) {
    // A guard on a disjoint place inside an owned
    // root (`shelf.other` beside an extraction from
    // `shelf.bags`) is neither cloned nor exempted:
    // it protects a different element
    // (integrasi62 residual). An alias root's guard
    // paths are composed on the ultimate owner, so
    // filtering there stays conservative (collect
    // every guard) rather than guessing the
    // composition.
    const auto rootStateIt = varStates.find(rootName);
    const bool filterByPlace =
        rootStateIt != varStates.end() &&
        !rootStateIt->second.type->isView() &&
        !isBorrowCarrierType(rootStateIt->second.type);
    const auto guardOverlapsPlace =
        [&](const BorrowToken& guard) {
            if (!filterByPlace) {
                return true;
            }
            const size_t shared = std::min(
                guard.accessPath.size(),
                placePath.size());
            for (size_t i = 0; i < shared; ++i) {
                const std::string& a =
                    guard.accessPath[i];
                const std::string& b = placePath[i];
                const auto indexStep =
                    [](const std::string& seg) {
                        return seg.size() >= 2 &&
                            seg.front() == '[' &&
                            seg.back() == ']';
                    };
                if (a != b &&
                    !(indexStep(a) && indexStep(b) &&
                      (a == "[]" || b == "[]"))) {
                    return false;
                }
            }
            return true;
        };
    IdentExpr rootIdent;
    rootIdent.name = rootName;
    std::vector<std::string> names{rootName};
    for (const auto& [key, name, placePath] :
         successorUltimatePlaces(&rootIdent)) {
        (void)key;
        (void)placePath;
        if (std::find(names.begin(), names.end(),
                      name) == names.end()) {
            names.push_back(name);
        }
    }
    std::vector<std::string> identities;
    for (const std::string& name : names) {
        const auto it = varStates.find(name);
        if (it != varStates.end() &&
            !it->second.bindingIdentity.empty()) {
            identities.push_back(
                it->second.bindingIdentity);
        }
        if (it == varStates.end()) {
            continue;
        }
        for (const BorrowToken& active :
             it->second.activeBorrows) {
            if (!active.storedElementGuard ||
                !guardOverlapsPlace(active)) {
                continue;
            }
            bool present = false;
            for (const BorrowToken& kept :
                 cloneGuards) {
                present = present ||
                    kept.borrowId == active.borrowId;
            }
            if (!present) {
                cloneGuards.push_back(active);
            }
        }
    }
    std::vector<std::string> carrierKeys;
    for (const BorrowToken& guard : cloneGuards) {
        if (!guard.carrierBindingKey.empty()) {
            carrierKeys.push_back(
                guard.carrierBindingKey);
        }
    }
    const auto rootMatches =
        [&](const BorrowToken& token) {
            if (!token.rootBindingIdentity.empty() &&
                !identities.empty()) {
                return std::find(
                           identities.begin(),
                           identities.end(),
                           token.rootBindingIdentity) !=
                    identities.end();
            }
            return std::find(names.begin(), names.end(),
                             token.rootName) !=
                names.end();
        };
    for (const auto& [name, state] : varStates) {
        (void)name;
        for (const BorrowToken& active :
             state.activeBorrows) {
            if (!rootMatches(active)) {
                continue;
            }
            const bool adopted =
                !active.carrierBindingKey.empty() &&
                std::find(carrierKeys.begin(),
                          carrierKeys.end(),
                          active.carrierBindingKey) !=
                    carrierKeys.end();
            if ((active.storedElementGuard ||
                 adopted) &&
                std::find(exemptIds.begin(),
                          exemptIds.end(),
                          active.borrowId) ==
                    exemptIds.end()) {
                exemptIds.push_back(active.borrowId);
            }
        }
    }
}

bool OwnershipChecker::helperCallHandsBack(
    CallExpr* call) const {
    if (!call) {
        return false;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* signature =
        methodSignature.has_value()
            ? &methodSignature->function
            : resolveCallSignature(call->callee.get());
    if (!signature || signature->identity.empty() ||
        (methodSignature.has_value() &&
         methodSignature->isBuiltin)) {
        return false;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end()) {
        return false;
    }
    const std::vector<Expr*> inputs =
        helperCallInputs(call, methodSignature);
    if (const auto extraction =
            proveHelperExtraction(declIt->second);
        extraction.has_value() &&
        helperProofPreconditionsHold(*extraction,
                                     inputs, call)) {
        return true;
    }
    for (size_t i = 0; i < inputs.size(); ++i) {
        const auto proof =
            proveHelperStore(declIt->second, i);
        if (proof.has_value() &&
            (proof->handBackIncoming ||
             proof->handBackOld) &&
            helperProofPreconditionsHold(*proof,
                                         inputs, call)) {
            return true;
        }
    }
    return false;
}

std::vector<Expr*>
OwnershipChecker::provenHandBackTargetExprs(
    CallExpr* call) const {
    std::vector<Expr*> targets;
    if (!call) {
        return targets;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* signature =
        methodSignature.has_value()
            ? &methodSignature->function
            : resolveCallSignature(call->callee.get());
    if (!signature || signature->identity.empty() ||
        (methodSignature.has_value() &&
         methodSignature->isBuiltin)) {
        return targets;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end()) {
        return targets;
    }
    const std::vector<Expr*> inputs =
        helperCallInputs(call, methodSignature);
    const auto noteTarget = [&](size_t index) {
        if (index < inputs.size() &&
            std::find(targets.begin(), targets.end(),
                      inputs[index]) == targets.end()) {
            targets.push_back(inputs[index]);
        }
    };
    if (const auto extraction =
            proveHelperExtraction(declIt->second);
        extraction.has_value() &&
        helperProofPreconditionsHold(*extraction,
                                     inputs, call)) {
        noteTarget(extraction->targetParam);
    }
    for (size_t i = 0; i < inputs.size(); ++i) {
        const auto proof =
            proveHelperStore(declIt->second, i);
        if (proof.has_value() &&
            (proof->handBackIncoming ||
             proof->handBackOld) &&
            helperProofPreconditionsHold(*proof,
                                         inputs, call)) {
            noteTarget(proof->targetParam);
        }
    }
    return targets;
}

std::optional<OwnershipChecker::HelperTransfer>
OwnershipChecker::markHelperSiblingTransfer(
    CallExpr* call, Expr* arg) {
    if (!call || !arg) {
        return std::nullopt;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const FunctionSignature* signature =
        methodSignature.has_value()
            ? &methodSignature->function
            : resolveCallSignature(call->callee.get());
    if (!signature || signature->identity.empty() ||
        (methodSignature.has_value() &&
         methodSignature->isBuiltin)) {
        return std::nullopt;
    }
    const auto declIt =
        fnDeclsByIdentity.find(signature->identity);
    if (declIt == fnDeclsByIdentity.end()) {
        return std::nullopt;
    }
    const std::vector<Expr*> inputs =
        helperCallInputs(call, methodSignature);
    std::optional<size_t> valueParam;
    for (size_t i = 0; i < inputs.size(); ++i) {
        if (inputs[i] == arg) {
            valueParam = i;
        }
    }
    if (!valueParam.has_value()) {
        return std::nullopt;
    }
    const auto proof =
        proveHelperStore(declIt->second, *valueParam);
    if (!proof.has_value() ||
        proof->targetParam >= inputs.size() ||
        !helperProofPreconditionsHold(*proof, inputs, call)) {
        // Record the dedup candidate
        // (integrasi64 residual, order-free
        // since integrasi65 residual): if the
        // helper body itself reports an
        // ownership error on the value
        // parameter -- whether it was checked
        // before this caller or is checked
        // after it -- that body diagnostic
        // decides this call, and the final
        // list keeps it alone instead of
        // restating the danger at the guarded
        // argument on this line.
        // The value parameter, and every
        // `ref mut` parameter the store could
        // target: a body error on either (a
        // store inside a scan over the target
        // itself conflicts on the target name,
        // integrasi65 residual) decides this
        // call the same way, whether the proof
        // failed outright or only its nonempty
        // precondition did at this call.
        for (size_t i = 0;
             i < declIt->second->params.size(); ++i) {
            const FnParam& param =
                declIt->second->params[i];
            if (i == *valueParam ||
                (param.type &&
                 param.type->viewKind == "ref mut")) {
                diagnosedHelperCalls.emplace(
                    call->span.line, param.name);
            }
        }
        return std::nullopt;
    }
    const auto place =
        placeRootAndPath(inputs[proof->targetParam]);
    if (!place.has_value()) {
        return std::nullopt;
    }
    IdentExpr rootIdent;
    rootIdent.name = place->first;
    // Record the proven store for the MIR gate: the
    // argument move is a stored-element move into
    // the target place (integrasi60 residual).
    {
        auto& recorded = ownershipResult
                             .provenHelperStores[call];
        const ProvenHelperStore stamp{
            *valueParam, proof->targetParam,
            proof->handBackIncoming,
            proof->handBackOld, false};
        bool present = false;
        for (const ProvenHelperStore& existing :
             recorded) {
            present = present ||
                (existing.sourceInput ==
                     stamp.sourceInput &&
                 existing.targetInput ==
                     stamp.targetInput &&
                 !existing.extraction);
        }
        if (!present) {
            recorded.push_back(stamp);
        }
    }
    const bool handBack = proof->handBackIncoming ||
        proof->handBackOld ||
        proof->paramPlaceParam.has_value();
    const auto boundTarget =
        boundStoreTargets.find(call);
    std::string keepingPlace;
    if (boundTarget != boundStoreTargets.end() &&
        boundTarget->second != "_") {
        keepingPlace = boundTarget->second;
    } else if (proof->paramPlaceParam.has_value() &&
               *proof->paramPlaceParam < inputs.size()) {
        if (const IdentExpr* holder = placeRootIdent(
                inputs[*proof->paramPlaceParam])) {
            keepingPlace = holder->name;
        }
    }
    const bool keepingResult = !keepingPlace.empty();
    // Earlier stored-element guards on the target
    // container: a growth or try_push helper store
    // drops nothing stored, so its `ref mut` target
    // argument is exempt from them exactly as a
    // direct growth receiver is. An insert/replace
    // helper hands the old element back: the
    // exemption (and the guard clone onto the
    // keeping place) applies only while that result
    // is kept or returned; a discarded or consumed
    // old element keeps the ordinary extracting
    // conflict at the target argument.
    const bool exemptEarlier =
        !proof->handBackOld || keepingResult;
    if (exemptEarlier) {
        std::vector<BorrowToken> earlierGuards;
        std::vector<size_t> exemptIds;
        std::vector<std::string> earlierPath =
            place->second;
        earlierPath.insert(earlierPath.end(),
                           proof->path.begin(),
                           proof->path.end());
        collectStoredGuardExemptions(
            place->first, earlierGuards, exemptIds,
            earlierPath);
        for (const size_t guardId : exemptIds) {
            siblingStoreGuardExemptions.insert(
                {inputs[proof->targetParam], guardId});
            if (const IdentExpr* root =
                    placeRootIdent(
                        inputs[proof->targetParam])) {
                siblingStoreGuardExemptions.insert(
                    {root, guardId});
            }
        }
        if (proof->handBackOld && keepingResult &&
            !earlierGuards.empty() &&
            !boundResultOldHarmlessCalls.count(call)) {
            pendingBoundStoreTransfers.push_back(
                {call, earlierGuards, keepingPlace});
        }
    }
    // The handed-over argument is the guarded sibling
    // itself (`stash(m, ref mut makers)`) or an
    // aggregate literal wrapping it (`stash(Bag {
    // fs: vec[m] }, ref mut bags)`): every guarded
    // element the literal moves retargets its guard
    // to the caller's container exactly as the plain
    // form and the direct keeping store do.
    std::vector<Expr*> guardedElements;
    if (collectGuardedElements(arg, guardedElements)) {
        for (Expr* element : guardedElements) {
            std::vector<std::string> guardPath =
                place->second;
            guardPath.insert(guardPath.end(),
                             proof->path.begin(),
                             proof->path.end());
            retargetSiblingGuards(
                element, &rootIdent,
                handBack && keepingResult, call,
                inputs[proof->targetParam],
                handBack && keepingResult &&
                        !boundResultOldHarmlessCalls
                             .count(call)
                    ? keepingPlace
                    : std::string{},
                guardPath);
        }
        // A maker whose carrier's last use already
        // passed has no live guard to retarget; the
        // proven helper store still decides its
        // provenance alias exactly (integrasi59
        // residual).
        recordNoGuardStoreExemptions(
            call, arg, &rootIdent,
            !proof->handBackIncoming ||
                keepingResult);
        if (proof->handBackIncoming &&
            !keepingResult) {
            // A discarded or consumed try_push result
            // may hand the incoming element itself
            // back and drop it before the carrier's
            // last use: the guarded element keeps the
            // ordinary move conflict, exactly one
            // CAT0202 (the retargeted guard and its
            // exemption entry stay, so the provenance
            // pair check does not re-report it),
            // exactly as the direct discard form
            // (integrasi59 residual).
            for (Expr* element : guardedElements) {
                aggregateTransferIdents.erase(element);
            }
        }
    }
    // The proof stands even when the argument itself
    // moves no guarded element directly: a
    // bound-result store nested in it
    // (`stash_old(bags.replace(...), ref mut olds)`)
    // keeps its handed-back element in this target
    // exactly as `olds.push(bags.replace(...))`
    // does, so the caller registers that keeping
    // place before checking the argument
    // (integrasi56 audit).
    HelperTransfer transfer;
    transfer.rootName = place->first;
    transfer.targetInput = proof->targetParam;
    transfer.handBackIncoming =
        proof->handBackIncoming;
    transfer.handBackOld = proof->handBackOld;
    transfer.paramPlaceParam = proof->paramPlaceParam;
    return transfer;
}

void OwnershipChecker::markExtractionTransfer(
    CallExpr* call) {
    if (!call) {
        return;
    }
    const auto boundTarget =
        boundStoreTargets.find(call);
    std::string keepingPlace;
    if (boundTarget != boundStoreTargets.end() &&
        boundTarget->second != "_") {
        keepingPlace = boundTarget->second;
    }
    const auto methodSignature =
        resolveMethodSignature(call->callee.get());
    const bool directExtraction =
        methodSignature.has_value() &&
        methodSignature->isBuiltin &&
        ((methodSignature->name == "pop" &&
          (methodSignature->receiverType.name ==
               "Vec" ||
           methodSignature->receiverType.name ==
               "Queue")) ||
         (methodSignature->name == "remove" &&
          methodSignature->receiverType.name ==
              "Map"));
    Expr* targetInput = nullptr;
    std::string rootName;
    if (directExtraction) {
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        if (!member) {
            return;
        }
        targetInput = member->object.get();
        const IdentExpr* root =
            placeRootIdent(targetInput);
        if (!root) {
            return;
        }
        rootName = root->name;
        ownershipResult.keepingExtractionCalls.insert(
            call);
    } else {
        // Extraction through a proven helper
        // (`val gone = take_pop(ref mut bags)`).
        const FunctionSignature* signature =
            methodSignature.has_value()
                ? &methodSignature->function
                : resolveCallSignature(
                      call->callee.get());
        if (!signature || signature->identity.empty() ||
            (methodSignature.has_value() &&
             methodSignature->isBuiltin)) {
            return;
        }
        const auto declIt =
            fnDeclsByIdentity.find(signature->identity);
        if (declIt == fnDeclsByIdentity.end()) {
            return;
        }
        const auto proof =
            proveHelperExtraction(declIt->second);
        if (!proof.has_value()) {
            return;
        }
        std::vector<Expr*> inputs =
            helperCallInputs(call, methodSignature);
        if (proof->targetParam >= inputs.size() ||
            !helperProofPreconditionsHold(*proof,
                                          inputs, call)) {
            return;
        }
        if (keepingPlace.empty() &&
            proof->paramPlaceParam.has_value() &&
            *proof->paramPlaceParam < inputs.size()) {
            // `take_into(ref mut bags, ref mut
            // holder)`: the holder place keeps the
            // extracted element.
            if (const IdentExpr* holder =
                    placeRootIdent(
                        inputs[*proof
                                    ->paramPlaceParam])) {
                keepingPlace = holder->name;
            }
        }
        targetInput = inputs[proof->targetParam];
        const IdentExpr* root =
            placeRootIdent(targetInput);
        if (!root) {
            return;
        }
        rootName = root->name;
        auto& recorded = ownershipResult
                             .provenHelperStores[call];
        bool present = false;
        for (const ProvenHelperStore& existing :
             recorded) {
            present = present || existing.extraction;
        }
        if (!present) {
            recorded.push_back(ProvenHelperStore{
                proof->targetParam,
                proof->targetParam, false, false,
                true});
        }
    }
    // Clone every stored-element guard on the
    // container (and its ultimate roots through an
    // alias) onto the keeping place, and exempt
    // this extraction's receiver/target mutation
    // from exactly those guards: the extracted
    // element stays intact in the keeping place, so
    // consuming either place before the carrier's
    // last use conflicts, while the extraction
    // itself destroys nothing (integrasi60
    // residual). The container keeps its guard too:
    // which element the extraction took is not
    // tracked, so a later drop or extraction of the
    // container still conflicts.
    std::vector<BorrowToken> guards;
    std::vector<size_t> exemptIds;
    const auto targetPlace =
        placeRootAndPath(targetInput);
    collectStoredGuardExemptions(
        rootName, guards, exemptIds,
        targetPlace.has_value()
            ? targetPlace->second
            : std::vector<std::string>{});
    if (guards.empty() || keepingPlace.empty()) {
        // A discard or consuming extraction drops
        // the extracted element: the ordinary
        // extracting conflict decides it.
        return;
    }
    for (const size_t guardId : exemptIds) {
        siblingStoreGuardExemptions.insert(
            {targetInput, guardId});
        if (const IdentExpr* root =
                placeRootIdent(targetInput)) {
            siblingStoreGuardExemptions.insert(
                {root, guardId});
        }
    }
    pendingBoundStoreTransfers.push_back(
        {call, guards, keepingPlace, rootName});
    if (emptyingExtractionCalls.count(call) &&
        keepingPlace != rootName) {
        // The exact-count proof shows this extraction
        // emptied the container (integrasi61
        // residual): the guarded element now lives
        // only in the keeping place, so the guard
        // transfers there alone and the empty
        // container may drop or reassign while the
        // carrier lives. Without the count proof the
        // container keeps its guard above, because
        // the extraction may have taken another
        // element. A keeping place inside the same
        // root keeps the root guard: dropping the
        // root would drop the kept element too.
        std::vector<std::string> names{rootName};
        IdentExpr rootIdent;
        rootIdent.name = rootName;
        for (const auto& [key, name, placePath] :
             successorUltimatePlaces(&rootIdent)) {
            (void)key;
            (void)placePath;
            if (std::find(names.begin(), names.end(),
                          name) == names.end()) {
                names.push_back(name);
            }
        }
        if (std::find(names.begin(), names.end(),
                      keepingPlace) == names.end()) {
            // Erase exactly the collected guards:
            // a sibling field's guard for the same
            // carrier protects an element still in
            // the root and must survive the emptying
            // extraction from this field
            // (integrasi62 residual).
            std::set<size_t> guardIds;
            for (const BorrowToken& guard : guards) {
                guardIds.insert(guard.borrowId);
            }
            for (const std::string& name : names) {
                const auto it = varStates.find(name);
                if (it == varStates.end()) {
                    continue;
                }
                it->second.activeBorrows.eraseIf(
                    [&](const BorrowToken& active) {
                        return active
                                   .storedElementGuard &&
                            guardIds.count(
                                active.borrowId);
                    });
            }
        }
    }
}

void OwnershipChecker::applyBoundStoreTransfers(
    const Expr* value, const std::string& targetName) {
    std::vector<const Expr*> calls;
    collectBoundStoreCalls(
        const_cast<Expr*>(value), calls);
    applyBoundStoreTransfers(calls, targetName);
}

void OwnershipChecker::applyBoundStoreTransfers(
    const std::vector<const Expr*>& calls,
    const std::string& targetName) {
    if (pendingBoundStoreTransfers.empty()) {
        return;
    }
    const auto targetIt = varStates.find(targetName);
    std::vector<BoundStoreTransfer> remaining;
    for (auto& transfer : pendingBoundStoreTransfers) {
        if (targetName == "_") {
            // A discard binding drops the handed-back
            // element at the end of the statement: the
            // move/receiver conflict already decides
            // it exactly once, and cloning the guard
            // onto `_` reported the same drop again at
            // the enclosing scan/loop scope exit
            // (integrasi61 residual).
            if (std::find(calls.begin(), calls.end(),
                          transfer.call) !=
                calls.end()) {
                continue;
            }
        }
        if (std::find(calls.begin(), calls.end(),
                      transfer.call) == calls.end() ||
            targetIt == varStates.end()) {
            remaining.push_back(std::move(transfer));
            continue;
        }
        const auto applyTo =
            [&](const std::string& placeName) {
                const auto placeIt =
                    varStates.find(placeName);
                if (placeIt == varStates.end()) {
                    return;
                }
                for (const BorrowToken& guard :
                     transfer.guards) {
                    BorrowToken retargeted = guard;
                    retargeted.rootName = placeName;
                    retargeted.rootBindingIdentity =
                        placeIt->second.bindingIdentity;
                    retargeted.accessPath.clear();
                    retargeted.storedElementGuard = true;
                    retargeted.borrowId = nextBorrowId++;
                    retargeted.reborrowAncestorIds
                        .push_back(guard.borrowId);
                    bool present = false;
                    for (const BorrowToken& active :
                         placeIt->second.activeBorrows) {
                        present = present ||
                            (active.storedElementGuard &&
                             active.carrierBindingKey ==
                                 retargeted
                                     .carrierBindingKey &&
                             active.rootBindingIdentity ==
                                 retargeted
                                     .rootBindingIdentity);
                    }
                    if (!present) {
                        placeIt->second.activeBorrows
                            .push_back(
                                std::move(retargeted));
                    }
                }
            };
        applyTo(targetName);
        // A bound-result store nested in another
        // keeping bound-result store's value argument
        // (`val old = bags2.replace(0,
        // bags.replace(0, Bag { fs: vec[m] }))`) hands
        // its element to that outer store, which keeps
        // it in the outer container: the carrier may
        // borrow the handed-back element's
        // environment, so the guard clones to every
        // intermediate container on the nesting chain
        // exactly as it clones to the keeping place.
        // The same-container form was already covered
        // by the inner container's own guard, which
        // masked the missing outer guard when the
        // containers differed (integrasi57 audit:
        // popping, assigning over, removing from, or
        // dropping the outer container before the
        // carrier's last use passed check).
        for (const Expr* outer : calls) {
            if (outer == transfer.call) {
                continue;
            }
            const auto* outerCall =
                dynamic_cast<const CallExpr*>(outer);
            const auto* member =
                outerCall
                    ? dynamic_cast<const MemberExpr*>(
                          outerCall->callee.get())
                    : nullptr;
            if (!member) {
                continue;
            }
            const size_t valueIndex =
                member->member == "try_push" ? 0 : 1;
            if (valueIndex >= outerCall->args.size()) {
                continue;
            }
            std::vector<const Expr*> nested;
            collectBoundStoreCalls(
                outerCall->args[valueIndex].get(),
                nested);
            if (std::find(nested.begin(), nested.end(),
                          transfer.call) ==
                nested.end()) {
                continue;
            }
            const Expr* root = member->object.get();
            while (root) {
                if (const auto* innerMember =
                        dynamic_cast<const MemberExpr*>(
                            root)) {
                    root = innerMember->object.get();
                } else if (const auto* innerIndex =
                               dynamic_cast<
                                   const IndexExpr*>(
                                   root)) {
                    root = innerIndex->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<
                                   const BorrowExpr*>(
                                   root)) {
                    root = borrow->target.get();
                } else {
                    break;
                }
            }
            if (const auto* rootIdent =
                    dynamic_cast<const IdentExpr*>(
                        root)) {
                if (rootIdent->name != targetName) {
                    applyTo(rootIdent->name);
                }
            }
        }
        if (!transfer.containerRoot.empty() &&
            transfer.containerRoot != targetName &&
            emptyingExtractionCalls.count(
                transfer.call)) {
            // An emptying extraction through a branch
            // tail leaves the result's provenance
            // borrow rooted at the container; the
            // element now lives only in the keeping
            // place, so that borrow ends here and the
            // empty container may drop or reassign
            // (integrasi61 residual).
            const std::string targetKey =
                targetIt->second.backendBindingKey;
            for (auto& [name, state] : varStates) {
                (void)name;
                state.activeBorrows.eraseIf(
                    [&](const BorrowToken& active) {
                        return !active
                                    .storedElementGuard &&
                            active.rootName ==
                                transfer
                                    .containerRoot &&
                            active.carrierBindingKey ==
                                targetKey;
                    });
            }
        }
    }
    pendingBoundStoreTransfers = std::move(remaining);
}

void OwnershipChecker::applyPlainMakerTransfers(
    const std::string& targetName) {
    if (pendingPlainMakerTransfers.empty()) {
        return;
    }
    const auto targetIt = varStates.find(targetName);
    if (targetIt == varStates.end()) {
        pendingPlainMakerTransfers.clear();
        return;
    }
    for (const PlainMakerTransfer& transfer :
         pendingPlainMakerTransfers) {
        if (transfer.targetName != targetName) {
            continue;
        }
        BorrowToken token = transfer.token;
        token.rootName = targetName;
        token.rootBindingIdentity =
            targetIt->second.bindingIdentity;
        token.accessPath.clear();
        // The element now lives in the target binding:
        // growth of a wrapping Vec copies its header and
        // drops nothing, and exitScope guards a target
        // that drops before the carrier's last use.
        token.storedElementGuard = true;
        bool present = false;
        for (const BorrowToken& active :
             targetIt->second.activeBorrows) {
            present = present ||
                (active.carrierBindingKey ==
                     token.carrierBindingKey &&
                 active.rootBindingIdentity ==
                     token.rootBindingIdentity);
        }
        if (!present) {
            targetIt->second.activeBorrows.push_back(
                std::move(token));
        }
    }
    pendingPlainMakerTransfers.clear();
}

} // namespace claw::frontend
