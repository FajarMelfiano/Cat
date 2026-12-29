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
                if (!closure->captures.empty()) {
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
                                      assign) &&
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

// Does this expression mention `name` as a binding
// (closure bodies included: a capture mentions it)?
bool exprMentionsName(const Expr* expr,
                      const std::string& name) {
    if (!expr) {
        return false;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        return ident->name == name;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return exprMentionsName(member->object.get(),
                                name);
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return exprMentionsName(index->object.get(),
                                name) ||
            exprMentionsName(index->index.get(), name);
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return exprMentionsName(borrow->target.get(),
                                name);
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        if (exprMentionsName(call->callee.get(), name)) {
            return true;
        }
        for (const auto& arg : call->args) {
            if (exprMentionsName(arg.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return exprMentionsName(binary->left.get(),
                                name) ||
            exprMentionsName(binary->right.get(), name);
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return exprMentionsName(unary->operand.get(),
                                name);
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (exprMentionsName(element.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (exprMentionsName(element.get(), name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (exprMentionsName(field.value.get(),
                                 name)) {
                return true;
            }
        }
        return false;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        for (const ClosureCapture& capture :
             closure->captures) {
            if (capture.name == name) {
                return true;
            }
        }
        if (exprMentionsName(closure->bodyExpr.get(),
                             name)) {
            return true;
        }
        if (closure->bodyBlock) {
            for (const auto& stmt :
                 closure->bodyBlock->statements) {
                if (const auto* exprStmt =
                        dynamic_cast<const ExprStmt*>(
                            stmt.get())) {
                    if (exprMentionsName(
                            exprStmt->expr.get(), name)) {
                        return true;
                    }
                } else if (const auto* ret =
                               dynamic_cast<
                                   const ReturnStmt*>(
                                   stmt.get())) {
                    if (exprMentionsName(ret->value.get(),
                                         name)) {
                        return true;
                    }
                } else {
                    return true;
                }
            }
        }
        return false;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        for (const auto& part : fstring->parts) {
            if (part.expr &&
                exprMentionsName(part.expr.get(), name)) {
                return true;
            }
        }
        return false;
    }
    // If/pick expressions and anything unlisted: treat
    // as mentioning, never guess a body is clean.
    return true;
}

bool exprHasCall(const Expr* expr) {
    if (!expr) {
        return false;
    }
    if (dynamic_cast<const CallExpr*>(expr)) {
        return true;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return exprHasCall(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return exprHasCall(index->object.get()) ||
            exprHasCall(index->index.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return exprHasCall(borrow->target.get());
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return exprHasCall(binary->left.get()) ||
            exprHasCall(binary->right.get());
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return exprHasCall(unary->operand.get());
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (exprHasCall(element.get())) return true;
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (exprHasCall(element.get())) return true;
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (exprHasCall(field.value.get())) {
                return true;
            }
        }
        return false;
    }
    if (dynamic_cast<const ClosureExpr*>(expr) ||
        dynamic_cast<const IfExpr*>(expr) ||
        dynamic_cast<const PickExpr*>(expr)) {
        return true;
    }
    return false;
}

// Place descent to a root ident: the root name and the
// path inside it, or nullopt for a non-place.
std::optional<std::pair<std::string,
                        std::vector<std::string>>>
placeRootAndPath(const Expr* place) {
    std::vector<std::string> path;
    while (place) {
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(place)) {
            path.insert(path.begin(), member->member);
            place = member->object.get();
        } else if (const auto* index =
                       dynamic_cast<const IndexExpr*>(
                           place)) {
            path.insert(path.begin(), "[]");
            place = index->object.get();
        } else if (const auto* borrow =
                       dynamic_cast<const BorrowExpr*>(
                           place)) {
            place = borrow->target.get();
        } else {
            break;
        }
    }
    const auto* ident =
        dynamic_cast<const IdentExpr*>(place);
    if (!ident) {
        return std::nullopt;
    }
    return std::pair{ident->name, std::move(path)};
}

// An aggregate literal that moves the named value
// exactly once and nothing else that could run user
// code or drop it on the way (`Bag { fs: vec[m] }`,
// `Some(m)`, `map { 1: m }` with proven-distinct
// literal keys): the helper-store proof's stored
// argument form beside the plain ident. Any other
// ident leaf, a call, a projection, a capturing
// closure, or a Map/Set literal whose keys are not
// proven distinct literals keeps the conflict,
// exactly as the call-site aggregate grammar does.
bool aggregateMovesValueOnce(const Expr* expr,
                             const std::string& valueName) {
    int moves = 0;
    const std::function<bool(const Expr*)> walk =
        [&](const Expr* node) -> bool {
        if (!node) {
            return false;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(node)) {
            if (ident->name != valueName) {
                return false;
            }
            ++moves;
            return moves == 1;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(node)) {
            const int movesBefore = moves;
            for (size_t i = 0; i < array->elements.size();
                 ++i) {
                if (array->isMap && i % 2 == 0) {
                    continue;
                }
                if (!walk(array->elements[i].get())) {
                    return false;
                }
            }
            if ((array->isMap || array->isSet) &&
                moves > movesBefore) {
                const size_t stride = array->isMap ? 2 : 1;
                if (array->elements.size() > stride) {
                    std::set<std::string> seen;
                    for (size_t i = 0;
                         i < array->elements.size();
                         i += stride) {
                        const Expr* key =
                            array->elements[i].get();
                        std::string spelling;
                        if (const auto* boolean =
                                dynamic_cast<const BoolExpr*>(
                                    key)) {
                            spelling =
                                boolean->value ? "b:1" : "b:0";
                        } else if (const auto* text =
                                       dynamic_cast<
                                           const StringExpr*>(
                                           key)) {
                            spelling = "s:" + text->value;
                        } else if (const auto* ch =
                                       dynamic_cast<
                                           const CharExpr*>(
                                           key)) {
                            spelling = "c:" +
                                std::to_string(ch->value);
                        } else {
                            const IntExpr* integer =
                                dynamic_cast<const IntExpr*>(
                                    key);
                            std::string sign;
                            if (const auto* unary =
                                    dynamic_cast<
                                        const UnaryExpr*>(key);
                                unary && unary->op == "-") {
                                integer = dynamic_cast<
                                    const IntExpr*>(
                                    unary->operand.get());
                                sign = "-";
                            }
                            if (integer &&
                                !integer->value.empty() &&
                                std::all_of(
                                    integer->value.begin(),
                                    integer->value.end(),
                                    [](char c) {
                                        return c >= '0' &&
                                               c <= '9';
                                    }) &&
                                !(integer->value.size() > 1 &&
                                  integer->value.front() ==
                                      '0')) {
                                spelling = "i:" + sign +
                                           integer->value;
                            }
                        }
                        if (spelling.empty() ||
                            !seen.insert(spelling).second) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(node)) {
            for (const ShapeInitField& field :
                 shape->fields) {
                if (!walk(field.value.get())) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(node)) {
            for (const auto& element : tuple->elements) {
                if (!walk(element.get())) {
                    return false;
                }
            }
            return true;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(node)) {
            const auto* calleeIdent =
                dynamic_cast<const IdentExpr*>(
                    call->callee.get());
            const auto* member =
                dynamic_cast<const MemberExpr*>(
                    call->callee.get());
            const auto* memberObject =
                member ? dynamic_cast<const IdentExpr*>(
                             member->object.get())
                       : nullptr;
            const bool wrapperCall =
                call->args.size() == 1 &&
                ((calleeIdent &&
                  (calleeIdent->name == "Some" ||
                   calleeIdent->name == "Ok" ||
                   calleeIdent->name == "Err")) ||
                 (member && member->member == "new" &&
                  memberObject &&
                  memberObject->name == "Anchor"));
            return wrapperCall &&
                   walk(call->args.front().get());
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(node)) {
            return closure->captures.empty();
        }
        return dynamic_cast<const BoolExpr*>(node) ||
               dynamic_cast<const IntExpr*>(node) ||
               dynamic_cast<const FloatExpr*>(node) ||
               dynamic_cast<const CharExpr*>(node) ||
               dynamic_cast<const StringExpr*>(node);
    };
    return walk(expr) && moves == 1;
}

} // namespace

std::optional<std::string>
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
    // Input expressions in parameter order (self first
    // for a method), matching FnDecl::params.
    std::vector<Expr*> inputs;
    if (methodSignature.has_value()) {
        if (const auto* member =
                dynamic_cast<MemberExpr*>(
                    call->callee.get())) {
            inputs.push_back(member->object.get());
        }
    }
    for (auto& input : call->args) {
        inputs.push_back(input.get());
    }
    std::optional<size_t> valueParam;
    for (size_t i = 0; i < inputs.size(); ++i) {
        if (inputs[i] == arg) {
            valueParam = i;
        }
    }
    if (!valueParam.has_value()) {
        return std::nullopt;
    }
    // Prove the callee body stores its value parameter
    // into a `ref mut` parameter place by a keeping
    // growth store and never drops, extracts, calls,
    // or escapes it: exactly one unconditional
    // top-level store statement, the value mentioned
    // only there, the target mentioned only there and
    // in header reads, and no other call anywhere in
    // the body (a call could reach the container
    // through a capture or an alias parameter).
    // Forwarding through another proven helper
    // composes. Anything else keeps the conflict.
    const std::function<std::optional<
        std::pair<size_t, std::vector<std::string>>>(
        FnDecl*, size_t, int)>
        proveStore = [&](FnDecl* fn, size_t valueIndex,
                         int depth)
        -> std::optional<
            std::pair<size_t, std::vector<std::string>>> {
        if (!fn || !fn->body || depth > 4 ||
            valueIndex >= fn->params.size() ||
            fn->params[valueIndex].isSelf) {
            return std::nullopt;
        }
        const FunctionSignature* fnSig =
            semantic ? semantic->lookupFunctionSignature(fn)
                     : nullptr;
        if (!fnSig) {
            return std::nullopt;
        }
        const bool hasSelf = !fn->params.empty() &&
            fn->params.front().isSelf;
        const auto paramType =
            [&](size_t index) -> std::optional<ResolvedType> {
            if (index == 0 && hasSelf) {
                return fnSig->receiverType;
            }
            const size_t plain = index - (hasSelf ? 1 : 0);
            if (plain < fnSig->paramTypes.size()) {
                return fnSig->paramTypes[plain];
            }
            return std::nullopt;
        };
        const auto valueType = paramType(valueIndex);
        if (!valueType.has_value() ||
            !valueType->viewKind.empty()) {
            return std::nullopt;
        }
        const std::string valueName =
            fn->params[valueIndex].name;
        std::optional<std::pair<
            size_t, std::vector<std::string>>>
            store;
        std::string targetName;
        const Stmt* storeStmt = nullptr;
        std::vector<const Stmt*> growthStmts;
        const auto noteStore =
            [&](size_t targetIndex,
                std::vector<std::string> path,
                const Stmt* stmt) {
                if (store.has_value() ||
                    targetIndex >= fn->params.size()) {
                    return false;
                }
                const auto targetType =
                    paramType(targetIndex);
                if (!targetType.has_value() ||
                    targetType->viewKind != "ref mut") {
                    return false;
                }
                store = std::pair{targetIndex,
                                  std::move(path)};
                targetName = fn->params[targetIndex].name;
                storeStmt = stmt;
                return true;
            };
        const auto paramIndexOf =
            [&](const std::string& name)
            -> std::optional<size_t> {
            for (size_t i = 0; i < fn->params.size();
                 ++i) {
                if (fn->params[i].name == name) {
                    return i;
                }
            }
            return std::nullopt;
        };
        // Classify one top-level statement's expression
        // as the store, a header read, or neither.
        const std::function<bool(const Expr*, const Stmt*)>
            classifyCall = [&](const Expr* expr,
                               const Stmt* stmt) {
                const auto* innerCall =
                    dynamic_cast<const CallExpr*>(expr);
                if (!innerCall) {
                    return false;
                }
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        innerCall->callee.get());
                if (member &&
                    (member->member == "push" ||
                     member->member == "alloc") &&
                    innerCall->args.size() == 1) {
                    // The stored argument is the value
                    // itself (`makers.push(m)`) or an
                    // aggregate literal wrapping it
                    // (`bags.push(Bag { fs: vec[m] })`):
                    // the literal moves it exactly once
                    // into the keeping store, so the
                    // guard retargets exactly as the
                    // plain form does (integrasi52
                    // audit; the nested form rejected
                    // CAT0202 where the plain helper
                    // store was exact).
                    if (!aggregateMovesValueOnce(
                            innerCall->args[0].get(),
                            valueName)) {
                        // Another keeping growth store
                        // in the same body
                        // (`stash_two(a, b, olds)` pushes
                        // both arguments) drops nothing
                        // stored, so it does not defeat
                        // the proof for this value while
                        // it mentions neither the value
                        // nor a call that could reach the
                        // container through a capture or
                        // an alias parameter (integrasi57
                        // audit: the two-argument helper
                        // store rejected CAT0202 where
                        // the one-argument form is
                        // exact). The target-mention
                        // scan below still rejects a
                        // growth argument that mentions
                        // the proven target itself.
                        if (exprMentionsName(
                                innerCall->args[0].get(),
                                valueName) ||
                            exprMentionsName(
                                member->object.get(),
                                valueName) ||
                            exprHasCall(
                                innerCall->args[0].get())) {
                            return false;
                        }
                        growthStmts.push_back(stmt);
                        return true;
                    }
                    const auto place = placeRootAndPath(
                        member->object.get());
                    if (!place.has_value()) {
                        return false;
                    }
                    const auto targetIndex =
                        paramIndexOf(place->first);
                    return targetIndex.has_value() &&
                        noteStore(*targetIndex,
                                  place->second, stmt);
                }
                if (member &&
                    (member->member == "len" ||
                     member->member == "is_empty" ||
                     member->member == "capacity")) {
                    // Header read of the target place,
                    // decided after the store is known:
                    // recorded by the mention scan below
                    // through targetName; here it only
                    // must not mention the value.
                    for (const auto& input :
                         innerCall->args) {
                        if (exprMentionsName(
                                input.get(), valueName)) {
                            return false;
                        }
                    }
                    return true;
                }
                // Forwarding call: the value goes to a
                // proven helper at some parameter, and
                // that helper's target actual is a
                // place of one of this body's
                // parameters.
                const auto innerMethod =
                    resolveMethodSignature(
                        innerCall->callee.get());
                const FunctionSignature* innerSig =
                    innerMethod.has_value()
                        ? &innerMethod->function
                        : resolveCallSignature(
                              innerCall->callee.get());
                if (!innerSig ||
                    innerSig->identity.empty() ||
                    (innerMethod.has_value() &&
                     innerMethod->isBuiltin)) {
                    return false;
                }
                const auto innerDecl = fnDeclsByIdentity
                    .find(innerSig->identity);
                if (innerDecl == fnDeclsByIdentity.end()) {
                    return false;
                }
                std::vector<const Expr*> innerInputs;
                if (innerMethod.has_value()) {
                    if (const auto* innerMember =
                            dynamic_cast<const MemberExpr*>(
                                innerCall->callee.get())) {
                        innerInputs.push_back(
                            innerMember->object.get());
                    }
                }
                for (const auto& input : innerCall->args) {
                    innerInputs.push_back(input.get());
                }
                std::optional<size_t> innerValue;
                for (size_t i = 0;
                     i < innerInputs.size(); ++i) {
                    if (aggregateMovesValueOnce(
                            innerInputs[i], valueName)) {
                        innerValue = i;
                    }
                }
                if (!innerValue.has_value()) {
                    return false;
                }
                const auto innerStore = proveStore(
                    innerDecl->second, *innerValue,
                    depth + 1);
                if (!innerStore.has_value() ||
                    innerStore->first >=
                        innerInputs.size()) {
                    return false;
                }
                const auto place = placeRootAndPath(
                    innerInputs[innerStore->first]);
                if (!place.has_value()) {
                    return false;
                }
                const auto targetIndex =
                    paramIndexOf(place->first);
                if (!targetIndex.has_value()) {
                    return false;
                }
                std::vector<std::string> path =
                    place->second;
                path.insert(path.end(),
                            innerStore->second.begin(),
                            innerStore->second.end());
                return noteStore(*targetIndex,
                                 std::move(path), stmt);
            };
        for (const auto& stmtPtr : fn->body->statements) {
            const Stmt* stmt = stmtPtr.get();
            const Expr* stmtExpr = nullptr;
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                stmtExpr = exprStmt->expr.get();
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                stmtExpr = bind->value.get();
                if (bind->name == valueName) {
                    return std::nullopt;
                }
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                stmtExpr = ret->value.get();
                if (stmtExpr &&
                    exprMentionsName(stmtExpr, valueName)) {
                    return std::nullopt;
                }
                if (stmtExpr && exprHasCall(stmtExpr) &&
                    !classifyCall(stmtExpr, stmt)) {
                    return std::nullopt;
                }
                continue;
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (exprMentionsName(assign->target.get(),
                                     valueName) ||
                    exprMentionsName(assign->value.get(),
                                     valueName) ||
                    exprHasCall(assign->value.get())) {
                    return std::nullopt;
                }
                continue;
            } else {
                return std::nullopt;
            }
            if (!stmtExpr) {
                continue;
            }
            if (dynamic_cast<const CallExpr*>(stmtExpr)) {
                if (!classifyCall(stmtExpr, stmt)) {
                    return std::nullopt;
                }
            } else if (exprMentionsName(stmtExpr,
                                        valueName) ||
                       exprHasCall(stmtExpr)) {
                return std::nullopt;
            }
        }
        if (!store.has_value()) {
            return std::nullopt;
        }
        // The target may be mentioned only in the store
        // statement, in header reads of its place, and
        // as the receiver of another keeping growth
        // store whose argument does not mention it;
        // any other mention (a pop, a reset, a hand-off,
        // an extraction) could drop the element.
        for (const auto& stmtPtr : fn->body->statements) {
            const Stmt* stmt = stmtPtr.get();
            if (stmt == storeStmt) {
                continue;
            }
            if (std::find(growthStmts.begin(),
                          growthStmts.end(), stmt) !=
                growthStmts.end()) {
                const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt);
                const auto* growthCall =
                    exprStmt
                        ? dynamic_cast<const CallExpr*>(
                              exprStmt->expr.get())
                        : nullptr;
                if (!growthCall ||
                    growthCall->args.size() != 1 ||
                    exprMentionsName(
                        growthCall->args[0].get(),
                        targetName)) {
                    return std::nullopt;
                }
                continue;
            }
            const Expr* stmtExpr = nullptr;
            if (const auto* exprStmt =
                    dynamic_cast<const ExprStmt*>(stmt)) {
                stmtExpr = exprStmt->expr.get();
            } else if (const auto* bind =
                           dynamic_cast<const BindingStmt*>(
                               stmt)) {
                stmtExpr = bind->value.get();
            } else if (const auto* ret =
                           dynamic_cast<const ReturnStmt*>(
                               stmt)) {
                stmtExpr = ret->value.get();
            } else if (const auto* assign =
                           dynamic_cast<const AssignStmt*>(
                               stmt)) {
                if (exprMentionsName(assign->target.get(),
                                     targetName) ||
                    exprMentionsName(assign->value.get(),
                                     targetName)) {
                    return std::nullopt;
                }
                continue;
            }
            if (!stmtExpr ||
                !exprMentionsName(stmtExpr, targetName)) {
                continue;
            }
            const auto* innerCall =
                dynamic_cast<const CallExpr*>(stmtExpr);
            const auto* member =
                innerCall
                    ? dynamic_cast<const MemberExpr*>(
                          innerCall->callee.get())
                    : nullptr;
            const bool headerRead = member &&
                (member->member == "len" ||
                 member->member == "is_empty" ||
                 member->member == "capacity");
            if (!headerRead) {
                return std::nullopt;
            }
            const auto place =
                placeRootAndPath(member->object.get());
            if (!place.has_value() ||
                place->first != targetName) {
                return std::nullopt;
            }
        }
        return store;
    };
    const auto store =
        proveStore(declIt->second, *valueParam, 0);
    if (!store.has_value() ||
        store->first >= inputs.size()) {
        return std::nullopt;
    }
    const auto place = placeRootAndPath(inputs[store->first]);
    if (!place.has_value()) {
        return std::nullopt;
    }
    IdentExpr rootIdent;
    rootIdent.name = place->first;
    // The handed-over argument is the guarded sibling
    // itself (`stash(m, ref mut makers)`) or an
    // aggregate literal wrapping it (`stash(Bag { fs:
    // vec[m] }, ref mut bags)`, a method store
    // `shelf.add(Bag { fs: vec[m] })`): every guarded
    // element the literal moves retargets its guard
    // to the caller's container exactly as the plain
    // form and the direct keeping store do
    // (integrasi52 audit).
    std::vector<Expr*> guardedElements;
    if (collectGuardedElements(arg, guardedElements)) {
        for (Expr* element : guardedElements) {
            retargetSiblingGuards(
                element, &rootIdent, false, call,
                inputs[store->first]);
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
    return place->first;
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
