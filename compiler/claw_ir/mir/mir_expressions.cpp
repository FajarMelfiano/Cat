#include "claw_ir/mir/mir_internal.h"
#include "claw_ir/mir/mir_expressions_internal.h"


#include <algorithm>
#include <limits>
#include <utility>

namespace claw::frontend {

using namespace mir_detail;

namespace mir_detail {
// Lowers a borrowed projection place (`local.db.port`,
// `values[0]`) to explicit place-address instructions. The
// ordinary field/index lowering loads a copy, so a borrow of
// that copy would write through to a spill instead of the
// owner, and a borrow stored into a carrier payload
// (`Ok(ref self.value)`) would point at the dead spill. The
// object may also be a view value itself
// (`arena.get_mut(id).items`), whose address identity already
// names the owner slot. Returns nullopt for non-places, which
// keep the existing lowering.
std::optional<MirValue> lowerBorrowPlace(
    const SemanticAnalyzer& sema,
    const Expr* expr,
    const std::string& viewType,
    FunctionLoweringContext& context,
    size_t& blockIndex,
    bool mutableBorrow) {
    const auto lowerObject = [&](const Expr* objectExpr) -> std::optional<MirValue> {
        if (dynamic_cast<const IdentExpr*>(objectExpr)) {
            return lowerExpr(sema, objectExpr, context, blockIndex);
        }
        if (dynamic_cast<const MemberExpr*>(objectExpr) ||
            dynamic_cast<const IndexExpr*>(objectExpr)) {
            const std::string objectType = exprType(sema, objectExpr);
            const std::string prefix = mutableBorrow ? "ref mut " : "ref ";
            const std::string objectViewType =
                objectType.rfind("ref mut ", 0) == 0 ||
                        objectType.rfind("ref ", 0) == 0
                    ? objectType
                    : prefix + objectType;
            return lowerBorrowPlace(
                sema, objectExpr, objectViewType, context, blockIndex,
                mutableBorrow);
        }
        const ResolvedType* objectType = sema.lookupExprType(objectExpr);
        if (objectType && objectType->isView() &&
            (!mutableBorrow || objectType->viewKind == "ref mut")) {
            return lowerExpr(sema, objectExpr, context, blockIndex);
        }
        // A Span value names the owner's buffer directly, so a
        // shared element borrow through a temporary span
        // (`ref self.values.span()[1]`) is the owner's element
        // address, not a copy's.
        if (objectType && !mutableBorrow && objectType->name == "Span" &&
            !objectType->isView()) {
            return lowerExpr(sema, objectExpr, context, blockIndex);
        }
        return std::nullopt;
    };
    if (auto* member = dynamic_cast<const MemberExpr*>(expr)) {
        std::optional<MirValue> object = lowerObject(member->object.get());
        if (!object.has_value() || object->terminates) {
            return object;
        }
        const std::string result = context.tempName();
        appendInst(context, blockIndex, MirFieldInst{
            result, *object, member->member, viewType, true});
        MirValue placeValue{result, viewType, false};
        placeValue.placeKind =
            mutableBorrow ? MirPlaceKind::RefMut : MirPlaceKind::Ref;
        placeValue.useKind =
            mutableBorrow ? MirUseKind::BorrowMut : MirUseKind::Borrow;
        placeValue.borrowRootKey = object->bindingKey.empty()
            ? object->borrowRootKey
            : object->bindingKey;
        placeValue.borrowRootName = object->bindingKey.empty()
            ? object->borrowRootName
            : object->text;
        placeValue.borrowRootKind = object->bindingKey.empty()
            ? object->borrowRootKind
            : object->placeKind;
        placeValue.borrowPath = object->borrowPath.empty()
            ? member->member
            : object->borrowPath + "." + member->member;
        return placeValue;
    }
    if (auto* index = dynamic_cast<const IndexExpr*>(expr)) {
        std::optional<MirValue> object = lowerObject(index->object.get());
        if (!object.has_value() || object->terminates) {
            return object;
        }
        MirValue indexValue;
        const auto savedIndex =
            context.savedPlaceIndexes.find(index->index.get());
        if (savedIndex != context.savedPlaceIndexes.end()) {
            indexValue = savedIndex->second;
        } else {
            indexValue = lowerExpr(sema, index->index.get(), context, blockIndex);
            if (context.savingPlaceIndexes && !indexValue.terminates) {
                context.savedPlaceIndexes.emplace(
                    index->index.get(), indexValue);
            }
        }
        if (indexValue.terminates) {
            return indexValue;
        }
        const std::string result = context.tempName();
        appendInst(context, blockIndex, MirIndexInst{
            result, *object, indexValue, viewType, true});
        MirValue placeValue{result, viewType, false};
        placeValue.placeKind =
            mutableBorrow ? MirPlaceKind::RefMut : MirPlaceKind::Ref;
        placeValue.useKind =
            mutableBorrow ? MirUseKind::BorrowMut : MirUseKind::Borrow;
        placeValue.borrowRootKey = object->bindingKey.empty()
            ? object->borrowRootKey
            : object->bindingKey;
        placeValue.borrowRootName = object->bindingKey.empty()
            ? object->borrowRootName
            : object->text;
        placeValue.borrowRootKind = object->bindingKey.empty()
            ? object->borrowRootKind
            : object->placeKind;
        placeValue.borrowPath = object->borrowPath.empty()
            ? std::string("*")
            : object->borrowPath + ".*";
        return placeValue;
    }
    return std::nullopt;
}
MirValue lowerTupleExpr(
    const SemanticAnalyzer& sema,
    const TupleExpr* tuple, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    if (tuple->elements.empty()) {
        return MirValue{"unit", "Unit", true};
    }
    const std::string type = exprType(sema, expr);
    const std::string result = context.tempName();
    appendInst(context, blockIndex, MirBindingInst{false, result, type, std::nullopt});
    const MirValue object{result, type, false};
    for (size_t i = 0; i < tuple->elements.size(); ++i) {
        const MirValue element = lowerExpr(sema, tuple->elements[i].get(), context, blockIndex);
        if (element.terminates) {
            return element;
        }
        if (element.isUnit || element.type == "Unit") {
            continue;
        }
        MirStoreFieldInst storeField{object, std::to_string(i), element};
        if (const ResolvedType* tupleType = sema.lookupExprType(expr);
            tupleType && i < tupleType->params.size()) {
            storeField.plainCopyOut =
                sema.isPlainCopyType(tupleType->params[i]);
        }
        appendInst(context, blockIndex, std::move(storeField));
    }
    return object;
}

MirValue lowerArrayExpr(
    const SemanticAnalyzer& sema,
    const ArrayExpr* array, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const std::string type = exprType(sema, expr);
    if (array->isVec || array->isSet || array->isMap) {
        // Owned collection literal: elements (for a map,
        // flattened key/value pairs) are evaluated left to
        // right and move into the collection. Set/Map keep
        // insertion order; a duplicate set element keeps the
        // first and drops the incoming value once, a
        // duplicate map key replaces the value at its first
        // position and drops the incoming key once -- that
        // dedup is the backend's storage job, tracked here
        // by the exact Set.literal / Map.literal tag.
        const std::string tag = array->isVec ? "Vec.literal"
            : array->isSet ? "Set.literal"
                           : "Map.literal";
        std::vector<MirValue> elements;
        elements.reserve(array->elements.size());
        for (const auto& elementExpr : array->elements) {
            MirValue element = lowerExpr(sema, elementExpr.get(), context, blockIndex);
            if (element.terminates) {
                return element;
            }
            elements.push_back(std::move(element));
        }
        const std::string result = context.tempName();
        MirCallInst literal{
            result,
            tag,
            std::move(elements),
            type,
            std::optional<std::string>{tag},
            std::nullopt,
            std::nullopt,
            std::string{}};
        // Elements move into the collection (plain elements
        // copy).
        literal.argParamKinds.assign(
            literal.args.size(), MirPlaceKind::Owned);
        appendInst(context, blockIndex, std::move(literal));
        return MirValue{result, type, false};
    }
    const std::string result = context.tempName();
    appendInst(context, blockIndex, MirBindingInst{false, result, type, std::nullopt});
    const MirValue object{result, type, false};
    for (size_t i = 0; i < array->elements.size(); ++i) {
        const MirValue element = lowerExpr(sema, array->elements[i].get(), context, blockIndex);
        if (element.terminates) {
            return element;
        }
        MirStoreFieldInst storeField{object, std::to_string(i), element};
        if (const ResolvedType* arrayType = sema.lookupExprType(expr);
            arrayType && !arrayType->params.empty()) {
            storeField.plainCopyOut =
                sema.isPlainCopyType(arrayType->params.front());
        }
        appendInst(context, blockIndex, std::move(storeField));
    }
    return object;
}

MirValue lowerIfExpr(
    const SemanticAnalyzer& sema,
    const IfExpr* ifExpr, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const MirValue condition = lowerExpr(sema, ifExpr->condition.get(), context, blockIndex);
    if (condition.terminates) {
        return condition;
    }
    const std::string type = exprType(sema, expr);
    const bool hasResult = type != "Unit" && type != "Never" && type != "<unknown>";
    const std::string result = hasResult ? context.tempName() : std::string{};
    if (hasResult) {
        appendInst(context, blockIndex, MirBindingInst{true, result, type, std::nullopt});
    }

    const std::string thenLabel = context.blockName("if_then");
    const std::string elseLabel = ifExpr->elseBlock ? context.blockName("if_else") : std::string{};
    const bool thenTerminates = context.emitter->blockDefinitelyTerminates(ifExpr->thenBlock.get());
    const bool elseTerminates = ifExpr->elseBlock && context.emitter->blockDefinitelyTerminates(ifExpr->elseBlock.get());
    const bool needsJoin = !ifExpr->elseBlock || !thenTerminates || !elseTerminates;
    const std::string joinLabel = needsJoin ? context.blockName("if_join") : std::string{};
    appendInst(context, blockIndex, MirBranchInst{
        condition,
        thenLabel,
        ifExpr->elseBlock ? elseLabel : joinLabel});

    const bool thenContinues = lowerValueBlock(
        sema, context.ownership, ifExpr->thenBlock.get(), thenLabel, needsJoin ? joinLabel : std::string{},
        result, hasResult, context, *context.emitter);
    bool elseContinues = !ifExpr->elseBlock;
    if (ifExpr->elseBlock) {
        elseContinues = lowerValueBlock(
            sema, context.ownership, ifExpr->elseBlock.get(), elseLabel, needsJoin ? joinLabel : std::string{},
            result, hasResult, context, *context.emitter);
    }

    if (!thenContinues && !elseContinues) {
        return MirValue{"unit", type, true, true};
    }
    blockIndex = context.addBlock(joinLabel);
    MirValue resultValue{result, type, false};
    stampBorrowPlaceKind(resultValue, sema.lookupExprType(expr));
    return hasResult ? resultValue : MirValue{"unit", "Unit", true};
}

MirValue lowerPickExpr(
    const SemanticAnalyzer& sema,
    const PickExpr* pickExpr, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    if (pickExpr->branches.empty()) {
        throwMirInternal(pickExpr->span, "empty pick");
    }
    const MirValue value = lowerExpr(sema, pickExpr->value.get(), context, blockIndex);
    if (value.terminates) {
        return value;
    }
    const std::string type = exprType(sema, expr);
    const bool hasResult = type != "Unit" && type != "Never" && type != "<unknown>";
    const std::string result = hasResult ? context.tempName() : std::string{};
    if (hasResult) {
        appendInst(context, blockIndex, MirBindingInst{true, result, type, std::nullopt});
    }

    const auto* pickedType = sema.lookupExprType(pickExpr->value.get());
    // Single irrefutable branch: plain block, never a switch over
    // a non-choice (mirrors the statement form).
    if (pickExpr->branches.size() == 1 &&
        pickExpr->branches.front().tag == "_" &&
        !pickExpr->branches.front().tuplePattern) {
        const auto& branch = pickExpr->branches.front();
        const bool needsJoin =
            !context.emitter->blockDefinitelyTerminates(branch.body.get());
        const std::string branchLabel = context.blockName("pick_irrefutable");
        const std::string joinLabel = needsJoin ? context.blockName("pick_join") : std::string{};
        if (branch.pattern && branch.pattern->kind == PickPatternKind::Wildcard &&
            pickedType && !pickedType->isView() &&
            sema.lookupChoiceForType(*pickedType) != nullptr &&
            pickTypeContainsOwned(sema, *pickedType)) {
            // The catch-all discards an owned scrutinee; ownership
            // consumed it, so drop it here exactly once. A
            // borrowed scrutinee drops nothing: its owner
            // still holds the payload.
            appendDropForValue(context, blockIndex, value.text, *pickedType, value.bindingKey);
        }
        appendInst(context, blockIndex, MirGotoInst{branchLabel});
        const bool branchContinues = lowerValueBlock(
            sema,
            context.ownership,
            branch.body.get(),
            branchLabel,
            needsJoin ? joinLabel : std::string{},
            result,
            hasResult,
            context,
            *context.emitter);
        if (!branchContinues) {
            return MirValue{"unit", type, true, true};
        }
        blockIndex = context.addBlock(joinLabel);
        MirValue resultValue{result, type, false};
        stampBorrowPlaceKind(resultValue, sema.lookupExprType(expr));
        return hasResult ? resultValue : MirValue{"unit", "Unit", true};
    }
    const bool needsDecisionTree = pickedType && std::any_of(
        pickExpr->branches.begin(), pickExpr->branches.end(),
        [&](const PickBranch& branch) {
            return pickPatternHasNested(branch.pattern.get()) ||
                (branch.pattern && branch.pattern->kind == PickPatternKind::Wildcard &&
                 !pickedType->isView() &&
                 pickTypeContainsOwned(sema, *pickedType));
        });
    if (needsDecisionTree) {
        const bool needsJoin = std::any_of(
            pickExpr->branches.begin(), pickExpr->branches.end(),
            [&](const PickBranch& branch) {
                return !context.emitter->blockDefinitelyTerminates(branch.body.get());
            });
        const std::string joinLabel = needsJoin ? context.blockName("pick_join") : std::string{};
        const bool anyBranchContinues = lowerPickDecisionTree(
            sema, context, blockIndex, value, *pickedType, pickExpr->branches,
            [&](const BlockStmt* body, const std::string& label) {
                return lowerValueBlock(
                    sema, context.ownership, body, label,
                    needsJoin ? joinLabel : std::string{}, result, hasResult, context,
                    *context.emitter);
            });
        if (!anyBranchContinues) {
            return MirValue{"unit", type, true, true};
        }
        blockIndex = context.addBlock(joinLabel);
        MirValue resultValue{result, type, false};
        stampBorrowPlaceKind(resultValue, sema.lookupExprType(expr));
        return hasResult ? resultValue : MirValue{"unit", "Unit", true};
    }
    if (pickedType && pickedType->name == "Tuple") {
        const auto& branch = pickExpr->branches.front();
        if (branch.tuplePattern) {
            lowerTuplePickPattern(branch.tuplePattern, value, *pickedType, context, blockIndex);
        }

        const bool needsJoin = !context.emitter->blockDefinitelyTerminates(branch.body.get());
        const std::string branchLabel = context.blockName("pick_tuple");
        const std::string joinLabel = needsJoin ? context.blockName("pick_join") : std::string{};
        appendInst(context, blockIndex, MirGotoInst{branchLabel});
        const bool branchContinues = lowerValueBlock(
            sema,
            context.ownership,
            branch.body.get(),
            branchLabel,
            needsJoin ? joinLabel : std::string{},
            result,
            hasResult,
            context,
            *context.emitter);
        if (!branchContinues) {
            return MirValue{"unit", type, true, true};
        }
        blockIndex = context.addBlock(joinLabel);
        MirValue resultValue{result, type, false};
        stampBorrowPlaceKind(resultValue, sema.lookupExprType(expr));
        return hasResult ? resultValue : MirValue{"unit", "Unit", true};
    }

    const bool needsJoin = std::any_of(pickExpr->branches.begin(), pickExpr->branches.end(), [&](const PickBranch& branch) {
        return !context.emitter->blockDefinitelyTerminates(branch.body.get());
    });
    const std::string joinLabel = needsJoin ? context.blockName("pick_join") : std::string{};
    std::vector<MirPickCase> cases;
    cases.reserve(pickExpr->branches.size());
    for (size_t branchIndex = 0; branchIndex < pickExpr->branches.size(); ++branchIndex) {
        const auto& branch = pickExpr->branches[branchIndex];
        auto [bindings, bindingKeys] = flatPickCaseBindings(branch);
        MirPickCase pickCase{
            branch.tag, std::move(bindings), context.blockName("pick_" + branch.tag),
            std::move(bindingKeys)};
        pickCase.bindingPlaceKinds =
            flatPickCaseBindingKinds(sema, pickedType, branch);
        pickCase.bindingBorrowed =
            flatPickCaseBindingBorrowed(sema, pickedType, branch);
        pickCase.consumesScrutinee = !pickedType ||
            pickBranchConsumesScrutinee(
                sema, *pickedType, pickExpr->branches, branchIndex);
        cases.push_back(std::move(pickCase));
    }
    MirPickInst pickInst{value, cases};
    pickInst.consumesScrutinee = pickedType &&
        pickConsumesScrutinee(sema, *pickedType, pickExpr->branches);
    appendInst(context, blockIndex, std::move(pickInst));
    bool anyBranchContinues = false;
    for (size_t i = 0; i < pickExpr->branches.size(); ++i) {
        anyBranchContinues = lowerValueBlock(
            sema, context.ownership, pickExpr->branches[i].body.get(), cases[i].targetLabel,
            needsJoin ? joinLabel : std::string{}, result, hasResult, context, *context.emitter) || anyBranchContinues;
    }

    if (!anyBranchContinues) {
        return MirValue{"unit", type, true, true};
    }
    blockIndex = context.addBlock(joinLabel);
    MirValue resultValue{result, type, false};
    stampBorrowPlaceKind(resultValue, sema.lookupExprType(expr));
    return hasResult ? resultValue : MirValue{"unit", "Unit", true};
}

} // namespace mir_detail

} // namespace claw::frontend
