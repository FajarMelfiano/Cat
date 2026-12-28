#include "claw_ir/mir/mir_internal.h"
#include "claw_ir/mir/mir_expressions_internal.h"


#include <algorithm>
#include <limits>
#include <utility>

namespace claw::frontend {

using namespace mir_detail;

namespace mir_detail {

MirValue lowerIdentExpr(
    const SemanticAnalyzer& sema,
    const IdentExpr* ident, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    if (const auto ctorIt = sema.result().choiceConstructors.find(ident);
        ctorIt != sema.result().choiceConstructors.end()) {
        const std::string result = context.tempName();
        MirChoiceMakeInst choice{
            result,
            ctorIt->second.resultType.describeQualified(),
            ctorIt->second.variantName,
            {}};
        choice.borrowCarrierResult =
            typeCarriesBorrow(ctorIt->second.resultType);
        appendInst(context, blockIndex, std::move(choice));
        MirValue resultValue{result, exprType(sema, expr), false};
        stampBorrowPlaceKind(
            resultValue, &ctorIt->second.resultType);
        return resultValue;
    }
    MirValue identValue{ident->name, exprType(sema, expr), false, false,
                        ident->backendBindingKey};
    identValue.placeKind = mirPlaceKind(sema.lookupExprType(expr));
    // A consuming use of this identifier moves the value out;
    // ownership recorded the drop-flag clear at exactly this
    // expression.
    appendDropFlagClears(context, blockIndex, expr);
    return identValue;
}

MirValue lowerMemberExpr(
    const SemanticAnalyzer& sema,
    const MemberExpr* member, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const MirValue object = lowerExpr(sema, member->object.get(), context, blockIndex);
    if (object.terminates) {
        return object;
    }
    const std::string type = exprType(sema, expr);
    const ResolvedType* resultResolvedType = sema.lookupExprType(expr);
    const ResolvedType* objectResolvedType = sema.lookupExprType(member->object.get());
    std::vector<MirTemporaryDrop> borrowedOwners = object.borrowedOwners;
    if (objectResolvedType && objectResolvedType->name != "Arena" && objectResolvedType->name != "Pool" &&
        hasOwnedTupleField(*objectResolvedType) && !object.projectionBorrow &&
        !sema.isPlaceExpression(member->object.get())) {
        appendUniqueTemporaryDrop(
            borrowedOwners,
            MirTemporaryDrop{object.text, objectResolvedType->describeQualified(), object.bindingKey});
    }
    if (type == "Unit") {
        appendTemporaryDrops(context, blockIndex, borrowedOwners);
        return MirValue{"unit", "Unit", true};
    }
    const std::string result = context.tempName();
    MirFieldInst field{result, object, member->member, type};
    field.borrowResult = resultResolvedType &&
        typeMayCarryProvenance(*resultResolvedType);
    appendInst(context, blockIndex, std::move(field));
    if (resultResolvedType &&
        (hasBorrowedStorage(*resultResolvedType) ||
         hasOwnedTupleField(*resultResolvedType))) {
        // An owned field projection borrows the owner's
        // storage: defer temporary-owner drops to the
        // projection's last use instead of dropping the owner
        // here and the shallow field copy again later.
        MirValue resultValue{result, type, false};
        resultValue.borrowedOwners = std::move(borrowedOwners);
        resultValue.projectionBorrow =
            hasOwnedTupleField(*resultResolvedType);
        stampBorrowRoot(resultValue, object, member->member);
        stampBorrowPlaceKind(resultValue, resultResolvedType);
        return resultValue;
    }
    appendTemporaryDrops(context, blockIndex, borrowedOwners);
    MirValue resultValue{result, type, false};
    stampBorrowRoot(resultValue, object, member->member);
    stampBorrowPlaceKind(resultValue, resultResolvedType);
    return resultValue;
}

MirValue lowerIndexExpr(
    const SemanticAnalyzer& sema,
    const IndexExpr* index, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const MirValue object = lowerExpr(sema, index->object.get(), context, blockIndex);
    if (object.terminates) {
        return object;
    }
    const MirValue indexValue = lowerExpr(sema, index->index.get(), context, blockIndex);
    if (indexValue.terminates) {
        return indexValue;
    }
    const std::string result = context.tempName();
    const std::string type = exprType(sema, expr);
    const ResolvedType* objectResolvedType = sema.lookupExprType(index->object.get());
    const ResolvedType* resultResolvedType = sema.lookupExprType(expr);
    std::vector<MirTemporaryDrop> borrowedOwners = object.borrowedOwners;
    for (const auto& owner : indexValue.borrowedOwners) {
        appendUniqueTemporaryDrop(borrowedOwners, owner);
    }
    if (objectResolvedType && objectResolvedType->name != "Arena" && objectResolvedType->name != "Pool" && hasOwnedTupleField(*objectResolvedType) &&
        !object.projectionBorrow &&
        !sema.isPlaceExpression(index->object.get())) {
        appendUniqueTemporaryDrop(borrowedOwners, MirTemporaryDrop{object.text, objectResolvedType->describeQualified(), object.bindingKey});
    }
    MirIndexInst indexInst{result, object, indexValue, type};
    indexInst.borrowResult = resultResolvedType &&
        typeMayCarryProvenance(*resultResolvedType);
    appendInst(context, blockIndex, std::move(indexInst));
    if (resultResolvedType &&
        (hasBorrowedStorage(*resultResolvedType) ||
         hasOwnedTupleField(*resultResolvedType))) {
        // An owned element projection borrows the owner's
        // storage (indexing does not move out): defer
        // temporary-owner drops to the projection's last use
        // instead of dropping the owner here and the shallow
        // element copy again later.
        MirValue resultValue{result, type, false};
        resultValue.borrowedOwners = std::move(borrowedOwners);
        resultValue.projectionBorrow =
            hasOwnedTupleField(*resultResolvedType);
        stampBorrowRoot(resultValue, object, "*");
        stampBorrowPlaceKind(resultValue, resultResolvedType);
        return resultValue;
    }
    appendTemporaryDrops(context, blockIndex, borrowedOwners);
    MirValue resultValue{result, type, false};
    stampBorrowRoot(resultValue, object, "*");
    stampBorrowPlaceKind(resultValue, resultResolvedType);
    return resultValue;
}

MirValue lowerBorrowExpr(
    const SemanticAnalyzer& sema,
    const BorrowExpr* borrow, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    if (auto place = lowerBorrowPlace(
            sema, borrow->target.get(), exprType(sema, expr), context,
            blockIndex, borrow->isMutable);
        place.has_value()) {
        return *place;
    }
    MirValue lowered = lowerExpr(sema, borrow->target.get(), context, blockIndex);
    lowered.type = exprType(sema, expr);
    // Explicit borrow of the target place: the value still names
    // the owner binding, and useKind records that this operand
    // borrows it instead of moving it.
    lowered.useKind = borrow->isMutable ? MirUseKind::BorrowMut
                                        : MirUseKind::Borrow;
    const ResolvedType* targetType = sema.lookupExprType(borrow->target.get());
    if (targetType && targetType->name != "Arena" && targetType->name != "Pool" && hasOwnedTupleField(*targetType) &&
        !lowered.projectionBorrow &&
        !sema.isPlaceExpression(borrow->target.get())) {
        appendUniqueTemporaryDrop(
            lowered.borrowedOwners,
            MirTemporaryDrop{lowered.text, targetType->describeQualified(), lowered.bindingKey});
    }
    return lowered;
}

MirValue lowerUnaryExpr(
    const SemanticAnalyzer& sema,
    const UnaryExpr* unary, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const MirValue operand = lowerExpr(sema, unary->operand.get(), context, blockIndex);
    if (operand.terminates) {
        return operand;
    }
    const std::string result = context.tempName();
    const std::string type = exprType(sema, expr);
    appendInst(context, blockIndex, MirUnaryInst{
        result, unary->op, operand, type,
        overflowCheckForUnary(unary->op, operand.type, type)});
    appendTemporaryDrops(context, blockIndex, operand.borrowedOwners);
    return MirValue{result, type, false};
}

MirValue lowerIsExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    FunctionLoweringContext& context, size_t& blockIndex) {
    // `value is variant` lowers to the same pick/switch the
    // frontend already validates: the named variant stores
    // true, the catch-all stores false. No payload is bound
    // and the choice value is not consumed.
    const MirValue left = lowerExpr(sema, binary->left.get(), context, blockIndex);
    if (left.terminates) {
        return left;
    }
    const auto* variantIdent =
        dynamic_cast<const IdentExpr*>(binary->right.get());
    const std::string variantName =
        variantIdent ? variantIdent->name : std::string{};
    const std::string result = context.tempName();
    appendInst(context, blockIndex, MirBindingInst{true, result, "Bool", std::nullopt});
    const std::string trueLabel = context.blockName("is_" + variantName);
    const std::string falseLabel = context.blockName("is_other");
    const std::string mergeLabel = context.blockName("is_merge");
    std::vector<MirPickCase> cases;
    cases.push_back(MirPickCase{variantName, {}, trueLabel, {}});
    cases.push_back(MirPickCase{"_", {}, falseLabel, {}});
    appendInst(context, blockIndex, MirPickInst{left, cases});
    const size_t trueIndex = context.addBlock(trueLabel);
    const size_t falseIndex = context.addBlock(falseLabel);
    const size_t mergeIndex = context.addBlock(mergeLabel);
    appendInst(context, trueIndex,
               MirStoreInst{result, MirValue{"true", "Bool", false}});
    appendInst(context, trueIndex, MirGotoInst{mergeLabel});
    appendInst(context, falseIndex,
               MirStoreInst{result, MirValue{"false", "Bool", false}});
    appendInst(context, falseIndex, MirGotoInst{mergeLabel});
    blockIndex = mergeIndex;
    return MirValue{result, "Bool", false};
}

MirValue lowerLogicExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    FunctionLoweringContext& context, size_t& blockIndex) {
    const MirValue left = lowerExpr(sema, binary->left.get(), context, blockIndex);
    if (left.terminates) {
        return left;
    }
    const std::string result = context.tempName();
    appendInst(context, blockIndex, MirBindingInst{true, result, "Bool", std::nullopt});

    const std::string rightLabel = context.blockName("logic_rhs");
    const std::string shortLabel = context.blockName("logic_short");
    const std::string mergeLabel = context.blockName("logic_merge");
    const std::string trueLabel = binary->op == "and" ? rightLabel : shortLabel;
    const std::string falseLabel = binary->op == "and" ? shortLabel : rightLabel;
    appendInst(context, blockIndex, MirBranchInst{left, trueLabel, falseLabel});

    const size_t rightIndex = context.addBlock(rightLabel);
    const size_t shortIndex = context.addBlock(shortLabel);
    const size_t mergeIndex = context.addBlock(mergeLabel);
    appendInst(context, shortIndex, MirStoreInst{result, MirValue{binary->op == "or" ? "true" : "false", "Bool", false}});
    appendInst(context, shortIndex, MirGotoInst{mergeLabel});

    size_t rightBlockIndex = rightIndex;
    const MirValue right = lowerExpr(sema, binary->right.get(), context, rightBlockIndex);
    if (!right.terminates) {
        appendInst(context, rightBlockIndex, MirStoreInst{result, right});
        appendInst(context, rightBlockIndex, MirGotoInst{mergeLabel});
    }
    blockIndex = mergeIndex;
    return MirValue{result, "Bool", false};
}

MirValue lowerOperatorMethodExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    const Expr* expr, const std::string& opMethod,
    const std::string& fullMethodName,
    const FunctionSignature* opSignature,
    FunctionLoweringContext& context, size_t& blockIndex) {
    const MirValue left = lowerExpr(sema, binary->left.get(), context, blockIndex);
    if (left.terminates) {
        return left;
    }
    const MirValue right = lowerExpr(sema, binary->right.get(), context, blockIndex);
    if (right.terminates) {
        return right;
    }
    std::string result = context.tempName();
    const std::string type = exprType(sema, expr);
    const bool negate = binary->op == "!=";
    const bool ordering = opMethod == "compare";
    const std::string callType = ordering ? "Int32" : type;
    // A bound dispatch or a generic implementation
    // lowers exactly like the explicit generic method
    // call: receiver in builtinReceiver, the explicit
    // operand as the one argument, contract stamps
    // for monomorphization to resolve the one
    // admitted implementation after substitution. A
    // concrete implementation is a direct call with
    // both operands as arguments.
    const bool genericDispatch =
        opSignature &&
        ((opSignature->identity.empty() &&
          !opSignature->contractName.empty()) ||
         !opSignature->typeParams.empty());
    std::vector<MirValue> args =
        genericDispatch ? std::vector<MirValue>{right}
                        : std::vector<MirValue>{left, right};
    MirCallInst opCall{
        result, fullMethodName, std::move(args), callType,
        genericDispatch
            ? std::optional<std::string>("Generic.method")
            : std::nullopt,
        std::nullopt,
        genericDispatch
            ? std::optional<MirValue>(left)
            : std::nullopt,
        opSignature ? opSignature->identity : std::string{}};
    if (opSignature) {
        if (genericDispatch) {
            opCall.contractName = opSignature->contractName;
            opCall.contractIdentity =
                opSignature->contractIdentity;
            opCall.receiverParamKind =
                opSignature->receiverType.has_value()
                    ? mirPlaceKind(
                          &*opSignature->receiverType)
                    : MirPlaceKind::Unknown;
            if (!opSignature->paramTypes.empty()) {
                opCall.argParamKinds.push_back(mirPlaceKind(
                    &opSignature->paramTypes.front()));
            }
        } else {
            opCall.argParamKinds.push_back(
                opSignature->receiverType.has_value()
                    ? mirPlaceKind(&*opSignature->receiverType)
                    : MirPlaceKind::Unknown);
            if (!opSignature->paramTypes.empty()) {
                opCall.argParamKinds.push_back(
                    mirPlaceKind(&opSignature->paramTypes.front()));
            }
        }
    }
    // An operator is an implicit method call, so a
    // borrow-carrying result (`a + b -> Str/Span/
    // Maybe[Span]/Result[ref T, ArenaError]`) carries
    // the same provenance stamps as the explicit call:
    // the body-proven or derived source operand (0 is
    // the receiver, 1 the argument), a proven static
    // result, or the candidate may-set of both
    // borrow-typed operands when no source is proven.
    // Without any stamp the result was unknown in the
    // MIR gate: mutating the source owner under the
    // result passed `check`, and rebinding a carrier
    // from an operator result kept its previous owner
    // bound forever.
    const ResolvedType* operatorResultType =
        sema.lookupExprType(expr);
    const bool operatorCarriesBorrow =
        operatorResultType &&
        typeCarriesBorrow(*operatorResultType) &&
        !negate && !ordering;
    std::optional<size_t> operatorSource;
    if (operatorCarriesBorrow && opSignature) {
        const bool sourceProven =
            opSignature->viewReturnSourceProven &&
            opSignature->hasViewReturnSourceSummary();
        if (sourceProven &&
            opSignature->viewReturnSources().empty()) {
            opCall.borrowStaticResult = true;
        } else if (sourceProven) {
            // The whole proven may-set: both operands,
            // one, or (above) none. A generic dispatch
            // names the receiver through
            // borrowFromReceiver and the explicit
            // operand as argument 0, like the explicit
            // generic method call; a direct call names
            // operand indices into its two arguments.
            for (const size_t source :
                 opSignature->viewReturnSources()) {
                if (source >= 2) {
                    continue;
                }
                std::vector<std::string> joinedPaths;
                if (const auto paths =
                        opSignature->viewReturnSourcePaths
                            .find(source);
                    paths != opSignature
                                 ->viewReturnSourcePaths
                                 .end()) {
                    for (const auto& path : paths->second) {
                        std::string text;
                        for (const std::string& step :
                             path) {
                            if (!text.empty()) text += ".";
                            text +=
                                step == "[]" ? "*" : step;
                        }
                        joinedPaths.push_back(
                            std::move(text));
                    }
                }
                if (genericDispatch && source == 0) {
                    opCall.borrowFromReceiver = true;
                    opCall.borrowReceiverPaths =
                        std::move(joinedPaths);
                } else {
                    const size_t argIndex =
                        genericDispatch ? source - 1
                                        : source;
                    opCall.borrowSourceArgs.push_back(
                        argIndex);
                    if (!joinedPaths.empty()) {
                        opCall.borrowSourcePaths[argIndex] =
                            std::move(joinedPaths);
                    }
                }
            }
            if (!opCall.borrowSourceArgs.empty()) {
                opCall.borrowSourceArg =
                    opCall.borrowSourceArgs.front();
            }
            if (opSignature->viewReturnSources().size() ==
                1) {
                operatorSource =
                    *opSignature->viewReturnSources().begin();
            }
        } else {
            // Unproven (bound dispatch inside the
            // generic definition): the candidate
            // may-set of both borrow-typed operands.
            opCall.borrowFromCandidateInputs = true;
        }
    }
    appendInst(context, blockIndex, std::move(opCall));
    if (negate) {
        const std::string negated = context.tempName();
        appendInst(context, blockIndex,
            MirUnaryInst{negated, "not", MirValue{result, "Bool", false}, "Bool"});
        result = negated;
    } else if (ordering) {
        const std::string compared = context.tempName();
        appendInst(context, blockIndex,
            MirBinaryInst{compared, binaryOpName(binary->op, binary->span),
                MirValue{result, "Int32", false}, MirValue{"0", "Int32", false}, "Bool"});
        result = compared;
    }
    std::vector<MirTemporaryDrop> borrowedOwners = left.borrowedOwners;
    for (const auto& owner : right.borrowedOwners) {
        appendUniqueTemporaryDrop(borrowedOwners, owner);
    }
    const ResolvedType* resultResolvedType = sema.lookupExprType(expr);
    if (resultResolvedType && hasBorrowedStorage(*resultResolvedType)) {
        MirValue resultValue{result, type, false};
        resultValue.borrowedOwners = std::move(borrowedOwners);
        stampBorrowPlaceKind(resultValue, resultResolvedType);
        if (operatorSource.has_value()) {
            const MirValue& source =
                *operatorSource == 0 ? left : right;
            resultValue.borrowRootKey =
                source.bindingKey.empty()
                    ? source.borrowRootKey
                    : source.bindingKey;
            resultValue.borrowRootName =
                !source.bindingKey.empty()
                    ? source.text
                    : (source.borrowRootName.empty()
                           ? source.text
                           : source.borrowRootName);
            resultValue.borrowRootKind =
                source.bindingKey.empty()
                    ? source.borrowRootKind
                    : source.placeKind;
            resultValue.borrowPath = source.borrowPath;
        }
        return resultValue;
    }
    appendTemporaryDrops(context, blockIndex, borrowedOwners);
    MirValue resultValue{result, type, false};
    stampBorrowPlaceKind(resultValue, resultResolvedType);
    return resultValue;
}

MirValue lowerBinaryExpr(
    const SemanticAnalyzer& sema,
    const BinaryExpr* binary, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    auto getOpMethod = [](const std::string& op) -> std::string {
        if (op == "+") return "add";
        if (op == "-") return "sub";
        if (op == "*") return "mul";
        if (op == "/") return "div";
        if (op == "==" || op == "!=") return "equal";
        if (op == "<" || op == ">" || op == "<=" || op == ">=") return "compare";
        return "";
    };

    std::string opMethod = getOpMethod(binary->op);
    // Method registry keys are bare "Type.method"; the qualified
    // IR type spelling must not leak into the lookup, and the
    // signature's receiver identity must match the operand's
    // nominal identity so a same-named shape from another module
    // never inherits this module's operator.
    const ResolvedType* leftResolvedType = sema.lookupExprType(binary->left.get());
    std::string leftTypeName = leftResolvedType ? leftResolvedType->name : std::string{};
    std::string fullMethodName = leftTypeName + "." + opMethod;
    // The signature semantic analysis recorded for this
    // expression wins: it is specialized at the
    // instantiation, and a bound operator on a type
    // parameter (`x + other` with `T: Adder`) has no
    // `Type.method` registry entry at all -- without it
    // the operator fell through to a plain binary
    // instruction with no dispatch and no provenance.
    const FunctionSignature* opSignature =
        opMethod.empty() ? nullptr
                         : sema.lookupOperatorSignature(binary);
    if (!opSignature && !opMethod.empty()) {
        opSignature = sema.lookupFunctionSignature(fullMethodName);
        if (opSignature && leftResolvedType &&
            !leftResolvedType->nominalIdentity.empty() &&
            opSignature->receiverType.has_value() &&
            !opSignature->receiverType->nominalIdentity.empty() &&
            leftResolvedType->nominalIdentity !=
                opSignature->receiverType->nominalIdentity) {
            opSignature = nullptr;
        }
    }

    if (binary->op == "is") {
        return lowerIsExpr(sema, binary, context, blockIndex);
    }

    if (binary->op == "and" || binary->op == "or") {
        return lowerLogicExpr(sema, binary, context, blockIndex);
    }

    if (!opMethod.empty() && opSignature) {
        return lowerOperatorMethodExpr(
            sema, binary, expr, opMethod, fullMethodName,
            opSignature, context, blockIndex);
    }

    const MirValue left = lowerExpr(sema, binary->left.get(), context, blockIndex);
    if (left.terminates) {
        return left;
    }
    const MirValue right = lowerExpr(sema, binary->right.get(), context, blockIndex);
    if (right.terminates) {
        return right;
    }
    const std::string result = context.tempName();
    const std::string type = exprType(sema, expr);
    const std::string opName = binaryOpName(binary->op, binary->span);
    appendInst(context, blockIndex, MirBinaryInst{
        result, opName, left, right, type,
        overflowCheckForBinary(opName, type)});
    std::vector<MirTemporaryDrop> borrowedOwners = left.borrowedOwners;
    for (const auto& owner : right.borrowedOwners) {
        appendUniqueTemporaryDrop(borrowedOwners, owner);
    }
    const ResolvedType* resultResolvedType = sema.lookupExprType(expr);
    if (resultResolvedType && hasBorrowedStorage(*resultResolvedType)) {
        MirValue resultValue{result, type, false};
        resultValue.borrowedOwners = std::move(borrowedOwners);
        return resultValue;
    }
    appendTemporaryDrops(context, blockIndex, borrowedOwners);
    return MirValue{result, type, false};
}

MirValue lowerShapeInitExpr(
    const SemanticAnalyzer& sema,
    const ShapeInitExpr* shapeInit, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex) {
    const std::string type = exprType(sema, expr);
    const std::string result = context.tempName();
    appendInst(context, blockIndex, MirBindingInst{false, result, type, std::nullopt});
    MirValue object{result, type, false};
    stampBorrowPlaceKind(object, sema.lookupExprType(expr));
    for (const auto& field : shapeInit->fields) {
        const MirValue fieldValue = lowerExpr(sema, field.value.get(), context, blockIndex);
        if (fieldValue.terminates) {
            return fieldValue;
        }
        MirStoreFieldInst storeField{object, field.name, fieldValue};
        if (const ResolvedType* shapeType = sema.lookupExprType(expr)) {
            if (const auto declared =
                    sema.declaredFieldType(*shapeType, field.name)) {
                storeField.plainCopyOut =
                    sema.isPlainCopyType(*declared);
            }
        }
        appendInst(context, blockIndex, std::move(storeField));
    }
    return object;
}

} // namespace mir_detail

} // namespace claw::frontend
