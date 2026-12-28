#include "claw_semantic/type_checking/sema/sema_internal.h"
#include "claw_semantic/type_checking/builtin_methods.h"
#include "claw_semantic/type_checking/choice_utils.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"
#include "claw_frontend/ast/builtin_type_names.h"

#include <algorithm>
#include <functional>
#include <cstddef>
#include <functional>
#include <unordered_set>

namespace claw::frontend {

using namespace numeric_literals;
using namespace sema_detail;
namespace {

// Full spelling of a parsed `as` cast target for diagnostics, so a
// rejected `value as ref Int64` names what was written instead of
// the bare type name the parser used to keep.
std::string castTargetSpelling(const TypeNode& target) {
    std::string text;
    if (!target.viewKind.empty()) {
        text += target.viewKind;
        if (!target.viewScope.empty()) {
            text += "[" + target.viewScope + "]";
        }
        text += " ";
    }
    if (target.isRawForeign) {
        text += "raw ";
    }
    if (target.isTuple) {
        text += "(";
        for (size_t i = 0; i < target.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += castTargetSpelling(*target.params[i]);
        }
        return text + ")";
    }
    if (target.isFnType) {
        text += "fn(";
        for (size_t i = 0; i < target.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += castTargetSpelling(*target.params[i]);
        }
        text += ")";
        if (target.fnReturnType) {
            text += " -> " + castTargetSpelling(*target.fnReturnType);
        }
        return text;
    }
    text += target.name;
    if (!target.params.empty()) {
        text += "[";
        for (size_t i = 0; i < target.params.size(); ++i) {
            if (i != 0) {
                text += ", ";
            }
            text += castTargetSpelling(*target.params[i]);
        }
        text += "]";
    }
    return text;
}

} // namespace

bool SemanticAnalyzer::analyzeBorrowExpr(
    BorrowExpr* borrow, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    ResolvedType targetType;
    bool bareTarget = false;
    if (expectedType &&
        (expectedType->viewKind == "ref" ||
         expectedType->viewKind == "ref mut") &&
        !bareCaseNamesInExpectedPosition(borrow->target.get())
             .empty() &&
        !bareCaseExprShadowed(borrow->target.get())) {
        // An expected `ref T` determines the target case;
        // the temporary-borrow diagnostic below still
        // applies to the constructed value.
        ResolvedType referent = *expectedType;
        referent.viewKind.clear();
        referent.viewScope.clear();
        referent.scopeName.clear();
        targetType = analyzeExpr(borrow->target.get(), &referent);
        bareTarget = true;
    } else {
        bareTarget = analyzeBareCaseOperand(
            borrow->target.get(), targetType,
            "a borrow target must be named storage, which "
            "selects none of the candidates");
        if (!bareTarget) {
            targetType = analyzeExpr(borrow->target.get());
        }
    }
    const bool borrowAmbiguous =
        bareTarget && targetType.isUnknown();
    if (bareTarget && !borrowAmbiguous) {
        // A constructed case is a temporary, however unique
        // its owner: `ref green` borrows nothing named.
        reportError(
            borrow,
            "Borrow target must be a named variable, field, or element, not a temporary or "
            "computed value. Hint: bind the value to a local variable first, then borrow "
            "that variable.", "CAT0114");
    }
    const bool addressable =
        dynamic_cast<IdentExpr*>(borrow->target.get()) ||
        dynamic_cast<MemberExpr*>(borrow->target.get()) ||
        dynamic_cast<IndexExpr*>(borrow->target.get());

    if (!addressable && !bareTarget) {
        reportError(
            borrow,
            "Borrow target must be a named variable, field, or element, not a temporary or "
            "computed value. Hint: bind the value to a local variable first, then borrow "
            "that variable.", "CAT0114");
    }
    if (targetType.isOpaqueExternal()) {
        reportError(borrow->target.get(), opaqueExternalValueUseMessage(targetType, "borrow target"), "CAT0115");
    }
    if (auto* index = dynamic_cast<IndexExpr*>(borrow->target.get())) {
        if (const auto* objectType = lookupExprType(index->object.get())) {
            if (objectType->name == "Vec") {
                reportError(borrow, "Direct element borrows from Vec are forbidden. Borrow through `.span()` first.", "CAT0114");
            }
        }
    }
    if (borrow->isMutable && !bareTarget &&
        !canBorrowExprAsRefMut(borrow->target.get())) {
        // Name the actual reason: an immutable `val`, a read-only
        // `ref` view that cannot be upgraded, or non-mutable storage.
        std::string message;
        const auto* targetIdent = dynamic_cast<const IdentExpr*>(borrow->target.get());
        const auto targetSym = targetIdent ? lookupSymbol(targetIdent->name) : nullptr;
        if (targetSym && targetSym->type.isView() && targetSym->type.viewKind == "ref") {
            message = "Cannot create `ref mut` borrow of '" + targetIdent->name +
                "' because '" + targetIdent->name +
                "' is a read-only `ref` view. Hint: declare the parameter or binding as "
                "`ref mut` at the source if mutation through it is intended.";
        } else if (targetSym && targetSym->kind == SymbolKind::Variable && !targetSym->isMutable) {
            message = "Cannot create `ref mut` borrow of '" + targetIdent->name +
                "' because '" + targetIdent->name +
                "' is immutable (`val`). Hint: declare it with `var` if it must be mutated "
                "through a borrow, or use `ref` for read-only access.";
        } else if (targetType.name == "Tuple" || targetType.name == "Array" ||
                   targetType.name == "Range") {
            message = "Cannot create `ref mut` borrow of a " + targetType.describeDiagnostic() +
                " value yet. Hint: borrow a field or element instead, wrap the value in "
                "a shape and borrow `ref mut` of the shape, or return the updated value.";
        } else {
            message = "Cannot create `ref mut` borrow here because the target is not mutable "
                "storage. Hint: borrow a `var` variable, a field of a `var` shape, or pass "
                "an existing `ref mut` view along.";
        }
        reportError(borrow, message, "CAT0114");
    }
    if (!borrow->scopeName.empty() && !isNamedScopeActive(borrow->scopeName)) {
        reportError(borrow, "Scope `" + borrow->scopeName + "` is not active here.", "CAT0114");
    }
    if (!borrow->scopeName.empty()) {
        ResolvedType scopedType = targetType;
        scopedType.viewKind = "ref";
        scopedType.viewScope = borrow->scopeName;
        scopedType.category = TypeCategory::View;
        validateScopedViewType(scopedType, borrow, "borrow expressions");
        validateScopedBorrowSource(borrow->target.get(), scopedType, borrow, "borrow expression");
    }

    if (borrowAmbiguous) {
        // One ambiguous root already reported; an unknown
        // view type here would cascade a temporary-view
        // error at the binding.
        type = makeUnknownType();
    } else {
        type = targetType;
        type.viewKind = borrow->isMutable ? "ref mut" : "ref";
        type.viewScope = borrow->scopeName;
        type.category = TypeCategory::View;
    }
    return false;
}

bool SemanticAnalyzer::analyzeUnaryExpr(
    UnaryExpr* unary, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    const auto* negatedIntegerLiteral = dynamic_cast<IntExpr*>(unary->operand.get());
    const bool allowNegativeMagnitude = unary->op == "-" && negatedIntegerLiteral;
    // Auto-deref: `-value`, `~value`, `not flag` read through a
    // plain-scalar borrow; there is no `*` operator in Cat.
    SourceSpan negatedSpan;
    if (allowNegativeMagnitude && unary->span.line == negatedIntegerLiteral->span.line &&
        negatedIntegerLiteral->span.column >= unary->span.column) {
        negatedSpan = unary->span;
        negatedSpan.length = negatedIntegerLiteral->span.column -
                             unary->span.column + negatedIntegerLiteral->span.length;
    }
    ResolvedType rawOperandType;
    if (unary->op != "not" && expectedType &&
        !expectedType->isUnknown() &&
        !bareCaseNamesInExpectedPosition(unary->operand.get())
             .empty() &&
        !bareCaseExprShadowed(unary->operand.get())) {
        // A suppressed/expected analysis of the unary
        // construct itself (`-off` against `Flag[T]` from
        // an ambiguous `Show` root) determines the operand
        // case; the unary mismatch is reported once by the
        // caller context, not again here.
        rawOperandType =
            analyzeExpr(unary->operand.get(), expectedType);
    } else if (unary->op == "not") {
        rawOperandType = analyzeConditionExpr(unary->operand.get());
    } else if (!analyzeBareCaseOperand(
                   unary->operand.get(), rawOperandType,
                   "unary operator `" + unary->op +
                       "` requires a numeric operand, which "
                       "selects none of the candidates")) {
        rawOperandType = analyzeExpr(
            unary->operand.get(), expectedType,
            allowNegativeMagnitude, true, negatedSpan);
    }
    const ResolvedType operandType =
        autoDerefScalarType(rawOperandType);
    if (unary->op == "-") {
        if (operandType.name == "Char" && negatedIntegerLiteral == nullptr) {
            reportError(unary, "Unary operator '-' on Char is not supported: Char is a Unicode scalar value, not an integer.", "CAT0101");
            type = makeUnknownType();
        } else if (operandType.isUnknown() || isNumericTypeName(operandType.name) || isNumericLiteralType(operandType)) {
            type = isNumericLiteralType(operandType) ? normalizeInferredLiteralType(operandType) : operandType;
            if (allowNegativeMagnitude && isIntegerLiteralType(operandType)) {
                const auto literal = parseIntegerLiteralText(negatedIntegerLiteral->value);
                if (literal.suffix.empty() && !shouldUseExpectedIntegerType(expectedType) && !shouldUseExpectedFloatType(expectedType)) {
                    if (!integerLiteralFitsNegatedTarget(literal.magnitude, "Int32", target)) {
                        reportError(
                            spanOr(negatedSpan, negatedIntegerLiteral->span),
                            "Integer literal '-" + displayIntegerMagnitude(literal) +
                                "' does not fit target type Int32." +
                                integerRangeHint("Int32"), "CAT0107");
                    }
                    type = defaultIntegerLiteralType();
                    analysisResult.exprTypes[unary->operand.get()] = type;
                }
            }
        } else {
            reportError(unary, "Unary operator '-' requires a numeric operand, got " + operandType.describeDiagnostic() + ".", "CAT0101");
            type = makeUnknownType();
        }
    } else if (unary->op.rfind("as:", 0) == 0) {
        const std::string targetName = unary->op.substr(3);
        // The target must be a plain numeric type name: a borrow
        // view (`as ref Int64`), type arguments
        // (`as Int64[Int32]`), tuple/fn/raw spellings are not
        // casts, and none of them may be dropped silently down
        // to the bare name.
        const TypeNode* target = unary->castTarget.get();
        const bool plainTarget = target == nullptr ||
            (target->viewKind.empty() && target->params.empty() &&
             !target->isTuple && !target->isFnType &&
             !target->isRawForeign && !target->isIntegerConst);
        const bool targetNumeric = plainTarget &&
            isNumericTypeName(targetName) && targetName != "Char";
        const bool sourceNumeric = operandType.isUnknown() || isNumericTypeName(operandType.name) ||
            isNumericLiteralType(operandType) || operandType.name=="Char";
        if (!targetNumeric) {
            const std::string spelling =
                target != nullptr ? castTargetSpelling(*target) : targetName;
            std::string hint =
                "cast between integer/float types, e.g. `value as Int64`; "
                "use `Char.from(n)` for Char.";
            if (target != nullptr && !target->viewKind.empty()) {
                hint = "`as` never creates a borrow; write `ref value` / "
                       "`ref mut value` to borrow, or cast to the plain "
                       "numeric type, e.g. `value as Int64`.";
            } else if (target != nullptr && !target->params.empty() &&
                       isNumericTypeName(targetName)) {
                hint = "numeric types take no type arguments; write the "
                       "plain target, e.g. `value as " + targetName + "`.";
            }
            reportError(unary, "`as` casting target must be a numeric type, got " + spelling + ". Hint: " + hint, "CAT0101");
            type = makeUnknownType();
        } else if (!sourceNumeric) {
            reportError(unary, "`as` casting requires a numeric operand, got " + operandType.describeDiagnostic() + ". Hint: only integer, float, and Char values can be cast with `as`.", "CAT0101");
            type = makeUnknownType();
        } else {
            type = makePlainType(targetName);
        }
    } else if (unary->op == "~") {
        if (!operandType.isUnknown() &&
            !((isIntegerLikeTypeName(operandType.name) &&
               operandType.name != "Char") ||
              isIntegerLiteralType(operandType))) {
            reportError(
                unary,
                "Bitwise operator '~' requires an integer operand, got " +
                    operandType.describeDiagnostic() +
                    ". Hint: '~' flips every bit of an integer; use `not` "
                    "for Bool negation.", "CAT0101");
            type = makeUnknownType();
        } else {
            type = isNumericLiteralType(operandType)
                ? normalizeInferredLiteralType(operandType)
                : operandType;
        }
    } else if (unary->op == "not") {
        if (!operandType.isUnknown() && operandType.name != "Bool") {
            reportError(unary, "Unary operator 'not' requires Bool, got " + operandType.describeDiagnostic() + ".", "CAT0101");
            type = makeUnknownType();
        } else {
            type = makePlainType("Bool");
        }
    }
    return false;
}

bool SemanticAnalyzer::analyzeRangeExpr(
    BinaryExpr* binary, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    const auto bareSide = [this](Expr* side) {
        return !bareCaseNamesInExpectedPosition(side).empty() &&
               !bareCaseExprShadowed(side);
    };
    if (bareSide(binary->left.get()) ||
        bareSide(binary->right.get())) {
        // One root for the pair: an ambiguous bound
        // suppresses the other side's bare-case error,
        // a sole candidate bound keeps the ordinary
        // range mismatch naming its type, and a
        // self-determining bound (`green.code()..5`)
        // still forms its range.
        const std::vector<ResolvedType> leftCandidates =
            bareSide(binary->left.get())
                ? bareCaseConstructCandidates(binary->left.get())
                : std::vector<ResolvedType>{};
        const std::vector<ResolvedType> rightCandidates =
            bareSide(binary->right.get())
                ? bareCaseConstructCandidates(
                      binary->right.get())
                : std::vector<ResolvedType>{};
        ResolvedType leftBound;
        ResolvedType rightBound;
        if (leftCandidates.size() > 1 ||
            rightCandidates.size() > 1) {
            const bool leftAmbiguous =
                leftCandidates.size() > 1;
            reportBareCaseAmbiguous(
                leftAmbiguous ? binary->left.get()
                              : binary->right.get(),
                leftAmbiguous ? leftCandidates
                              : rightCandidates,
                "a range bound must be an integer or "
                "`Char`, which selects none of the "
                "candidates");
            if (!leftCandidates.empty()) {
                analyzeExpr(binary->left.get(),
                            &leftCandidates.front());
            } else {
                analyzeExpr(binary->left.get());
            }
            if (!rightCandidates.empty()) {
                analyzeExpr(binary->right.get(),
                            &rightCandidates.front());
            } else {
                analyzeExpr(binary->right.get());
            }
            type = makeUnknownType();
        } else {
            if (!analyzeBareCaseOperand(
                    binary->left.get(), leftBound,
                    "a range bound must be an integer or "
                    "`Char`")) {
                leftBound = analyzeExpr(binary->left.get());
            }
            const ResolvedType* rightExpected =
                isSupportedRangeElementType(leftBound)
                    ? &leftBound
                    : nullptr;
            if (!analyzeBareCaseOperand(
                    binary->right.get(), rightBound,
                    "a range bound must be an integer or "
                    "`Char`")) {
                rightBound = analyzeExpr(binary->right.get(),
                                         rightExpected);
            }
            if (isIntegerLiteralType(leftBound) &&
                isSupportedRangeElementType(rightBound)) {
                leftBound = analyzeExpr(binary->left.get(),
                                        &rightBound);
            }
            if (isSupportedRangeElementType(leftBound) &&
                isSupportedRangeElementType(rightBound) &&
                sameType(leftBound, rightBound)) {
                type = makePlainType("Range");
                type.params.push_back(leftBound);
            } else {
                if (!leftBound.isUnknown() &&
                    !rightBound.isUnknown()) {
                    reportError(
                        binary,
                        "Range bounds currently support only Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, USize, or Char with matching types, got " +
                            leftBound.describeDiagnostic() + " and " +
                            rightBound.describeDiagnostic() + ".",
                        "CAT0101");
                }
                type = makeUnknownType();
            }
        }
        analysisResult.exprTypes[expr] = type;
        return true;
    }
    const ResolvedType int32Type = makePlainType("Int32");
    const ResolvedType charType = makePlainType("Char");
    const ResolvedType* endpointExpected = nullptr;
    if (expectedType && expectedType->name == "Range" && expectedType->params.size() == 1 &&
        isSupportedRangeElementType(expectedType->params.front())) {
        endpointExpected = &expectedType->params.front();
    }
    ResolvedType leftType = analyzeExpr(binary->left.get(), endpointExpected);
    ResolvedType rightType;
    bool rightAnalyzed = false;
    if (!endpointExpected) {
        if (isIntegerLiteralType(leftType)) {
            rightType = analyzeExpr(binary->right.get());
            rightAnalyzed = true;
            if (isSupportedRangeElementType(rightType)) {
                endpointExpected = &rightType;
            } else if (isIntegerLiteralType(rightType)) {
                endpointExpected = &int32Type;
            }
            leftType = analyzeExpr(binary->left.get(), endpointExpected);
            if (isIntegerLiteralType(rightType) && endpointExpected) {
                rightType = analyzeExpr(binary->right.get(), endpointExpected);
            }
        } else if (isSupportedRangeElementType(leftType)) {
            endpointExpected = &leftType;
        }
    }
    if (!rightAnalyzed) {
        rightType = analyzeExpr(binary->right.get(), endpointExpected);
    }
    if (isSupportedRangeElementType(leftType) && isSupportedRangeElementType(rightType) &&
        sameType(leftType, rightType)) {
        type = makePlainType("Range");
        type.params.push_back(leftType);
    } else {
        if (!leftType.isUnknown() && !rightType.isUnknown()) {
            reportError(
                binary,
                "Range bounds currently support only Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128, USize, or Char with matching types, got " +
                    leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() + ".", "CAT0101");
        }
        type = makeUnknownType();
    }
    analysisResult.exprTypes[expr] = type;
    return true;
    return true;
}

bool SemanticAnalyzer::analyzeInExpr(
    BinaryExpr* binary, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    const auto bareSide = [this](Expr* side) {
        return !bareCaseNamesInExpectedPosition(side).empty() &&
               !bareCaseExprShadowed(side);
    };
    ResolvedType rightType;
    ResolvedType leftType;
    if (bareSide(binary->left.get()) ||
        bareSide(binary->right.get())) {
        const std::vector<ResolvedType> leftCandidates =
            bareSide(binary->left.get())
                ? bareCaseConstructCandidates(binary->left.get())
                : std::vector<ResolvedType>{};
        const std::vector<ResolvedType> rightCandidates =
            bareSide(binary->right.get())
                ? bareCaseConstructCandidates(
                      binary->right.get())
                : std::vector<ResolvedType>{};
        if (leftCandidates.size() > 1 ||
            rightCandidates.size() > 1) {
            const bool leftAmbiguous =
                leftCandidates.size() > 1;
            reportBareCaseAmbiguous(
                leftAmbiguous ? binary->left.get()
                              : binary->right.get(),
                leftAmbiguous ? leftCandidates
                              : rightCandidates,
                "`in` requires a range on the right and "
                "its element type on the left, which "
                "selects none of the candidates");
            if (!leftCandidates.empty()) {
                analyzeExpr(binary->left.get(),
                            &leftCandidates.front());
            } else {
                analyzeExpr(binary->left.get());
            }
            if (!rightCandidates.empty()) {
                analyzeExpr(binary->right.get(),
                            &rightCandidates.front());
            } else {
                analyzeExpr(binary->right.get());
            }
            type = makePlainType("Bool");
            analysisResult.exprTypes[expr] = type;
            return true;
        }
        if (!analyzeBareCaseOperand(
                binary->right.get(), rightType,
                "`in` requires a range on the right")) {
            rightType = analyzeExpr(binary->right.get());
        }
        if (analyzeBareCaseOperand(
                binary->left.get(), leftType,
                "`in` requires the range element "
                "type on the left")) {
            // Sole candidate analyzed as its type: a
            // choice case mismatches the range element
            // type by name (CAT0101 below), a construct
            // producing the element type still passes.
        } else if (isSupportedRangeType(rightType)) {
            leftType = analyzeExpr(
                binary->left.get(),
                &rightType.params.front());
        } else if (!analyzeBareCaseOperand(
                       binary->left.get(), leftType,
                       "`in` requires the range element "
                       "type on the left")) {
            leftType = analyzeExpr(binary->left.get());
        }
    } else {
        rightType = analyzeExpr(binary->right.get());
        leftType = isSupportedRangeType(rightType)
            ? analyzeExpr(binary->left.get(),
                          &rightType.params.front())
            : analyzeExpr(binary->left.get());
    }
    if (isSupportedRangeType(rightType) && isSupportedRangeElementType(leftType) &&
        sameType(leftType, rightType.params.front())) {
        type = makePlainType("Bool");
    } else {
        if (!leftType.isUnknown() && !rightType.isUnknown()) {
            reportError(
                binary,
                "Operator `in` requires a matching Int8/Range[Int8], Int16/Range[Int16], Int32/Range[Int32], Int64/Range[Int64], Int128/Range[Int128], UInt8/Range[UInt8], UInt16/Range[UInt16], UInt32/Range[UInt32], UInt64/Range[UInt64], UInt128/Range[UInt128], USize/Range[USize], or Char/Range[Char] pair, got " +
                    leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() + "." +
                    builtin_methods::collectionUseHint(rightType.name), "CAT0101");
        }
        type = makeUnknownType();
    }
    analysisResult.exprTypes[expr] = type;
    return true;
    return true;
}

void SemanticAnalyzer::analyzeBareBinaryOperands(
    BinaryExpr* binary, bool isComparison,
    const ResolvedType* operandExpected,
    ResolvedType& leftType, ResolvedType& rightType) {
    // Bare-case operands (`green == red`, `none == other`,
    // `green + red`, typed `color + red`): the operator
    // context -- the other operand and the operator
    // method's parameter -- selects among the candidate
    // types each side could construct. Exactly one viable
    // pair determines both sides; several viable pairs
    // keep one CAT0116 root; no pair is a CAT0101 naming
    // both sides; one pair whose operator is unsupported
    // or whose parameter disagrees keeps the ordinary
    // downstream diagnostic for that disagreement. A
    // local variable of the same name is never a case.
    const auto isBareOperand = [this](Expr* operand) {
        return !bareCaseNamesInExpectedPosition(operand).empty() &&
               !bareCaseExprShadowed(operand);
    };
    const auto candidatesFor = [this, &isBareOperand](Expr* operand) {
        std::vector<ResolvedType> candidates;
        if (isBareOperand(operand)) {
            candidates = bareCaseConstructCandidates(operand);
        } else if (const auto peek = peekBareCaseExprType(operand)) {
            candidates.push_back(*peek);
        }
        return candidates;
    };
    const std::function<bool(const ResolvedType&)> hasUnknownLeaf =
        [&hasUnknownLeaf](const ResolvedType& type) {
            if (type.isUnknown()) {
                return true;
            }
            return std::any_of(
                type.params.begin(), type.params.end(),
                [&hasUnknownLeaf](const ResolvedType& param) {
                    return hasUnknownLeaf(param);
                });
        };
    const std::function<bool(const ResolvedType&,
                             const ResolvedType&)>
        typesCompatible =
            [&typesCompatible](const ResolvedType& rawA,
                               const ResolvedType& rawB) {
                ResolvedType a = rawA;
                ResolvedType b = rawB;
                a.viewKind.clear();
                a.viewScope.clear();
                b.viewKind.clear();
                b.viewScope.clear();
                if (a.isUnknown() || b.isUnknown()) {
                    return true;
                }
                if (isNumericLiteralType(a)) {
                    return isConcreteNumericType(b) ||
                           isNumericLiteralType(b);
                }
                if (isNumericLiteralType(b)) {
                    return isConcreteNumericType(a);
                }
                if (a.name != b.name ||
                    a.params.size() != b.params.size()) {
                    return false;
                }
                if (!a.nominalIdentity.empty() &&
                    !b.nominalIdentity.empty() &&
                    a.nominalIdentity != b.nominalIdentity) {
                    return false;
                }
                for (size_t i = 0; i < a.params.size(); ++i) {
                    if (!typesCompatible(a.params[i], b.params[i])) {
                        return false;
                    }
                }
                return true;
            };
    const auto peelView = [](ResolvedType type) {
        type.viewKind.clear();
        type.viewScope.clear();
        type.scopeName.clear();
        return type;
    };
    const auto candidateList = [](const std::vector<ResolvedType>& types) {
        std::string text;
        for (size_t i = 0; i < types.size(); ++i) {
            if (i != 0) {
                text += i + 1 == types.size() ? " or " : ", ";
            }
            text += "`" + types[i].describeDiagnostic() + "`";
        }
        return text;
    };
    const std::string binaryOpMethod =
        binary->op == "+" ? "add"
        : binary->op == "-" ? "sub"
        : binary->op == "*" ? "mul"
        : binary->op == "/" ? "div"
        : binary->op == "==" || binary->op == "!=" ? "equal"
        : isComparison ? "compare" : "";
    const bool leftBare = isBareOperand(binary->left.get());
    const bool rightBare = isBareOperand(binary->right.get());
    const std::vector<ResolvedType> leftCandidates =
        candidatesFor(binary->left.get());
    const std::vector<ResolvedType> rightCandidates =
        candidatesFor(binary->right.get());
    struct OperandPair {
        ResolvedType left;
        ResolvedType right;
        std::optional<MethodSignature> method;
        bool viable = false;
    };
    const auto scalarViable = [&](const ResolvedType& left,
                                  const ResolvedType& right) {
        if (isComparison) {
            const bool equality =
                binary->op == "==" || binary->op == "!=";
            return (isNumericTypeName(left.name) &&
                    isNumericTypeName(right.name) &&
                    typesCompatible(left, right)) ||
                   (equality && left.name == right.name &&
                    (left.name == "Bool" || left.name == "Str" ||
                     left.name == "Unit" ||
                     (left.name == "Id" &&
                      typesCompatible(left, right))));
        }
        if (binary->op == "&" || binary->op == "|" ||
            binary->op == "^" || binary->op == "<<" ||
            binary->op == ">>" || binary->op == "%") {
            return isIntegerLikeTypeName(left.name) &&
                   left.name != "Char" &&
                   typesCompatible(left, right);
        }
        return isNumericTypeName(left.name) &&
               typesCompatible(left, right);
    };
    if (!leftCandidates.empty() && !rightCandidates.empty()) {
        std::vector<OperandPair> pairs;
        for (const ResolvedType& left : leftCandidates) {
            for (const ResolvedType& right : rightCandidates) {
                OperandPair pair;
                pair.left = left;
                pair.right = right;
                if (!binaryOpMethod.empty() &&
                    !left.isGeneric) {
                    pair.method = lookupMethodSignature(
                        peelView(left), binaryOpMethod, 1);
                }
                const bool paramCompatible =
                    pair.method.has_value() &&
                    pair.method->function.paramTypes.size() == 1 &&
                    typesCompatible(
                        right,
                        pair.method->function.paramTypes.front());
                const std::string wantReturn =
                    binaryOpMethod == "compare" ? "Int32"
                    : binaryOpMethod == "equal" ? "Bool" : "";
                pair.viable =
                    (paramCompatible &&
                     (wantReturn.empty() ||
                      pair.method->function.returnType.name ==
                          wantReturn)) ||
                    scalarViable(left, right);
                const bool diagnosticPair =
                    typesCompatible(left, right) ||
                    paramCompatible ||
                    (pair.method.has_value() &&
                     leftCandidates.size() == 1);
                if (pair.viable || diagnosticPair) {
                    pairs.push_back(std::move(pair));
                }
            }
        }
        std::vector<OperandPair> viable;
        for (const OperandPair& pair : pairs) {
            if (!pair.viable) {
                continue;
            }
            const bool seen = std::any_of(
                viable.begin(), viable.end(),
                [&](const OperandPair& other) {
                    return sameType(other.left, pair.left) &&
                           sameType(other.right, pair.right);
                });
            if (!seen) {
                viable.push_back(pair);
            }
        }
        const auto analyzePair = [&](const OperandPair& pair,
                                     bool suppressTypes) {
            leftType = autoDerefScalarType(
                leftBare ? analyzeExpr(binary->left.get(),
                                       &pair.left)
                         : analyzeExpr(binary->left.get(),
                                       operandExpected));
            ResolvedType rightExpected = pair.right;
            if (pair.method.has_value() &&
                pair.method->function.paramTypes.size() == 1) {
                rightExpected = peelView(
                    pair.method->function.paramTypes.front());
            }
            rightType = autoDerefScalarType(
                rightBare ? analyzeExpr(binary->right.get(),
                                        &rightExpected)
                          : analyzeExpr(binary->right.get(),
                                        operandExpected));
            if (suppressTypes) {
                leftType = makeUnknownType();
                rightType = makeUnknownType();
            }
        };
        if (viable.size() == 1) {
            const OperandPair& pair = viable.front();
            if ((leftBare && hasUnknownLeaf(pair.left)) ||
                (rightBare && hasUnknownLeaf(pair.right))) {
                reportError(
                    leftBare ? binary->left.get()
                             : binary->right.get(),
                    "This operand could be `" +
                        (leftBare ? pair.left : pair.right)
                            .describeDiagnostic() +
                        "`, and operator `" + binary->op +
                        "` determines that choice, but nothing "
                        "determines its type argument. Hint: "
                        "annotate the value with a concrete "
                        "type first, then use that binding "
                        "here, or construct a case whose "
                        "payload determines the type argument.",
                    "CAT0116");
                analyzePair(pair, true);
            } else {
                analyzePair(pair, false);
            }
        } else if (viable.size() > 1) {
            std::vector<ResolvedType> distinctLeft;
            for (const OperandPair& pair : viable) {
                if (std::none_of(
                        distinctLeft.begin(), distinctLeft.end(),
                        [&](const ResolvedType& seen) {
                            return sameType(seen, pair.left);
                        })) {
                    distinctLeft.push_back(pair.left);
                }
            }
            if (distinctLeft.size() > 1) {
                reportBareCaseAmbiguous(
                    binary->left.get(), distinctLeft,
                    "operator `" + binary->op +
                        "` is available on every candidate");
            } else {
                std::vector<ResolvedType> distinctRight;
                for (const OperandPair& pair : viable) {
                    if (std::none_of(
                            distinctRight.begin(),
                            distinctRight.end(),
                            [&](const ResolvedType& seen) {
                                return sameType(seen, pair.right);
                            })) {
                        distinctRight.push_back(pair.right);
                    }
                }
                reportBareCaseAmbiguous(
                    binary->right.get(), distinctRight,
                    "operator `" + binary->op +
                        "` does not select one candidate");
            }
            analyzePair(viable.front(), true);
        } else if (pairs.size() == 1) {
            // One pair, but the operator does not support
            // it or its parameter disagrees: the ordinary
            // downstream diagnostic names that exactly.
            analyzePair(pairs.front(), false);
        } else if (!pairs.empty()) {
            reportBareCaseAmbiguous(
                binary->left.get(), leftCandidates,
                "operator `" + binary->op +
                    "` does not select one candidate");
            analyzePair(pairs.front(), true);
        } else {
            reportError(
                binary,
                "Incompatible operands for `" + binary->op +
                    "`: the left side could be " +
                    candidateList(leftCandidates) +
                    " and the right side could be " +
                    candidateList(rightCandidates) +
                    ". Hint: both sides of `" + binary->op +
                    "` must agree through its operator "
                    "method; make one side match the other "
                    "side's type.",
                "CAT0101");
            OperandPair suppressed;
            suppressed.left = leftCandidates.front();
            suppressed.right = rightCandidates.front();
            analyzePair(suppressed, true);
        }
    } else if (rightBare && !rightCandidates.empty()) {
        // The left type is only known by analyzing it.
        leftType = autoDerefScalarType(
            analyzeExpr(binary->left.get(), operandExpected));
        std::optional<ResolvedType> expected;
        if (!binaryOpMethod.empty() && !leftType.isUnknown() &&
            !leftType.isGeneric) {
            if (const auto method = lookupMethodSignature(
                    peelView(leftType), binaryOpMethod, 1);
                method.has_value() &&
                method->function.paramTypes.size() == 1) {
                expected = peelView(
                    method->function.paramTypes.front());
            }
        }
        if (!expected.has_value() && isComparison &&
            !leftType.isUnknown()) {
            expected = peelView(leftType);
        }
        if (expected.has_value() &&
            std::any_of(rightCandidates.begin(),
                        rightCandidates.end(),
                        [&](const ResolvedType& candidate) {
                            return typesCompatible(candidate,
                                                   *expected);
                        })) {
            rightType = autoDerefScalarType(analyzeExpr(
                binary->right.get(), &*expected));
        } else if (rightCandidates.size() == 1) {
            rightType = autoDerefScalarType(analyzeExpr(
                binary->right.get(), &rightCandidates.front()));
        } else {
            reportBareCaseAmbiguous(
                binary->right.get(), rightCandidates,
                "operator `" + binary->op +
                    "` does not select one candidate");
            analyzeExpr(binary->right.get(),
                        &rightCandidates.front());
            rightType = makeUnknownType();
        }
    } else if (leftBare && !leftCandidates.empty()) {
        rightType = autoDerefScalarType(
            analyzeExpr(binary->right.get(), operandExpected));
        std::vector<ResolvedType> viable;
        for (const ResolvedType& candidate : leftCandidates) {
            bool ok = scalarViable(candidate, rightType);
            if (!binaryOpMethod.empty() && !candidate.isGeneric) {
                if (const auto method = lookupMethodSignature(
                        peelView(candidate), binaryOpMethod, 1);
                    method.has_value() &&
                    method->function.paramTypes.size() == 1 &&
                    typesCompatible(
                        rightType,
                        method->function.paramTypes.front())) {
                    ok = true;
                }
            }
            if (ok && std::none_of(
                          viable.begin(), viable.end(),
                          [&](const ResolvedType& seen) {
                              return sameType(seen, candidate);
                          })) {
                viable.push_back(candidate);
            }
        }
        if (viable.size() == 1 &&
            !hasUnknownLeaf(viable.front())) {
            leftType = autoDerefScalarType(analyzeExpr(
                binary->left.get(), &viable.front()));
        } else if (viable.size() > 1) {
            reportBareCaseAmbiguous(
                binary->left.get(), viable,
                "operator `" + binary->op +
                    "` is available on every candidate");
            analyzeExpr(binary->left.get(), &viable.front());
            leftType = makeUnknownType();
            rightType = makeUnknownType();
        } else if (leftCandidates.size() == 1) {
            leftType = autoDerefScalarType(analyzeExpr(
                binary->left.get(), &leftCandidates.front()));
        } else {
            reportError(
                binary,
                "Incompatible operands for `" + binary->op +
                    "`: the left side could be " +
                    candidateList(leftCandidates) +
                    " and the right side is `" +
                    rightType.describeDiagnostic() +
                    "`. Hint: make the left side a `" +
                    rightType.describeDiagnostic() +
                    "` value, or change the right side to "
                    "match one candidate.",
                "CAT0101");
            analyzeExpr(binary->left.get(),
                        &leftCandidates.front());
            leftType = makeUnknownType();
            rightType = makeUnknownType();
        }
    } else {
        leftType = autoDerefScalarType(
            analyzeExpr(binary->left.get(), operandExpected));
        rightType = autoDerefScalarType(
            analyzeExpr(binary->right.get(), operandExpected));
    }
}

void SemanticAnalyzer::analyzeBinaryOperands(
    BinaryExpr* binary,
    const ResolvedType* expectedType,
    bool& isLogical, bool& isComparison,
    const ResolvedType*& operandExpected,
    ResolvedType& leftType, ResolvedType& rightType) {
    isLogical = binary->op == "and" || binary->op == "or";
    isComparison = binary->op == "==" || binary->op == "!=" || binary->op == "<" || binary->op == "<=" ||
        binary->op == ">" || binary->op == ">=";
    operandExpected = (expectedType && isConcreteNumericType(*expectedType)) ? expectedType : nullptr;
    // Bare-case operands (`green == red`, `none == other`,
    // `green + red`, typed `color + red`): the operator
    // context -- the other operand and the operator
    // method's parameter -- selects among the candidate
    // types each side could construct. Exactly one viable
    // pair determines both sides; several viable pairs
    // keep one CAT0116 root; no pair is a CAT0101 naming
    // both sides; one pair whose operator is unsupported
    // or whose parameter disagrees keeps the ordinary
    // downstream diagnostic for that disagreement. A
    // local variable of the same name is never a case.
    const auto isBareOperand = [this](Expr* operand) {
        return !bareCaseNamesInExpectedPosition(operand).empty() &&
               !bareCaseExprShadowed(operand);
    };
    if (isLogical) {
        leftType = autoDerefScalarType(
            analyzeConditionExpr(binary->left.get()));
        const FnCategoryState entryCategories =
            snapshotFnCategories();
        ++conditionalDepth;
        rightType = autoDerefScalarType(
            analyzeConditionExpr(binary->right.get()));
        --conditionalDepth;
        joinFnCategories(
            entryCategories, {snapshotFnCategories()}, true);
    } else if (isBareOperand(binary->left.get()) ||
               isBareOperand(binary->right.get())) {
        analyzeBareBinaryOperands(binary, isComparison,
                                  operandExpected, leftType,
                                  rightType);
    } else {
        leftType = autoDerefScalarType(
            analyzeExpr(binary->left.get(), operandExpected));
        rightType = autoDerefScalarType(
            analyzeExpr(binary->right.get(), operandExpected));
    }
}


bool SemanticAnalyzer::analyzeBinaryResult(
    BinaryExpr* binary, Expr* expr,
    bool isLogical, bool isComparison,
    const ResolvedType* operandExpected,
    ResolvedType& leftType, ResolvedType& rightType,
    ResolvedType& type) {
    const auto preferredType = numericLiteralContextType(operandExpected, leftType, rightType);
    if (preferredType.has_value()) {
        if (isNumericLiteralType(leftType)) {
            leftType = analyzeExpr(binary->left.get(), &*preferredType);
        }
        if (isNumericLiteralType(rightType)) {
            rightType = analyzeExpr(binary->right.get(), &*preferredType);
        }
    }

    if (leftType.isOpaqueExternal()) {
        reportError(binary->left.get(), opaqueExternalValueUseMessage(leftType, isComparison ? "comparison operand" : "arithmetic operand"), "CAT0115");
    }
    if (rightType.isOpaqueExternal()) {
        reportError(binary->right.get(), opaqueExternalValueUseMessage(rightType, isComparison ? "comparison operand" : "arithmetic operand"), "CAT0115");
    }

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
    const FunctionSignature* opMethodSig = nullptr;
    std::optional<MethodSignature> boundOpMethod;
    if (!opMethod.empty() && !leftType.isUnknown()) {
        if (leftType.isGeneric) {
            // An operator on a type parameter is available only
            // when a bound contract provides the operator method
            // (`add`/`equal`/`compare`); the definition is
            // checked against the bound, not a concrete type.
            boundOpMethod = contractMethodSignature(leftType, opMethod);
            if (boundOpMethod.has_value()) {
                opMethodSig = &boundOpMethod->function;
            }
        } else {
            opMethodSig = lookupFunctionSignature(leftType.name + "." + opMethod);
            if (opMethodSig && !leftType.nominalIdentity.empty() &&
                opMethodSig->receiverType.has_value() &&
                !opMethodSig->receiverType->nominalIdentity.empty() &&
                leftType.nominalIdentity !=
                    opMethodSig->receiverType->nominalIdentity) {
                opMethodSig = nullptr;
            }
        }
    }

    if (opMethodSig != nullptr && !isComparison &&
        !isLogical) {
        // Record the resolved operator method for this
        // expression: borrow provenance (a carrier result
        // may borrow an operand), ownership, and MIR all
        // read the same signature instead of re-resolving
        // by name, which cannot see a bound dispatch or a
        // generic implementation's instantiation. A
        // concrete generic implementation's types are
        // substituted from the left operand, matching the
        // method-call recording.
        FunctionSignature recorded = *opMethodSig;
        if (!leftType.isGeneric &&
            recorded.receiverType.has_value() &&
            !recorded.typeParams.empty()) {
            std::unordered_map<std::string, ResolvedType>
                bindings;
            const std::function<bool(const ResolvedType&,
                                     const ResolvedType&)>
                matchPattern =
                    [&](const ResolvedType& pattern,
                        const ResolvedType& actual) -> bool {
                if (pattern.isGeneric) {
                    bindings.emplace(pattern.name, actual);
                    return true;
                }
                if (pattern.params.size() !=
                    actual.params.size()) {
                    return false;
                }
                bool matched = true;
                for (size_t i = 0;
                     i < pattern.params.size(); ++i) {
                    matched = matched &&
                        matchPattern(pattern.params[i],
                                     actual.params[i]);
                }
                return matched;
            };
            ResolvedType pattern = *recorded.receiverType;
            pattern.viewKind.clear();
            pattern.viewScope.clear();
            ResolvedType actual = leftType;
            actual.viewKind.clear();
            actual.viewScope.clear();
            if (matchPattern(pattern, actual)) {
                recorded.returnType = substituteType(
                    recorded.returnType, bindings);
                for (auto& paramType : recorded.paramTypes) {
                    paramType =
                        substituteType(paramType, bindings);
                }
            }
        }
        recorded.enclosingBounds = currentBounds;
        analysisResult.callOperatorSignatures[expr] =
            std::move(recorded);
    }

    if (isLogical) {
        if (!leftType.isUnknown() && leftType.name != "Bool") {
            reportError(binary->left.get(), "Logical operator '" + binary->op + "' requires Bool operands, got " + leftType.describeDiagnostic() + ". Hint: write a comparison such as `x > 0` on each side; Cat does not treat numbers or text as conditions.", "CAT0101");
        }
        if (!rightType.isUnknown() && rightType.name != "Bool") {
            reportError(binary->right.get(), "Logical operator '" + binary->op + "' requires Bool operands, got " + rightType.describeDiagnostic() + ". Hint: write a comparison such as `x > 0` on each side; Cat does not treat numbers or text as conditions.", "CAT0101");
        }
        type = makePlainType("Bool");
    } else if (leftType.isOpaqueExternal() || rightType.isOpaqueExternal()) {
        type = makeUnknownType();
    } else if (opMethodSig != nullptr) {
        // Right operand must match the method's other parameter
        // (paramTypes excludes the receiver).
        if (!opMethodSig->paramTypes.empty() && !rightType.isUnknown()) {
            const ResolvedType& other = opMethodSig->paramTypes.back();
            ResolvedType otherReferent = other;
            otherReferent.viewKind.clear();
            otherReferent.viewScope.clear();
            if (!canAssignType(rightType, other) && !sameType(rightType, other) &&
                !sameType(rightType, otherReferent)) {
                reportError(binary->right.get(),
                    "Operator '" + binary->op + "' on '" + leftType.describeDiagnostic() +
                        "' expects '" + other.describeDiagnostic() + "', got '" +
                        rightType.describeDiagnostic() + "'. Hint: make the right operand `" +
                        other.describeDiagnostic() + "` to match the operator method.", "CAT0101");
            }
        }
        if (isComparison) {
            // equal -> Bool (!= negates); compare -> Int32 (ordering
            // compares the result against zero).
            const std::string want = opMethod == "compare" ? "Int32" : "Bool";
            if (opMethodSig->returnType.name != want) {
                reportError(
                    binary,
                    "Operator method '" + leftType.name + "." + opMethod +
                        "' must return " + want + " for comparison '" + binary->op +
                        "', got " + opMethodSig->returnType.describeDiagnostic() + ".", "CAT0101");
                type = makeUnknownType();
            } else {
                type = makePlainType("Bool");
            }
        } else {
            type = opMethodSig->returnType;
        }
    } else if (isComparison && (leftType.name == "Range" || rightType.name == "Range")) {
        reportError(binary, "Range values support `in` membership only; range comparisons are not supported.", "CAT0101");
        type = makeUnknownType();
    } else if (isComparison) {
        // Comparison whitelist (maturity K11/K12): numeric scalars
        // (including Char) support every comparison; Bool and Str
        // support equality only, as does Unit (one value, so ==
        // is always true). Aggregates, String, Span and
        // collections have no ratified comparison semantics and no
        // backend lowering, so they are rejected here with a span
        // instead of passing check and failing (or, for Span in the
        // text backend, silently comparing bytes) later. A custom
        // equal/compare operator method remains the extension path.
        const bool equality = binary->op == "==" || binary->op == "!=";
        const auto comparableScalar = [](const ResolvedType& t) {
            return isNumericTypeName(t.name) || isNumericLiteralType(t);
        };
        const bool supportedComparison =
            (comparableScalar(leftType) && comparableScalar(rightType) &&
             canCompareTypes(leftType, rightType)) ||
            (equality && leftType.name == "Unit" && rightType.name == "Unit") ||
            (equality && leftType.name == "Bool" && rightType.name == "Bool") ||
            (equality && leftType.name == "Str" && rightType.name == "Str") ||
            (equality && leftType.name == "Id" && sameType(leftType, rightType));
        if (!leftType.isUnknown() && !rightType.isUnknown() && !supportedComparison) {
            if (!canAssignType(rightType, leftType) && !canAssignType(leftType, rightType) &&
                !canCompareTypes(leftType, rightType)) {
                const std::string hintType = isNumericLiteralType(leftType)
                    ? normalizeInferredLiteralType(leftType).describeDiagnostic()
                    : leftType.describeDiagnostic();
                reportError(binary->right.get(), "Incompatible comparison operands: " + leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() +
                                                      ". Hint: both sides of '" + binary->op +
                                                      "' must have the same type; make this side `" +
                                                      hintType +
                                                      "`, or cast a numeric value with `as`.", "CAT0101");
            } else if (leftType.name == "Id" || rightType.name == "Id") {
                reportError(
                    binary,
                    "`" + (leftType.name == "Id" ? leftType : rightType).describeDiagnostic() +
                        "` handles support `==` and `!=` only; ordering, arithmetic "
                        "and conversion to an integer are not supported. Hint: keep "
                        "the `Id` and read the payload through `arena.get(id)`.", "CAT0101");
            } else {
                reportError(
                    binary,
                    "Comparison '" + binary->op + "' on type '" + leftType.describeDiagnostic() +
                        "' is not supported (numeric scalars and Char support all comparisons; "
                        "Bool, Str and Unit support == and != only).", "CAT0101");
            }
        }
        type = makePlainType("Bool");
    } else if (!leftType.isUnknown() && !rightType.isUnknown() &&
               (binary->op == "&" || binary->op == "|" ||
                binary->op == "^" || binary->op == "<<" ||
                binary->op == ">>")) {
        // Bitwise operators (PRD section 6; ratified 2026-12-19):
        // integer operands of one type, result that type. A
        // shift count at or beyond the type width (or negative)
        // is a runtime defect in every mode, checked in both
        // backends; `>>` is arithmetic on signed types and
        // logical on unsigned types.
        const auto integerOperand = [](const ResolvedType& t) {
            return (isIntegerLikeTypeName(t.name) && t.name != "Char") ||
                isIntegerLiteralType(t);
        };
        if (integerOperand(leftType) && integerOperand(rightType) &&
            (sameType(leftType, rightType) ||
             isIntegerLiteralType(leftType) ||
             isIntegerLiteralType(rightType))) {
            type = isNumericLiteralType(leftType)
                ? normalizeInferredLiteralType(leftType)
                : leftType;
            if (isNumericLiteralType(leftType) &&
                !isNumericLiteralType(rightType)) {
                type = rightType;
            }
        } else {
            reportError(
                binary,
                "Bitwise operator '" + binary->op +
                    "' requires integer operands of the same type, got " +
                    leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() +
                    ". Hint: bitwise operators work on one integer type; "
                    "cast with `as` first if the widths differ, and use "
                    "`and`/`or` for Bool logic.", "CAT0101");
            type = makeUnknownType();
        }
    } else if (!leftType.isUnknown() && !rightType.isUnknown() &&
               (leftType.name == "Char" || rightType.name == "Char")) {
        // Char arithmetic could produce a non-scalar value (negative,
        // surrogate, above U+10FFFF), violating the Char invariant;
        // no ratified semantics exist, so reject honestly (K13,
        // escalated for ratification) instead of wrapping silently.
        reportError(
            binary,
            "Arithmetic operator '" + binary->op +
                "' on Char is not supported: Char is a Unicode scalar value, "
                "not an integer (comparison and Char ranges remain supported).", "CAT0101");
        type = makeUnknownType();
    } else if (!leftType.isUnknown() && !rightType.isUnknown() && binary->op == "%") {
        const bool integerOperands = sameType(leftType, rightType) &&
            (isIntegerLikeTypeName(leftType.name) || isIntegerLiteralType(leftType)) &&
            (isIntegerLikeTypeName(rightType.name) || isIntegerLiteralType(rightType));
        if (integerOperands) {
            type = leftType;
        } else {
            reportError(
                binary->right.get(),
                "Modulo operator '%' requires integer operands of the same type, got " +
                    leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() +
                    ". Hint: make both operands one integer type, casting with `as` if the widths differ.", "CAT0101");
            type = makeUnknownType();
        }
    } else if (!leftType.isUnknown() && !rightType.isUnknown() &&
               (leftType.name == "Str" || leftType.name == "String") &&
               (rightType.name == "Str" || rightType.name == "String")) {
        // Text has no arithmetic, and `+` does not join it:
        // joined text is new storage, so it cannot be a
        // `Str` view borrowing one of the two sources -- it
        // is an owned `String`, spelled with an f-string so
        // the allocation is visible at the join site (the
        // Str/String surface rule: `as_str()` borrows
        // without allocating, `to_string()` copies owned).
        // A view of one source stays a view: return that
        // operand, or a span of it such as `text[0..2]`.
        if (binary->op == "+") {
            reportError(
                binary,
                "Operator '+' does not join text in Cat: the joined "
                "text is new storage, so it cannot be a `Str` view "
                "borrowing one of the two sources. Hint: write an "
                "f-string interpolating both values, for example "
                "`f\"{first}{second}\"`, which allocates an owned "
                "`String`, and declare the result (or return type) "
                "as `String`; to keep a view, return one operand or "
                "a span of it such as `text[0..2]`, and to copy one "
                "view into owned text write `view.to_string()`.",
                "CAT0101");
        } else {
            reportError(
                binary,
                "Arithmetic operator '" + binary->op +
                    "' is not supported on text (`" +
                    leftType.describeDiagnostic() + "` and `" +
                    rightType.describeDiagnostic() +
                    "`). Hint: compare text with `==`/`!=`, measure "
                    "it with `len()`, or join it into an owned "
                    "`String` with an f-string such as "
                    "`f\"{first}{second}\"`.",
                "CAT0101");
        }
        type = makeUnknownType();
    } else if (!leftType.isUnknown() && !rightType.isUnknown()) {
        if (sameType(leftType, rightType) && isNumericTypeName(leftType.name)) {
            type = leftType;
        } else {
            const std::string hintType = isNumericLiteralType(leftType)
                ? normalizeInferredLiteralType(leftType).describeDiagnostic()
                : leftType.describeDiagnostic();
            reportError(binary->right.get(), "Incompatible arithmetic operands: " + leftType.describeDiagnostic() + " and " + rightType.describeDiagnostic() +
                                                  ". Hint: both operands of '" + binary->op +
                                                  "' must have the same type; make this side `" +
                                                  hintType +
                                                  "`, or cast a numeric value with `as` (for example `value as " +
                                                  hintType + "`).", "CAT0101");
            type = makeUnknownType();
        }
    }
    return false;
}

bool SemanticAnalyzer::analyzeBinaryExpr(
    BinaryExpr* binary, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    // Dispatch only: the operand recursion must not carry
    // the range/in/bare-case/result locals of the other
    // operator families on every level (see the split
    // note above analyzeTupleExpr).
    if (binary->op == ".." || binary->op == "..=") {
        return analyzeRangeExpr(binary, expr, expectedType, type);
    }
    if (binary->op == "in") {
        return analyzeInExpr(binary, expr, expectedType, type);
    }
    if (binary->op == "is") {
        type = analyzeIsExpr(binary);
        return true;
    }
    bool isLogical = false;
    bool isComparison = false;
    const ResolvedType* operandExpected = nullptr;
    ResolvedType leftType;
    ResolvedType rightType;
    analyzeBinaryOperands(binary, expectedType, isLogical,
                          isComparison, operandExpected,
                          leftType, rightType);
    return analyzeBinaryResult(binary, expr, isLogical,
                               isComparison, operandExpected,
                               leftType, rightType, type);
}

} // namespace claw::frontend
