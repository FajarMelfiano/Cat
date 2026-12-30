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


void SemanticAnalyzer::analyzeMemberResult(
    MemberExpr* member, const ResolvedType& objectType,
    ResolvedType& type) {
    if (!objectType.isUnknown()) {
        if (objectType.name == "Id" || objectType.name == "ArenaError" ||
            objectType.name == "CStrError") {
            reportError(
                spanOr(member->memberSpan, member->span),
                "`" + objectType.describeDiagnostic() +
                    "` is opaque and has no fields or methods; " +
                    (objectType.name == "Id"
                         ? "pass the handle to `arena.get(id)`, `arena.get_mut(id)`, "
                           "`arena.try_get(id)` or `arena.try_get_mut(id)`."
                         : objectType.name == "ArenaError"
                               ? "discriminate it with `pick` (`StaleId`, `ForeignId`, `OutOfBounds`)."
                               : "discriminate it with `pick` (`InteriorNul`, `NotTerminated`)."),
                "CAT0103");
            type = makeUnknownType(member->member);
        } else if (objectType.isOpaqueExternal()) {
            reportError(member->object.get(), opaqueExternalValueUseMessage(objectType, "member access"), "CAT0115");
        } else if (const ShapeInfo* fieldShape = lookupShapeForType(objectType);
                   fieldShape != nullptr && !fieldShape->isTransitiveOnly &&
                   fieldShape->fields.find(member->member) != fieldShape->fields.end()) {
            // Field visibility (PRD section 17): `share` is the
            // only visibility rule, so a field without `share`
            // is private to its defining module, exactly like a
            // non-shared method. View shapes stay exempt here
            // for now: the 2026-12-22 decision closed view
            // literals cross-module, not view field reads, so
            // that surface remains a separate ratified decision.
            // The field type is still returned below so one
            // private access does not cascade into follow-on
            // type errors.
            if (fieldShape->isForeign && !fieldShape->isViewShape &&
                !fieldShape->sharedFields.contains(member->member)) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Field '" + member->member + "' of " +
                        objectType.describeDiagnosticWithOrigin() +
                        " is private to its defining module: only "
                        "`share` fields are visible here. Hint: use a "
                        "`share fn` method from its module, or declare "
                        "the field `share " +
                        member->member + ": ...` there.", "CAT0110");
            }
            // A field and a method may share a name: a plain member
            // access reads the field, while `value.name(...)` still
            // resolves the method through the call path. Preferring
            // the method here typed the field access as an unknown
            // method placeholder and failed only in the backend.
            ResolvedType fieldType = instantiateGenericType(
                fieldShape->fields.at(member->member),
                fieldShape->typeParams,
                objectType.params,
                "shape '" + objectType.name + "'");
            if (fieldShape->isViewShape) {
                fieldType = bindFormalScopeName(fieldType, fieldShape->scopeParamName, objectType.scopeName);
            }
            type = adaptMemberType(objectType, fieldType);
        } else if (const auto methodSignature = lookupMethodSignature(objectType, member->member);
                   methodSignature.has_value()) {
            if (methodSignature->isUnratifiedBuiltin) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    builtin_methods::unratifiedBuiltinMethodMessage(
                        objectType.name, member->member), "CAT0103");
            } else {
                // A method is not a value: Cat has no method
                // tear-off, so reading `values.insert` without
                // calling it cannot type as an unknown binding
                // that only fails later.
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "`" + member->member + "` is a method of `" +
                        objectType.describeDiagnostic() +
                        "`, not a value. Hint: call it on the "
                        "receiver, for example `value." +
                        member->member +
                        "(...)`; to pass behaviour around, wrap "
                        "the call in a closure.",
                    "CAT0116");
            }
            type = makeUnknownType(member->member);
        } else if (objectType.name == "Tuple") {
            const auto index = parseTupleProjectionIndex(member->member);
            if (!index.has_value()) {
                reportError(spanOr(member->memberSpan, member->span), "Tuple projection requires a numeric index such as `.0`. Hint: tuple elements have no names; write `.0`, `.1`, and so on, or destructure with `val (a, b) = pair`.", "CAT0103");
            } else if (*index >= objectType.params.size()) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Tuple projection index " + std::to_string(*index) + " is out of range for a tuple with " +
                        std::to_string(objectType.params.size()) +
                        (objectType.params.size() == 1 ? " element." : " elements."), "CAT0107");
            } else {
                member->member = std::to_string(*index);
                type = adaptMemberType(objectType, objectType.params[*index]);
            }
        } else {
            const ShapeInfo* shape = lookupShapeForType(objectType);
            if (shape && shape->isTransitiveOnly) {
                shape = nullptr;
            }
            if (!shape) {
                if (objectType.isGeneric) {
                    reportError(
                        spanOr(member->memberSpan, member->span),
                        "Type parameter '" + objectType.name +
                            "' has no field '" + member->member +
                            "': a generic parameter only offers what "
                            "its bounds promise. Hint: add a bound "
                            "contract with a method for this access, "
                            "for example `with " + objectType.name +
                            ": Show` and `" + objectType.name +
                            "` value `.show()`.", "CAT0109");
                } else if (!objectType.nominalIdentity.empty() &&
                    lookupChoiceForType(objectType) == nullptr) {
                    reportError(
                        spanOr(member->memberSpan, member->span),
                        "Type " + objectType.describeDiagnosticWithOrigin() +
                            " does not expose its fields here because its declaration "
                            "is not imported in this module. Hint: import the type by "
                            "name, for example `import ...{ " + objectType.name +
                            " }`, or use a shared function from its module.", "CAT0110");
                } else {
                    // The type is fully visible here and simply
                    // has no such field/member (a builtin, a
                    // choice, a scalar): unknown member, not a
                    // visibility rule. The not-imported branch
                    // above stays CAT0110 because its fields
                    // exist but are not exposed in this module.
                    reportError(
                        spanOr(member->memberSpan, member->span),
                        "Type '" + objectType.name +
                            "' does not expose fields." +
                            builtin_methods::nearMissMethodHint(
                                objectType.name, member->member), "CAT0103");
                }
            } else {
                const auto fieldIt = shape->fields.find(member->member);
                if (fieldIt == shape->fields.end()) {
                    reportError(spanOr(member->memberSpan, member->span),
                                "Unknown field '" + member->member + "' on type " + objectType.describeDiagnosticWithOrigin() + "." +
                                    memberListHint(objectType.name, "fields", shape->fieldOrder,
                                                   "add a '" + member->member + "' field to '" + objectType.name + "'"), "CAT0103");
                } else {
                    ResolvedType fieldType = instantiateGenericType(
                        fieldIt->second,
                        shape->typeParams,
                        objectType.params,
                        "shape '" + objectType.name + "'");
                    if (shape->isViewShape) {
                        fieldType = bindFormalScopeName(fieldType, shape->scopeParamName, objectType.scopeName);
                    }
                    type = adaptMemberType(objectType, fieldType);
                }
            }
        }
    }
}

bool SemanticAnalyzer::analyzeMemberExpr(
    MemberExpr* member, Expr* expr,
    const ResolvedType* expectedType,
    ResolvedType& type) {
    // A member read through a type, contract, or builtin
    // name (`Point.new`, `Signal.on`, `Char.from`) is not
    // a value read; reject it before the object name itself
    // is analyzed as a value. A module head is handled
    // below, also before object analysis.
    if (rejectBareMemberValue(member, type)) {
        return true;
    }

    if (auto* objectIdent = dynamic_cast<IdentExpr*>(member->object.get())) {
        const auto sym = lookupSymbol(objectIdent->name);
        if (sym && sym->kind == SymbolKind::Module) {
            // A module alias exposes shared functions to call and
            // shared types to import by name; it is not a value
            // namespace. In particular a `static` stays private to
            // its module (there is no `share static`), so reading
            // `left.secret` must fail here with a tutor diagnostic
            // instead of typing as an unknown value that only the
            // backend rejects.
            const auto exported = sym->moduleInfo
                ? sym->moduleInfo->exportedItems.find(member->member)
                : std::unordered_map<std::string, ImportedBinding>::const_iterator{};
            const bool isExported = sym->moduleInfo &&
                exported != sym->moduleInfo->exportedItems.end();
            if (isExported && exported->second.kind == SymbolKind::Function) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Module member '" + objectIdent->name + "." + member->member +
                        "' is a function, not a value. Call it, for example `" +
                        objectIdent->name + "." + member->member + "(...)`.", "CAT0116");
            } else if (isExported &&
                       (exported->second.kind == SymbolKind::Shape ||
                        exported->second.kind == SymbolKind::Choice ||
                        exported->second.kind == SymbolKind::Contract)) {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Module member '" + objectIdent->name + "." + member->member +
                        "' is a type, not a value. Import it by name, for example "
                        "`import ...{ " + member->member + " }`, then use it as a type.", "CAT0116");
            } else {
                reportError(
                    spanOr(member->memberSpan, member->span),
                    "Module '" + objectIdent->name + "' does not expose a value member '" +
                        member->member + "'. A `static` stays private to its module; "
                        "expose it through a shared function if other modules need it, "
                        "for example `share fn get_" + member->member + "() ...`.", "CAT0110");
            }
            type = makeUnknownType(member->member);
            analysisResult.exprTypes[expr] = type;
            return true;
        }
    }

    ResolvedType objectType;
    {
        bool handledObject = false;
        if (!bareCaseNamesInExpectedPosition(member->object.get())
                 .empty() &&
            !bareCaseExprShadowed(member->object.get())) {
            const std::vector<ResolvedType> candidates =
                bareCaseConstructCandidates(member->object.get());
            std::vector<ResolvedType> withMember;
            std::vector<ResolvedType> expectedField;
            for (const ResolvedType& candidate : candidates) {
                ResolvedType base = candidate;
                base.viewKind.clear();
                base.viewScope.clear();
                const ShapeInfo* shape =
                    lookupShapeForType(base);
                const bool hasField =
                    shape && shape->fields.contains(member->member);
                if (hasField && expectedType &&
                    !expectedType->isUnknown()) {
                    std::unordered_map<std::string, ResolvedType>
                        bindings;
                    for (size_t i = 0;
                         i < shape->typeParams.size() &&
                         i < base.params.size();
                         ++i) {
                        bindings[shape->typeParams[i]] =
                            base.params[i];
                    }
                    const ResolvedType fieldType = substituteType(
                        shape->fields.at(member->member),
                        bindings);
                    if (sameType(fieldType, *expectedType)) {
                        expectedField.push_back(candidate);
                    }
                }
                if (hasField ||
                    lookupMethodSignature(base, member->member)
                        .has_value()) {
                    withMember.push_back(candidate);
                }
            }
            const std::vector<ResolvedType>& selected =
                !expectedField.empty() ? expectedField : withMember;
            if (selected.size() == 1) {
                objectType = analyzeExpr(member->object.get(),
                                         &selected.front());
                handledObject = true;
            } else if (selected.size() > 1) {
                reportBareCaseAmbiguous(
                    member->object.get(), selected,
                    "member `" + member->member +
                        "` is available on every candidate");
                analyzeExpr(member->object.get(),
                            &selected.front());
                objectType = makeUnknownType();
                handledObject = true;
            } else if (candidates.size() == 1) {
                objectType = analyzeExpr(member->object.get(),
                                         &candidates.front());
                handledObject = true;
            } else if (candidates.size() > 1) {
                reportBareCaseAmbiguous(
                    member->object.get(), candidates,
                    "no candidate provides member `" +
                        member->member + "`");
                analyzeExpr(member->object.get(),
                            &candidates.front());
                objectType = makeUnknownType();
                handledObject = true;
            }
        }
        if (!handledObject) {
            objectType = analyzeExpr(member->object.get());
        }
    }
    analyzeMemberResult(member, objectType, type);
    return false;
}
ResolvedType SemanticAnalyzer::analyzeExpr(
    Expr* expr,
    const ResolvedType* expectedType,
    bool allowNegativeIntegerMagnitude,
    bool valueRequired,
    SourceSpan negatedSpan) {
    // An unknown parameter (notably the intentionally dynamic `print`/`println`
    // prelude parameter) is not a contextual type. Passing it into branch
    // analysis makes an otherwise inferable inline if/pick collapse to Unknown,
    // which later lowers as a void runtime argument. Preserve normal inference
    // whenever the caller has no concrete expected type.
    if (expectedType && expectedType->isUnknown()) {
        // One exception: an expected choice type that was itself
        // rejected (for example `W[Span[Int32]]`, CAT0114 at the
        // annotation) still identifies its cases, so constructing
        // one here is not a second undefined-name cascade. The
        // ident/call paths below suppress that cascade; every
        // other expression keeps normal inference.
        const IdentExpr* caseIdent = dynamic_cast<IdentExpr*>(expr);
        if (!caseIdent) {
            if (const auto* call = dynamic_cast<CallExpr*>(expr)) {
                caseIdent = dynamic_cast<IdentExpr*>(call->callee.get());
            }
        }
        const ChoiceInfo* expectedChoice =
            caseIdent ? lookupChoiceForType(*expectedType) : nullptr;
        // A collection literal under a rejected element type
        // (`Vec[W[Span[Int32]]]`) likewise keeps its expected
        // type so each element case reaches the suppression
        // above instead of cascading as a bare case.
        const bool collectionLiteral =
            dynamic_cast<ArrayExpr*>(expr) &&
            (expectedType->name == "Vec" ||
             expectedType->name == "Array" ||
             expectedType->name == "Set" ||
             expectedType->name == "Map" ||
             expectedType->name == "Queue");
        if (!collectionLiteral &&
            (!expectedChoice ||
             !expectedChoice->variants.contains(caseIdent->name))) {
            expectedType = nullptr;
        }
    }
    // A registered branch tail / generic argument holding a
    // bare case defers until its sibling branches or generic
    // binding determine the expected type (see
    // registerDeferredBareCase); the frame resolves it once.
    if (tryDeferBareCaseExpr(expr, expectedType, valueRequired)) {
        return makeUnknownType();
    }
    ResolvedType type = makeUnknownType();

    if (dynamic_cast<BoolExpr*>(expr)) {
        type = makePlainType("Bool");
    } else if (dynamic_cast<CharExpr*>(expr)) {
        type = makePlainType("Char");
    } else if (auto* intExpr = dynamic_cast<IntExpr*>(expr)) {
        const auto literal = parseIntegerLiteralText(intExpr->value);
        if (!literal.valid) {
            reportError(intExpr, "Malformed integer literal '" + intExpr->value + "'.", "CAT0107");
        } else {
            const auto fitsTarget = [&](const std::string& targetName) {
                return allowNegativeIntegerMagnitude
                    ? integerLiteralFitsNegatedTarget(literal.magnitude, targetName, target)
                    : integerLiteralFitsTarget(literal.magnitude, targetName, target);
            };
            if (!literal.suffix.empty()) {
                const auto suffixType = resolveNumericLiteralSuffixType(literal.suffix);
                if (!suffixType.has_value()) {
                    reportError(intExpr, "Unknown numeric literal suffix: " + literal.suffix, "CAT0107");
                } else {
                    type = *suffixType;
                    if (!fitsTarget(type.name)) {
                        reportError(
                            spanOr(negatedSpan, intExpr->span),
                            "Integer literal '" +
                                std::string(allowNegativeIntegerMagnitude ? "-" : "") +
                                displayIntegerMagnitude(literal) + "' does not fit target type " + type.name + "." +
                                integerRangeHint(type.name), "CAT0107");
                    }
                }
            } else if (shouldUseExpectedIntegerType(expectedType) || shouldUseExpectedFloatType(expectedType)) {
                type = *expectedType;
                if (!fitsTarget(type.name)) {
                    const std::string detail = shouldUseExpectedFloatType(expectedType)
                        ? "does not fit exactly in target type "
                        : "does not fit target type ";
                    reportError(
                        spanOr(negatedSpan, intExpr->span),
                        "Integer literal '" +
                            std::string(allowNegativeIntegerMagnitude ? "-" : "") +
                            displayIntegerMagnitude(literal) + "' " + detail + type.name + "." +
                            integerRangeHint(type.name), "CAT0107");
                }
            } else {
                type = makeIntegerLiteralType();
            }
        }
    } else if (auto* floatExpr = dynamic_cast<FloatExpr*>(expr)) {
        const auto literal = splitNumericLiteralText(floatExpr->value);
        if (!isValidFloatLiteralText(floatExpr->value)) {
            reportError(floatExpr, "Malformed float literal '" + floatExpr->value + "'.", "CAT0107");
        } else if (!literal.suffix.empty()) {
            const auto suffixType = resolveNumericLiteralSuffixType(literal.suffix);
            if (!suffixType.has_value()) {
                reportError(floatExpr, "Unknown numeric literal suffix: " + literal.suffix, "CAT0107");
            } else if (!isFloatTypeName(suffixType->name)) {
                reportError(floatExpr, "Float literal suffix must be Float32 or Float64, got " + literal.suffix + ".", "CAT0107");
                type = *suffixType;
            } else {
                type = *suffixType;
                if (!floatLiteralFitsTarget(literal.magnitude, type.name)) {
                    reportError(floatExpr, "Float literal '" + literal.magnitude + "' does not fit target type " + type.name + ".", "CAT0107");
                }
            }
        } else if (shouldUseExpectedFloatType(expectedType)) {
            type = *expectedType;
            if (!floatLiteralFitsTarget(literal.magnitude, type.name)) {
                reportError(floatExpr, "Float literal '" + literal.magnitude + "' does not fit target type " + type.name + ".", "CAT0107");
            }
        } else {
            type = makeFloatLiteralType();
        }
    } else if (dynamic_cast<StringExpr*>(expr)) {
        type = makeStrViewType();
    } else if (auto* closureExpr = dynamic_cast<ClosureExpr*>(expr)) {
        type = analyzeClosureExpr(closureExpr, expectedType);
    } else if (auto* fstringExpr = dynamic_cast<FStringExpr*>(expr)) {
        type = analyzeFStringExpr(fstringExpr);
    } else if (auto* tupleExpr = dynamic_cast<TupleExpr*>(expr)) {
        if (analyzeTupleExpr(tupleExpr, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* arrayExpr = dynamic_cast<ArrayExpr*>(expr)) {
        if (analyzeArrayExpr(arrayExpr, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        type = analyzeIfExpr(ifExpr, expectedType, valueRequired);
    } else if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        type = analyzePickExpr(pickExpr, expectedType, valueRequired);
    } else if (auto* shapeInit = dynamic_cast<ShapeInitExpr*>(expr)) {
        if (analyzeShapeInitExpr(shapeInit, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        if (analyzeIdentExpr(ident, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        if (analyzeIndexExpr(index, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        if (analyzeBorrowExpr(borrow, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
        if (analyzeUnaryExpr(unary, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        if (analyzeBinaryExpr(binary, expr, expectedType, type)) {
            return type;
        }
    } else if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (analyzeCallExpr(call, expectedType, type)) {
            recordCallStoreEffects(call);
            return type;
        }
    } else if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        if (analyzeMemberExpr(member, expr, expectedType, type)) {
            return type;
        }
    }

    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        // Calls analyzeCallExpr does not claim (builtin
        // container methods among them) fall through to the
        // generic call path above; their store effects are
        // recorded here, once their arguments are analyzed.
        recordCallStoreEffects(call);
    }
    // Confined raw-borrow confinement for the consuming expression
    // forms: operators, indexing, member access, borrowing,
    // tuple/collection literals and shape fields all store or
    // read the borrow outside its one legal sink (a `foreign c`
    // argument inside `raw { }`, checked at the call site).
    // Binding, `pick` scrutinee and `try` operand are the legal
    // local forms and never reach this check as children.
    {
        std::vector<const Expr*> consumed;
        const char* action = nullptr;
        if (const auto* binary = dynamic_cast<const BinaryExpr*>(expr)) {
            consumed = {binary->left.get(), binary->right.get()};
            action = "be used in an operator or comparison";
        } else if (const auto* unary = dynamic_cast<const UnaryExpr*>(expr)) {
            consumed = {unary->operand.get()};
            action = "be used in an operator or cast";
        } else if (const auto* index = dynamic_cast<const IndexExpr*>(expr)) {
            consumed = {index->object.get(), index->index.get()};
            action = "be indexed or used as an index";
        } else if (const auto* member = dynamic_cast<const MemberExpr*>(expr)) {
            consumed = {member->object.get()};
            action = "be read through a field or method";
        } else if (const auto* borrow = dynamic_cast<const BorrowExpr*>(expr)) {
            consumed = {borrow->target.get()};
            action = "be borrowed again";
        } else if (const auto* tuple = dynamic_cast<const TupleExpr*>(expr)) {
            for (const auto& element : tuple->elements) {
                consumed.push_back(element.get());
            }
            action = "be stored in a tuple";
        } else if (const auto* array = dynamic_cast<const ArrayExpr*>(expr)) {
            for (const auto& element : array->elements) {
                consumed.push_back(element.get());
            }
            action = "be stored in a collection";
        } else if (const auto* shapeInit =
                       dynamic_cast<const ShapeInitExpr*>(expr)) {
            for (const auto& field : shapeInit->fields) {
                consumed.push_back(field.value.get());
            }
            action = "be stored in a shape field";
        }
        if (action != nullptr) {
            for (const Expr* child : consumed) {
                const auto childIt = analysisResult.exprTypes.find(child);
                if (childIt != analysisResult.exprTypes.end() &&
                    containsRawBorrowType(childIt->second)) {
                    reportError(
                        child, rawBorrowConfinementMessage(action),
                        "CAT0115");
                }
            }
        }
    }

    analysisResult.exprTypes[expr] = type;
    return type;
}

} // namespace claw::frontend
