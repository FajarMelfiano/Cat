#include "claw_semantic/type_checking/sema/sema_internal.h"
#include "claw_semantic/type_checking/builtin_methods.h"
#include "claw_semantic/type_checking/choice_utils.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <cstddef>

namespace claw::frontend {

using namespace numeric_literals;
using namespace sema_detail;
void SemanticAnalyzer::analyzeResolvedCall(
    CallExpr* call, const ResolvedType* expectedType, ResolvedType& type,
    sema_detail::CallResolutionState& state, bool statementCall,
    bool isBuiltinPrint, const IdentExpr* calleeIdent) {
    auto& signature = state.signature;
    auto& methodSignature = state.methodSignature;
    auto& externalCall = state.externalCall;
    auto& opaqueExternalCall = state.opaqueExternalCall;
    auto& skipCalleeAnalysis = state.skipCalleeAnalysis;
    auto& opaqueExternalCallee = state.opaqueExternalCallee;
    auto& arenaMethodName = state.arenaMethodName;
    auto& arenaReceiverType = state.arenaReceiverType;
    auto& vecMethodName = state.vecMethodName;
    auto& vecReceiverType = state.vecReceiverType;
    auto& keyLookupMethodName = state.keyLookupMethodName;
    auto& keyLookupReceiverType = state.keyLookupReceiverType;
    if (signature) {
        // span() with zero arguments is the retained whole-collection
        // form; span(a, b) is the section 22 range form. Both share
        // one signature, so zero is accepted here and every other
        // count must match exactly.
        const bool wholeSpanForm = methodSignature.has_value() &&
            methodSignature->isBuiltin && methodSignature->name == "span" &&
            call->args.empty();
        if (!wholeSpanForm && call->args.size() != signature->paramTypes.size()) {
            // Every resolved signature is exact, `foreign c` and
            // imported module functions included (PRD section 22.6);
            // an untyped dependency call has no signature at all and
            // takes the opaque path above, never this check.
            const std::string calleeName = dynamic_cast<IdentExpr*>(call->callee.get())
                ? dynamic_cast<IdentExpr*>(call->callee.get())->name
                : describeCalleeExpr(call->callee.get());
            reportError(
                call->callee.get(),
                "Call to '" + calleeName + "' expects " +
                    std::to_string(signature->paramTypes.size()) +
                    (signature->paramTypes.size() == 1 ? " argument, got " : " arguments, got ") +
                    std::to_string(call->args.size()) +
                    argumentCountHint(calleeName, signature->paramTypes), "CAT0104");
        }

        std::unordered_map<std::string, std::string> scopeBindings;
        for (size_t i = 0; i < call->args.size(); ++i) {
            const ResolvedType* paramType = i < signature->paramTypes.size() ? &signature->paramTypes[i] : nullptr;
            ResolvedType argType;
            if (!isBuiltinPrint ||
                !analyzeBareCaseShowContext(call->args[i].get(), argType,
                                            true)) {
                argType = analyzeExpr(call->args[i].get(), paramType);
            }
            // A storing builtin (`push`/`try_push`/`replace` into
            // a Vec/Array, `alloc`/`try_alloc` into an Arena/Pool)
            // keeps its argument in the receiver: storing a
            // borrow-capture closure there is an escape even in
            // the owner's own scope, rejected here at `check`
            // instead of only at native admission.
            if ((vecMethodName == "push" || vecMethodName == "try_push") &&
                i == 0) {
                reportBorrowClosureStore(
                    call->args[i].get(), argType,
                    "in a " +
                        (vecReceiverType.has_value()
                             ? vecReceiverType->name
                             : std::string("Vec")) +
                        " with `" + vecMethodName + "(...)`");
            } else if (vecMethodName == "insert" &&
                       vecReceiverType.has_value() &&
                       (vecReceiverType->name == "Set" ||
                        vecReceiverType->name == "Map")) {
                // Both insert arguments are stored (a duplicate
                // key/element drops the incoming one, but the
                // stored form is the same escape either way).
                reportBorrowClosureStore(
                    call->args[i].get(), argType,
                    "in a " + vecReceiverType->name +
                        " with `insert(...)`");
            } else if (vecMethodName == "replace" && i == 1) {
                reportBorrowClosureStore(
                    call->args[i].get(), argType,
                    "in a " +
                        (vecReceiverType.has_value()
                             ? vecReceiverType->name
                             : std::string("collection")) +
                        " with `replace(...)`");
            } else if ((arenaMethodName == "alloc" ||
                        arenaMethodName == "try_alloc") &&
                       i == 0) {
                const std::string owner =
                    arenaReceiverType.has_value()
                        ? arenaReceiverType->name
                        : std::string("Arena");
                reportBorrowClosureStore(
                    call->args[i].get(), argType,
                    std::string("in ") +
                        (owner == "Arena" ? "an " : "a ") + owner +
                        " with `" + arenaMethodName + "(...)`");
            }
            if (isBuiltinPrint && isNumericLiteralType(argType)) {
                // Dynamic print parameters supply no concrete context.
                // Finish default literal inference, including range checks,
                // before the backend sees a literal-only pseudo-type.
                const ResolvedType inferredType = normalizeInferredLiteralType(argType);
                argType = analyzeExpr(call->args[i].get(), &inferredType);
            }
            if (argType.isOpaqueExternal()) {
                reportError(call->args[i].get(), opaqueExternalValueUseMessage(argType, "call argument"), "CAT0115");
                continue;
            }
            // The one legal sink for a confined raw borrow
            // (`raw CStr` / `raw Bytes` / `raw MutBytes`): the
            // exactly matching `foreign c` parameter inside
            // `raw { }`. A mutable borrow does not downgrade to
            // the read-only form and a read-only borrow never
            // upgrades: produce the form the signature declares
            // (`as_bytes()` vs `as_mut_bytes()`). Every other
            // call argument -- Cat functions, builtin storing
            // methods, print -- is a store or an escape.
            const bool foreignRawArg =
                signature->externalInfo.has_value() && rawDepth > 0 &&
                paramType && isRawBorrowTypeName(paramType->name) &&
                isRawBorrowTypeName(argType.name);
            if (containsRawBorrowType(argType) && !foreignRawArg) {
                reportError(
                    call->args[i].get(),
                    rawBorrowConfinementMessage(
                        "be passed to a Cat function, builtin or "
                        "storing call"),
                    "CAT0115");
                continue;
            }
            if (isBuiltinPrint && !isRuntimePrintableType(argType)) {
                // Name the one legal way to print this type
                // (integration batch 28): a bare "cannot print" leaves a
                // derive-Show user guessing whether println or
                // the derive is wrong.
                std::string printHint;
                if (argType.name == "Maybe") {
                    printHint = " Hint: handle the `Maybe` first, "
                        "for example `pick value { Some(v) { "
                        "println(v) } None { println(\"none\") } }`; "
                        "`println` prints scalars and text directly.";
                } else if (argType.name == "Result") {
                    printHint = " Hint: handle the `Result` first, "
                        "for example `pick value { Ok(v) { "
                        "println(v) } Fail(e) { println(e) } }`, or "
                        "propagate it with `try` in a "
                        "`Result`-returning function; `println` "
                        "prints scalars and text directly.";
                } else if (argType.name == "Vec" ||
                           argType.name == "Array" ||
                           argType.name == "Span" ||
                           argType.name == "Set" ||
                           argType.name == "Queue") {
                    printHint = " Hint: print its size with "
                        "`println(values.len())`, or walk it with "
                        "`scan item over values { println(item) }`; "
                        "`println` prints scalars and text directly, "
                        "not a whole collection.";
                } else if (argType.name == "Map") {
                    printHint = " Hint: print its size with "
                        "`println(values.len())`, or walk it with "
                        "`scan entry over values { println(entry.0) }` "
                        "(`entry.0` is the key, `entry.1` the value); "
                        "`println` prints scalars and text directly, "
                        "not a whole collection.";
                } else if (satisfiesContract(argType, "Show", {},
                                             currentBounds)) {
                    printHint = " Hint: this type implements "
                        "`Show`, so print its text with "
                        "`println(value.show())`; `println` itself "
                        "prints scalars and text directly.";
                } else if (argType.isGeneric) {
                    printHint = " Hint: bound the parameter with "
                        "`with " + argType.name + ": Show`, then "
                        "print its text with `println(value.show())`; "
                        "`println` itself prints scalars and text "
                        "directly.";
                } else if (lookupShapeForType(argType) ||
                           lookupChoiceForType(argType)) {
                    printHint = " Hint: add `@derive(Show)` to `" +
                        argType.name + "`, then print its text with "
                        "`println(value.show())`, or print one field "
                        "or payload at a time; `println` itself "
                        "prints scalars and text directly.";
                } else {
                    printHint = " Hint: print a scalar or text "
                        "value instead, for example a field, an "
                        "element, or `value.show()` when the type "
                        "implements `Show`.";
                }
                reportError(
                    call->args[i].get(),
                    "Builtin '" + calleeIdent->name + "' cannot print value of type " + argType.describeDiagnostic() + "." + printHint, "CAT0101");
                continue;
            }
            if (rawDepth == 0 &&
                ((paramType && isRawAddressType(*paramType)) || isRawAddressType(argType))) {
                reportError(
                    call->args[i].get(),
                    "Raw address values may only cross call boundaries inside raw blocks.", "CAT0115");
            }
            const bool scopesBound = !paramType ||
                bindSignatureScopes(*paramType, argType, *signature, scopeBindings, call->args[i].get());
            const ResolvedType instantiatedParam = paramType
                ? instantiateSignatureType(*paramType, scopeBindings)
                : makeUnknownType();
            if (!keyLookupMethodName.empty() && i == 0 && paramType &&
                argType.viewKind == "ref mut") {
                // The lookup key is read-only by contract
                // (`get(ref K)`, `get_mut(ref K)`, `contains`,
                // `remove`): a `ref mut` key would suggest the
                // stored key can be changed through the lookup,
                // which would corrupt its stored hash. The
                // ordinary downgrade of a `ref mut` argument to
                // a `ref` parameter does not apply here; the
                // one form is `ref key`. For `get_mut` only the
                // value borrow is mutable, never the key.
                reportError(
                    call->args[i].get(),
                    "`" + keyLookupMethodName +
                        "` takes the key as `ref " +
                        keyLookupReceiverType->params.front()
                            .describeDiagnostic() +
                        "`, not `ref mut`: the key is only read "
                        "for the lookup, and a stored key must "
                        "never change under its hash. Hint: pass "
                        "`" + keyLookupMethodName + "(ref key)`" +
                        (keyLookupMethodName == "get_mut"
                             ? "; only the returned value borrow "
                               "is `ref mut`, the key stays "
                               "read-only."
                             : "."),
                    "CAT0101");
            } else if (!keyLookupMethodName.empty() && i == 0 &&
                       paramType && argType.viewKind.empty() &&
                       !argType.isUnknown() &&
                       canPassArgumentType(call->args[i].get(), argType,
                                           instantiatedParam)) {
                // An owned key that would silently auto-borrow
                // (a `String` key passed by value): the lookup
                // form is exactly `ref K`, so name it instead
                // of accepting a second spelling. The key is
                // only read for the search, never moved into
                // the container or changed under its hash.
                reportError(
                    call->args[i].get(),
                    "`" + keyLookupMethodName + "` takes the key "
                    "as `" +
                        instantiatedParam.describeDiagnostic() +
                        "`, but got `" +
                        argType.describeDiagnostic() +
                        "`. Hint: pass `" + keyLookupMethodName +
                        "(ref key)`; the key is only read for the "
                        "lookup, so it is borrowed, never moved or "
                        "changed" +
                        (keyLookupMethodName == "get_mut"
                             ? ", and only the returned value "
                               "borrow is `ref mut`."
                             : "."),
                    "CAT0101");
            }
            if (paramType && scopesBound && !canPassArgumentType(call->args[i].get(), argType, instantiatedParam)) {
                if (!arenaMethodName.empty() && arenaReceiverType.has_value() &&
                    !arenaReceiverType->params.empty()) {
                    const ResolvedType& payload = arenaReceiverType->params.front();
                    const std::string got = isNumericLiteralType(argType)
                        ? normalizeInferredLiteralType(argType).describeDiagnostic()
                        : argType.describeDiagnostic();
                    if (arenaMethodName == "alloc" || arenaMethodName == "try_alloc") {
                        reportError(
                            call->args[i].get(),
                            "`" + arenaMethodName + "` needs `" + payload.describeDiagnostic() +
                                "`, but got `" + got +
                                "`. Hint: this " +
                                (arenaReceiverType->name == "Pool"
                                     ? std::string("pool")
                                     : std::string("arena")) +
                                " stores `" + payload.describeDiagnostic() +
                                "` payloads; convert the value first or use an `" +
                                arenaReceiverType->name + "[" + got +
                                (arenaReceiverType->name == "Pool"
                                     ? std::string(", N]`.")
                                     : std::string("]`.")), "CAT0101");
                    } else {
                        reportError(
                            call->args[i].get(),
                            "this " +
                                (arenaReceiverType->name == "Pool"
                                     ? std::string("pool")
                                     : std::string("arena")) +
                                "'s `" + arenaMethodName + "` needs `Id[" +
                                payload.describeDiagnostic() + "]`, but got `" + got +
                                "`. Hint: pass a handle from this arena's `alloc` or "
                                "`try_alloc`.", "CAT0101");
                    }
                } else if ((vecMethodName == "push" || vecMethodName == "try_push" ||
                            (vecMethodName == "replace" && i == 1)) &&
                           vecReceiverType.has_value() &&
                           !vecReceiverType->params.empty()) {
                    const ResolvedType& element = vecReceiverType->params.front();
                    const std::string got = isNumericLiteralType(argType)
                        ? normalizeInferredLiteralType(argType).describeDiagnostic()
                        : argType.describeDiagnostic();
                    reportError(
                        call->args[i].get(),
                        "`" + vecMethodName + "` needs `" + element.describeDiagnostic() +
                            "`, but got `" + got +
                            "`. Hint: this " + vecReceiverType->name +
                            " stores `" + element.describeDiagnostic() +
                            "` elements; convert the value first or use a `" +
                            vecReceiverType->name + "[" + got +
                            (vecReceiverType->name == "Array" ? ", N]`." : "]`."), "CAT0101");
                } else if (!keyLookupMethodName.empty() && i == 0) {
                    // Owned key (or a wrong key type): name the
                    // one lookup form. The key is borrowed for
                    // the search only -- never moved, stored, or
                    // mutated -- so an owned argument is not
                    // consumed by a lookup.
                    reportError(
                        call->args[i].get(),
                        "`" + keyLookupMethodName + "` takes the "
                        "key as `" +
                            instantiatedParam.describeDiagnostic() +
                            "`, but got `" +
                            argType.describeDiagnostic() +
                            "`. Hint: pass `" + keyLookupMethodName +
                            "(ref key)`; the key is only read for "
                            "the lookup, so it is borrowed, never "
                            "moved or changed" +
                            (keyLookupMethodName == "get_mut"
                                 ? ", and only the returned value "
                                   "borrow is `ref mut`."
                                 : "."),
                        "CAT0101");
                } else if (isRawBorrowTypeName(instantiatedParam.name)) {
                    // Cat values never convert implicitly to a
                    // confined raw borrow: the producers are
                    // `text.as_c_str()` (must-use Result, pass
                    // the Ok payload), `bytes.as_bytes()` and
                    // `bytes.as_mut_bytes()` on byte storage.
                    const std::string producer =
                        instantiatedParam.name == "CStr"
                            ? "call `text.as_c_str()` and pass its Ok "
                              "payload, for example `pick "
                              "text.as_c_str() { Ok(c) { raw { "
                              "strlen(c) } } Fail(error) { ... } }`"
                            : instantiatedParam.name == "Bytes"
                            ? "call `data.as_bytes()` on a "
                              "`Vec[UInt8]`, `Span[UInt8]`, "
                              "`Array[UInt8, N]`, `Str` or `String` "
                              "at the call site, for example "
                              "`raw { write(fd, data.as_bytes()) }`; "
                              "the length travels with the pointer, "
                              "so no separate count is passed"
                            : "call `buffer.as_mut_bytes()` on a "
                              "mutable `Vec[UInt8]` or "
                              "`Array[UInt8, N]` at the call site, "
                              "for example `raw { read(fd, "
                              "buffer.as_mut_bytes()) }`; a "
                              "read-only borrow or text can never "
                              "become mutable";
                    reportError(
                        call->args[i].get(),
                        "Call argument type mismatch: expected `raw " +
                            instantiatedParam.name + "`, got " +
                            argType.describeDiagnosticWithOrigin() +
                            ". Hint: " +
                            (instantiatedParam.name == "CStr"
                                 ? std::string("Cat text does not "
                                               "convert to `raw "
                                               "CStr` implicitly; ")
                                 : "Cat values do not convert to "
                                   "`raw " +
                                       instantiatedParam.name +
                                       "` implicitly; ") +
                            producer + ".",
                        "CAT0101");
                } else {
                    reportError(
                        call->args[i].get(),
                        "Call argument type mismatch: expected " + instantiatedParam.describeDiagnosticWithOrigin() +
                            ", got " + argType.describeDiagnosticWithOrigin() + "." +
                            mismatchHint(instantiatedParam, argType,
                                         "change the parameter type"), "CAT0101");
                }
            }
        }

        std::vector<std::string> returnScopes;
        collectNamedScopeNames(signature->returnType, returnScopes);
        for (const auto& scopeName : returnScopes) {
            if (std::find(signature->scopeParams.begin(), signature->scopeParams.end(), scopeName) != signature->scopeParams.end() &&
                scopeBindings.find(scopeName) == scopeBindings.end()) {
                reportError(call, "Could not work out which scope '" + scopeName + "' the return value belongs to.", "CAT0114");
            }
        }

        type = instantiateSignatureType(signature->returnType, scopeBindings);
        {
            // The result may borrow from every source in the
            // callee's return may-set (receiver counting as
            // source 0 for a method). It inherits a named
            // scope only when every source agrees on it: no
            // single scope name can name a union of scopes,
            // and the ownership may-set binds every owner
            // either way.
            std::vector<const Expr*> sourceExprs;
            const auto* memberCallee =
                dynamic_cast<const MemberExpr*>(call->callee.get());
            if (methodSignature.has_value() &&
                methodSignature->viewReturnFromReceiver &&
                memberCallee) {
                sourceExprs.push_back(memberCallee->object.get());
            } else if (methodSignature.has_value() &&
                       methodSignature->viewReturnSourceArg.has_value() &&
                       *methodSignature->viewReturnSourceArg <
                           call->args.size()) {
                sourceExprs.push_back(
                    call->args[*methodSignature->viewReturnSourceArg]
                        .get());
            } else {
                const bool methodReceiver =
                    methodSignature.has_value() &&
                    signature->receiverType.has_value();
                for (const size_t source :
                     signature->viewReturnSources()) {
                    if (methodReceiver && source == 0 &&
                        memberCallee) {
                        sourceExprs.push_back(
                            memberCallee->object.get());
                    } else {
                        const size_t argIndex =
                            methodReceiver ? source - 1 : source;
                        if (argIndex < call->args.size()) {
                            sourceExprs.push_back(
                                call->args[argIndex].get());
                        }
                    }
                }
            }
            std::optional<std::string> commonScope;
            bool scopeAgrees = !sourceExprs.empty();
            for (const Expr* sourceExpr : sourceExprs) {
                const ResolvedType* sourceType =
                    lookupExprType(sourceExpr);
                if (!sourceType) {
                    scopeAgrees = false;
                    break;
                }
                std::string scope = sourceType->viewScope;
                if (scope.empty() && !sourceType->params.empty() &&
                    (sourceType->name == "Maybe" ||
                     sourceType->name == "Result")) {
                    scope = sourceType->params.front().viewScope;
                }
                if (!commonScope.has_value()) {
                    commonScope = scope;
                } else if (*commonScope != scope) {
                    scopeAgrees = false;
                    break;
                }
            }
            if (scopeAgrees && commonScope.has_value() &&
                !commonScope->empty()) {
                if (type.isView() && type.viewScope.empty()) {
                    type.viewScope = *commonScope;
                } else if ((type.name == "Maybe" ||
                            type.name == "Result") &&
                           !type.params.empty() &&
                           type.params.front().isView() &&
                           type.params.front().viewScope.empty()) {
                    type.params.front().viewScope = *commonScope;
                }
            }
        }
    } else {
        if (!externalCall) {
            if (auto* calleeIdent = dynamic_cast<IdentExpr*>(call->callee.get())) {
                const auto sym = lookupSymbol(calleeIdent->name);
                if (sym && sym->kind == SymbolKind::Variable) {
                    reportError(calleeIdent, "Expression is not callable: " + calleeIdent->name, "CAT0104");
                }
            }
        }

        for (auto& arg : call->args) {
            const ResolvedType argType = analyzeExpr(arg.get());
            if (argType.isOpaqueExternal()) {
                reportError(arg.get(), opaqueExternalValueUseMessage(argType, "call argument"), "CAT0115");
            }
        }

        if (opaqueExternalCall) {
            type = opaqueExternalCallee.empty()
                ? makeOpaqueExternalCallType(call->callee.get())
                : makeOpaqueExternalType(opaqueExternalCallee);
        }
    }
}

} // namespace claw::frontend
