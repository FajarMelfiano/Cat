#include "claw_semantic/type_checking/sema/sema_bare_names_internal.h"
#include "claw_semantic/type_checking/numeric_literals.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <cctype>
#include <functional>

namespace claw::frontend {

using namespace sema_detail;

void SemanticAnalyzer::collectClosureResultExprs(
    ClosureExpr* closure, std::vector<Expr*>& out) {
    if (!closure) {
        return;
    }
    if (closure->bodyExpr) {
        out.push_back(closure->bodyExpr.get());
        return;
    }
    // Explicit returns anywhere in the body block -- including
    // inside an `if`/`pick` expression statement or nested in
    // another expression's branch block -- plus the block
    // tail. Nested closures keep their own returns and are
    // never descended into.
    std::function<void(BlockStmt*)> walkBlock;
    std::function<void(Expr*)> walkExpr;
    walkExpr = [&](Expr* expr) {
        if (!expr || dynamic_cast<ClosureExpr*>(expr)) {
            return;
        }
        if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
            walkExpr(ifExpr->condition.get());
            walkBlock(ifExpr->thenBlock.get());
            walkBlock(ifExpr->elseBlock.get());
        } else if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
            walkExpr(pickExpr->value.get());
            for (auto& branch : pickExpr->branches) {
                walkBlock(branch.body.get());
            }
        } else if (auto* call = dynamic_cast<CallExpr*>(expr)) {
            walkExpr(call->callee.get());
            for (auto& arg : call->args) {
                walkExpr(arg.get());
            }
        } else if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
            walkExpr(member->object.get());
        } else if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
            walkExpr(index->object.get());
            walkExpr(index->index.get());
        } else if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
            walkExpr(binary->left.get());
            walkExpr(binary->right.get());
        } else if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
            walkExpr(unary->operand.get());
        } else if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
            walkExpr(borrow->target.get());
        } else if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
            for (auto& element : tuple->elements) {
                walkExpr(element.get());
            }
        } else if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
            for (auto& element : array->elements) {
                walkExpr(element.get());
            }
        } else if (auto* shape = dynamic_cast<ShapeInitExpr*>(expr)) {
            for (auto& field : shape->fields) {
                walkExpr(field.value.get());
            }
        } else if (auto* fstring = dynamic_cast<FStringExpr*>(expr)) {
            for (auto& part : fstring->parts) {
                walkExpr(part.expr.get());
            }
        }
    };
    walkBlock = [&](BlockStmt* block) {
        if (!block) {
            return;
        }
        for (auto& stmt : block->statements) {
            if (auto* returnStmt =
                    dynamic_cast<ReturnStmt*>(stmt.get())) {
                if (returnStmt->value) {
                    out.push_back(returnStmt->value.get());
                    walkExpr(returnStmt->value.get());
                }
            } else if (auto* ifStmt =
                           dynamic_cast<IfStmt*>(stmt.get())) {
                walkExpr(ifStmt->condition.get());
                walkBlock(ifStmt->thenBlock.get());
                walkBlock(ifStmt->elseBlock.get());
            } else if (auto* loop =
                           dynamic_cast<LoopStmt*>(stmt.get())) {
                walkExpr(loop->condition.get());
                walkBlock(loop->body.get());
            } else if (auto* scan =
                           dynamic_cast<ScanStmt*>(stmt.get())) {
                walkExpr(scan->iterable.get());
                walkBlock(scan->body.get());
            } else if (auto* pick =
                           dynamic_cast<PickStmt*>(stmt.get())) {
                walkExpr(pick->value.get());
                for (auto& branch : pick->branches) {
                    walkBlock(branch.body.get());
                }
            } else if (auto* nested =
                           dynamic_cast<BlockStmt*>(stmt.get())) {
                walkBlock(nested);
            } else if (auto* scope =
                           dynamic_cast<ScopeStmt*>(stmt.get())) {
                walkBlock(scope->body.get());
            } else if (auto* raw =
                           dynamic_cast<RawStmt*>(stmt.get())) {
                walkBlock(raw->body.get());
            } else if (auto* tryStmt =
                           dynamic_cast<TryStmt*>(stmt.get())) {
                walkExpr(tryStmt->expr.get());
                walkBlock(tryStmt->failBlock.get());
            } else if (auto* bind =
                           dynamic_cast<BindingStmt*>(stmt.get())) {
                walkExpr(bind->value.get());
            } else if (auto* assign =
                           dynamic_cast<AssignStmt*>(stmt.get())) {
                walkExpr(assign->target.get());
                walkExpr(assign->value.get());
            } else if (auto* exprStmt =
                           dynamic_cast<ExprStmt*>(stmt.get())) {
                walkExpr(exprStmt->expr.get());
            }
        }
    };
    walkBlock(closure->bodyBlock.get());
    if (Expr* tail = bareBlockTailExpr(closure->bodyBlock.get())) {
        if (std::find(out.begin(), out.end(), tail) == out.end()) {
            out.push_back(tail);
        }
    }
}

bool SemanticAnalyzer::bareCaseExprShadowed(Expr* expr) const {
    bool shadowed = false;
    bareCaseHead(expr, shadowed);
    return shadowed;
}

std::optional<ResolvedType> SemanticAnalyzer::peekBareCaseExprType(
    Expr* expr) const {
    if (!expr) {
        return std::nullopt;
    }
    // A construct whose candidates already collapse to one
    // fully determined type peeks as that type. Peeking only
    // filters candidates and binds generic leaves; the final
    // analysis against the determined type validates the
    // expression itself, so a peek can never accept a value
    // the context did not select.
    if (!bareCaseNamesInExpectedPosition(expr).empty() &&
        !bareCaseExprShadowed(expr)) {
        const std::vector<ResolvedType> candidates =
            bareCaseConstructCandidates(expr);
        if (candidates.size() == 1 &&
            !typeHasUnknownLeaf(candidates.front())) {
            return candidates.front();
        }
    }
    if (dynamic_cast<BoolExpr*>(expr)) {
        return makePlainType("Bool");
    }
    if (dynamic_cast<CharExpr*>(expr)) {
        return makePlainType("Char");
    }
    if (auto* intExpr = dynamic_cast<IntExpr*>(expr)) {
        const auto literal =
            numeric_literals::parseIntegerLiteralText(intExpr->value);
        if (!literal.suffix.empty()) {
            return numeric_literals::resolveNumericLiteralSuffixType(
                literal.suffix);
        }
        return numeric_literals::makeIntegerLiteralType();
    }
    if (auto* floatExpr = dynamic_cast<FloatExpr*>(expr)) {
        const auto literal =
            numeric_literals::splitNumericLiteralText(floatExpr->value);
        if (!literal.suffix.empty()) {
            return numeric_literals::resolveNumericLiteralSuffixType(
                literal.suffix);
        }
        return numeric_literals::makeFloatLiteralType();
    }
    if (dynamic_cast<StringExpr*>(expr)) {
        return makeStrViewType();
    }
    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        const auto sym = lookupSymbol(ident->name);
        if (sym && sym->kind == SymbolKind::Variable) {
            return sym->type;
        }
        return std::nullopt;
    }
    if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        if (binary->op == "is" || binary->op == "==" ||
            binary->op == "!=" || binary->op == "<" ||
            binary->op == "<=" || binary->op == ">" ||
            binary->op == ">=" || binary->op == "and" ||
            binary->op == "or" || binary->op == "in") {
            return makePlainType("Bool");
        }
        if (binary->op == ".." || binary->op == "..=") {
            const auto left = peekBareCaseExprType(binary->left.get());
            if (left.has_value()) {
                ResolvedType range = makePlainType("Range");
                range.params.push_back(
                    numeric_literals::normalizeInferredLiteralType(
                        *left));
                return range;
            }
            return std::nullopt;
        }
        const auto left = peekBareCaseExprType(binary->left.get());
        if (left.has_value() && !left->isGeneric) {
            const std::string method = binary->op == "+"   ? "add"
                                       : binary->op == "-" ? "sub"
                                       : binary->op == "*" ? "mul"
                                       : binary->op == "/" ? "div"
                                                           : "";
            if (!method.empty()) {
                if (const auto signature = lookupMethodSignature(
                        peelRefType(*left), method, 1)) {
                    return signature->function.returnType;
                }
            }
            if (numeric_literals::isConcreteNumericType(*left) ||
                numeric_literals::isNumericLiteralType(*left)) {
                return left;
            }
        }
        return std::nullopt;
    }
    if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
        if (unary->op == "not") {
            return makePlainType("Bool");
        }
        return peekBareCaseExprType(unary->operand.get());
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        const auto target = peekBareCaseExprType(borrow->target.get());
        if (!target.has_value()) {
            return std::nullopt;
        }
        return asViewType(peelRefType(*target),
                          borrow->isMutable ? "ref mut" : "ref");
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        if (tuple->elements.empty()) {
            return makePlainType("Unit");
        }
        ResolvedType type;
        type.name = "Tuple";
        type.category = TypeCategory::Plain;
        for (auto& element : tuple->elements) {
            const auto elementType =
                peekBareCaseExprType(element.get());
            if (!elementType.has_value()) {
                return std::nullopt;
            }
            type.params.push_back(
                numeric_literals::normalizeInferredLiteralType(
                    *elementType));
        }
        return type;
    }
    if (auto* shape = dynamic_cast<ShapeInitExpr*>(expr)) {
        const ShapeInfo* info = lookupShape(shape->name);
        if (!info) {
            return std::nullopt;
        }
        ResolvedType type = makeOwnedType(shape->name);
        type.nominalIdentity =
            typeCatalog.nominalIdentityFor(shape->name);
        for (const std::string& param : info->typeParams) {
            type.params.push_back(makeUnknownType(param));
        }
        for (auto& field : shape->fields) {
            const auto fieldIt = info->fields.find(field.name);
            if (fieldIt == info->fields.end()) {
                continue;
            }
            if (const auto valueType =
                    peekBareCaseExprType(field.value.get())) {
                ResolvedType filled = fieldIt->second;
                mergeInferredType(filled, *valueType);
                std::unordered_map<std::string, ResolvedType>
                    bindings;
                extractUnknownBindings(fieldIt->second, filled,
                                       bindings);
                type = applyUnknownBindings(type, bindings);
            }
        }
        return type;
    }
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        const auto object = peekBareCaseExprType(member->object.get());
        if (!object.has_value()) {
            return std::nullopt;
        }
        const ResolvedType base = peelRefType(*object);
        if (base.name == "Tuple") {
            const auto index =
                parseTupleProjectionIndex(member->member);
            if (index.has_value() && *index < base.params.size()) {
                return adaptMemberType(*object, base.params[*index]);
            }
            return std::nullopt;
        }
        if (const ShapeInfo* info = lookupShapeForType(base);
            info && info->fields.contains(member->member)) {
            std::unordered_map<std::string, ResolvedType> bindings;
            for (size_t i = 0; i < info->typeParams.size() &&
                                i < base.params.size();
                 ++i) {
                bindings[info->typeParams[i]] = base.params[i];
            }
            ResolvedType fieldType = substituteType(
                info->fields.at(member->member), bindings);
            return adaptMemberType(*object, fieldType);
        }
        return std::nullopt;
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        const auto object = peekBareCaseExprType(index->object.get());
        if (!object.has_value() || object->params.empty()) {
            return std::nullopt;
        }
        if (object->name == "Vec" || object->name == "Array" ||
            object->name == "Span") {
            return object->params.front();
        }
        return std::nullopt;
    }
    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (auto* member =
                dynamic_cast<MemberExpr*>(call->callee.get())) {
            const auto receiver =
                peekBareCaseExprType(member->object.get());
            if (receiver.has_value()) {
                if (const auto signature = lookupMethodSignature(
                        peelRefType(*receiver), member->member,
                        call->args.size())) {
                    return signature->function.returnType;
                }
            }
            const std::vector<ResolvedType> candidates =
                bareCaseConstructCandidates(expr);
            if (candidates.size() == 1 &&
                !typeHasUnknownLeaf(candidates.front())) {
                return candidates.front();
            }
            return std::nullopt;
        }
        if (auto* ident =
                dynamic_cast<IdentExpr*>(call->callee.get())) {
            const auto sym = lookupSymbol(ident->name);
            if (sym && sym->kind == SymbolKind::Variable &&
                sym->type.name == "Fn" && !sym->type.params.empty()) {
                return sym->type.params.back();
            }
            const FunctionSignature* signature =
                lookupFunctionSignature(ident->name);
            if (signature && !signature->isGeneric()) {
                return signature->returnType;
            }
            const std::vector<ResolvedType> candidates =
                bareCaseConstructCandidates(expr);
            if (candidates.size() == 1 &&
                !typeHasUnknownLeaf(candidates.front())) {
                return candidates.front();
            }
        }
        if (dynamic_cast<ClosureExpr*>(call->callee.get())) {
            const std::vector<ResolvedType> candidates =
                bareCaseConstructCandidates(expr);
            if (candidates.size() == 1 &&
                !typeHasUnknownLeaf(candidates.front())) {
                return candidates.front();
            }
        }
        return std::nullopt;
    }
    if (dynamic_cast<FStringExpr*>(expr)) {
        return makeOwnedType("String");
    }
    return std::nullopt;
}

std::vector<ResolvedType>
SemanticAnalyzer::bareCaseConstructCandidates(Expr* expr) const {
    // Recursion and combination caps: candidate generation is
    // a filter, never a proof, so bailing out to plain
    // analysis on a pathological nest is always sound.
    static thread_local int depth = 0;
    if (!expr || depth > 64) {
        return {};
    }
    struct DepthGuard {
        int& depth;
        ~DepthGuard() { --depth; }
    };
    ++depth;
    DepthGuard guard{depth};

    const auto optionsFor = [this](Expr* node) {
        std::vector<ResolvedType> options;
        if (!node) {
            return options;
        }
        if (!bareCaseNamesInExpectedPosition(node).empty() &&
            !bareCaseExprShadowed(node)) {
            options = bareCaseConstructCandidates(node);
            if (!options.empty()) {
                return options;
            }
        }
        if (const auto peek = peekBareCaseExprType(node)) {
            options.push_back(*peek);
        }
        return options;
    };
    const std::function<ResolvedType(const ResolvedType&)>
        normalizeCandidate =
            [&normalizeCandidate](const ResolvedType& raw) {
                ResolvedType type =
                    numeric_literals::normalizeInferredLiteralType(raw);
                for (ResolvedType& param : type.params) {
                    param = normalizeCandidate(param);
                }
                return type;
            };
    const auto capOptions =
        [&normalizeCandidate](std::vector<ResolvedType> options) {
            for (ResolvedType& option : options) {
                option = normalizeCandidate(option);
            }
            options = distinctCandidateTypes(std::move(options));
            if (options.size() > 64) {
                options.clear();
            }
            return options;
        };

    if (auto* ident = dynamic_cast<IdentExpr*>(expr)) {
        if (bareCaseExprShadowed(expr)) {
            return {};
        }
        std::vector<ResolvedType> candidates;
        for (const auto& [name, info] : bareCaseOwners(ident->name)) {
            candidates.push_back(bareCaseChoiceType(name, info));
        }
        return capOptions(std::move(candidates));
    }

    if (auto* closure = dynamic_cast<ClosureExpr*>(expr)) {
        std::vector<ResolvedType> paramTypes;
        for (const auto& param : closure->params) {
            if (param.type) {
                // resolveTypeNode is non-const (it reports);
                // an annotated parameter type is read through
                // the type catalog spelling instead: only a
                // plain named type peeks soundly here, every
                // other spelling stays an unknown leaf the
                // expected `fn` type or the final analysis
                // resolves.
                ResolvedType type =
                    makeUnknownType(param.name);
                if (param.type->params.empty() &&
                    !param.type->isTuple &&
                    !param.type->isFnType &&
                    param.type->viewKind.empty()) {
                    type = makePlainType(param.type->name);
                    type.nominalIdentity =
                        typeCatalog.nominalIdentityFor(
                            param.type->name);
                    if (lookupChoice(param.type->name) ||
                        lookupShape(param.type->name)) {
                        type.category = TypeCategory::Owned;
                    }
                }
                paramTypes.push_back(type);
            } else {
                paramTypes.push_back(makeUnknownType(param.name));
            }
        }
        std::vector<Expr*> results;
        collectClosureResultExprs(closure, results);
        std::vector<std::vector<ResolvedType>> resultOptions;
        for (Expr* result : results) {
            // A result reading a closure parameter peeks as
            // that parameter's annotated type.
            if (auto* resultIdent =
                    dynamic_cast<IdentExpr*>(result)) {
                bool isParam = false;
                for (size_t i = 0; i < closure->params.size();
                     ++i) {
                    if (closure->params[i].name ==
                        resultIdent->name) {
                        resultOptions.push_back({paramTypes[i]});
                        isParam = true;
                        break;
                    }
                }
                if (isParam) {
                    continue;
                }
            }
            resultOptions.push_back(optionsFor(result));
        }
        std::vector<ResolvedType> returns =
            intersectCandidateOptions(resultOptions);
        if (returns.empty()) {
            returns.push_back(makeUnknownType());
        }
        std::vector<ResolvedType> candidates;
        for (const ResolvedType& returnType : returns) {
            ResolvedType type;
            type.name = "Fn";
            type.category = TypeCategory::Plain;
            type.params = paramTypes;
            type.params.push_back(returnType);
            candidates.push_back(type);
        }
        return capOptions(std::move(candidates));
    }

    if (auto* call = dynamic_cast<CallExpr*>(expr)) {
        if (isAnchorStaticConstructorCall(call->callee.get())) {
            std::vector<ResolvedType> candidates;
            if (call->args.size() == 1) {
                for (const ResolvedType& payload :
                     optionsFor(call->args.front().get())) {
                    ResolvedType type = makeOwnedType("Anchor");
                    type.params.push_back(peelRefType(payload));
                    candidates.push_back(type);
                }
            }
            return capOptions(std::move(candidates));
        }
        if (auto* member =
                dynamic_cast<MemberExpr*>(call->callee.get())) {
            // A method call construct: the return types of
            // the method on each receiver candidate (or the
            // peeked receiver), with generic leaves bound
            // from the arguments. Arity and argument
            // agreement are viability questions for the
            // context filter, not for generation.
            std::vector<ResolvedType> receivers =
                optionsFor(member->object.get());
            std::vector<ResolvedType> candidates;
            for (const ResolvedType& receiver : receivers) {
                const auto signature = lookupMethodSignature(
                    peelRefType(receiver), member->member,
                    call->args.size());
                if (!signature.has_value()) {
                    continue;
                }
                ResolvedType updated = receiver;
                for (size_t i = 0;
                     i < call->args.size() &&
                     i < signature->function.paramTypes.size();
                     ++i) {
                    for (const ResolvedType& option :
                         optionsFor(call->args[i].get())) {
                        ResolvedType filled =
                            signature->function.paramTypes[i];
                        ResolvedType adapted = option;
                        adapted.viewKind = filled.viewKind;
                        mergeInferredType(filled, adapted);
                        std::unordered_map<std::string,
                                           ResolvedType>
                            bindings;
                        extractUnknownBindings(
                            signature->function.paramTypes[i],
                            filled, bindings);
                        updated = applyUnknownBindings(updated,
                                                       bindings);
                        break;
                    }
                }
                ResolvedType returnType =
                    signature->function.returnType;
                std::unordered_map<std::string, ResolvedType>
                    bindings;
                extractUnknownBindings(receiver, updated, bindings);
                returnType =
                    applyUnknownBindings(returnType, bindings);
                candidates.push_back(returnType);
            }
            return capOptions(std::move(candidates));
        }
        auto* calleeIdent =
            dynamic_cast<IdentExpr*>(call->callee.get());
        if (calleeIdent && !bareCaseExprShadowed(expr) &&
            !bareCaseOwners(calleeIdent->name).empty() &&
            !lookupFunctionSignature(calleeIdent->name)) {
            std::vector<ResolvedType> candidates;
            for (const auto& [name, info] :
                 bareCaseOwners(calleeIdent->name)) {
                ResolvedType base = bareCaseChoiceType(name, info);
                const auto templates = substitutedPayloadTemplates(
                    info, base, calleeIdent->name);
                std::vector<ResolvedType> combos{base};
                for (size_t i = 0; i < call->args.size() &&
                                    i < templates.size();
                     ++i) {
                    const std::vector<ResolvedType> options =
                        optionsFor(call->args[i].get());
                    if (options.empty()) {
                        continue;
                    }
                    std::vector<ResolvedType> next;
                    for (const ResolvedType& combo : combos) {
                        for (const ResolvedType& option : options) {
                            ResolvedType filled = templates[i];
                            mergeInferredType(filled, option);
                            std::unordered_map<std::string,
                                               ResolvedType>
                                bindings;
                            extractUnknownBindings(
                                templates[i], filled, bindings);
                            next.push_back(applyUnknownBindings(
                                combo, bindings));
                        }
                    }
                    combos = capOptions(std::move(next));
                    if (combos.empty()) {
                        break;
                    }
                }
                candidates.insert(candidates.end(), combos.begin(),
                                  combos.end());
            }
            return capOptions(std::move(candidates));
        }
        if (calleeIdent) {
            const FunctionSignature* signature =
                lookupFunctionSignature(calleeIdent->name);
            if (signature && signature->isGeneric()) {
                if (!call->typeArgs.empty()) {
                    // Explicit type arguments already determine
                    // the argument positions in plain analysis.
                    return {};
                }
                std::vector<std::unordered_map<std::string,
                                               ResolvedType>>
                    combos{{}};
                for (size_t i = 0; i < call->args.size() &&
                                    i < signature->paramTypes.size();
                     ++i) {
                    const std::vector<ResolvedType> options =
                        optionsFor(call->args[i].get());
                    if (options.empty()) {
                        continue;
                    }
                    std::vector<std::unordered_map<
                        std::string, ResolvedType>>
                        next;
                    for (const auto& combo : combos) {
                        for (const ResolvedType& option : options) {
                            auto bindings = combo;
                            const std::function<bool(
                                const ResolvedType&,
                                const ResolvedType&)>
                                bind = [&](const ResolvedType& pattern,
                                           const ResolvedType& actual) {
                                    if (pattern.isGeneric) {
                                        const auto it =
                                            bindings.find(pattern.name);
                                        if (it == bindings.end()) {
                                            bindings[pattern.name] =
                                                peelRefType(actual);
                                            return true;
                                        }
                                        const auto merged =
                                            mergeCandidateTypes(
                                                it->second, actual);
                                        if (!merged.has_value()) {
                                            return false;
                                        }
                                        it->second = *merged;
                                        return true;
                                    }
                                    if (pattern.params.size() !=
                                        actual.params.size()) {
                                        return true;
                                    }
                                    for (size_t j = 0;
                                         j < pattern.params.size();
                                         ++j) {
                                        if (!bind(pattern.params[j],
                                                  actual.params[j])) {
                                            return false;
                                        }
                                    }
                                    return true;
                                };
                            if (bind(signature->paramTypes[i],
                                     option)) {
                                next.push_back(bindings);
                            }
                        }
                    }
                    combos = std::move(next);
                    if (combos.empty() || combos.size() > 64) {
                        return {};
                    }
                }
                std::vector<ResolvedType> candidates;
                for (const auto& bindings : combos) {
                    candidates.push_back(substituteType(
                        signature->returnType, bindings));
                }
                return capOptions(std::move(candidates));
            }
            if (signature) {
                return {signature->returnType};
            }
            const auto sym = lookupSymbol(calleeIdent->name);
            if (sym && sym->kind == SymbolKind::Variable &&
                sym->type.name == "Fn" &&
                !sym->type.params.empty()) {
                return {sym->type.params.back()};
            }
            return {};
        }
        if (auto* closure =
                dynamic_cast<ClosureExpr*>(call->callee.get())) {
            std::vector<ResolvedType> candidates;
            for (const ResolvedType& fnType :
                 bareCaseConstructCandidates(closure)) {
                if (fnType.name == "Fn" && !fnType.params.empty()) {
                    ResolvedType returnType = fnType.params.back();
                    std::unordered_map<std::string, ResolvedType>
                        bindings;
                    for (size_t i = 0;
                         i < call->args.size() &&
                         i + 1 < fnType.params.size();
                         ++i) {
                        if (const auto peek = peekBareCaseExprType(
                                call->args[i].get())) {
                            extractUnknownBindings(
                                fnType.params[i], *peek, bindings);
                        }
                    }
                    candidates.push_back(
                        applyUnknownBindings(returnType, bindings));
                }
            }
            return capOptions(std::move(candidates));
        }
        const auto calleePeek =
            peekBareCaseExprType(call->callee.get());
        if (calleePeek.has_value() && calleePeek->name == "Fn" &&
            !calleePeek->params.empty()) {
            return {calleePeek->params.back()};
        }
        return {};
    }

    if (auto* ifExpr = dynamic_cast<IfExpr*>(expr)) {
        std::vector<std::vector<ResolvedType>> tails;
        if (Expr* tail = bareBlockTailExpr(ifExpr->thenBlock.get())) {
            tails.push_back(optionsFor(tail));
        }
        if (Expr* tail = bareBlockTailExpr(ifExpr->elseBlock.get())) {
            tails.push_back(optionsFor(tail));
        }
        return capOptions(intersectCandidateOptions(tails));
    }
    if (auto* pickExpr = dynamic_cast<PickExpr*>(expr)) {
        std::vector<std::vector<ResolvedType>> tails;
        for (auto& branch : pickExpr->branches) {
            if (Expr* tail = bareBlockTailExpr(branch.body.get())) {
                tails.push_back(optionsFor(tail));
            }
        }
        return capOptions(intersectCandidateOptions(tails));
    }
    if (auto* array = dynamic_cast<ArrayExpr*>(expr)) {
        const std::string collectionName =
            array->isVec    ? "Vec"
            : array->isSet  ? "Set"
            : array->isMap  ? "Map"
                            : "Array";
        if (array->isMap) {
            std::vector<std::vector<ResolvedType>> keys;
            std::vector<std::vector<ResolvedType>> values;
            for (size_t i = 0; i < array->elements.size(); ++i) {
                (i % 2 == 0 ? keys : values)
                    .push_back(optionsFor(array->elements[i].get()));
            }
            const std::vector<ResolvedType> keyTypes =
                intersectCandidateOptions(keys);
            const std::vector<ResolvedType> valueTypes =
                intersectCandidateOptions(values);
            std::vector<ResolvedType> candidates;
            for (const ResolvedType& key : keyTypes) {
                for (const ResolvedType& value : valueTypes) {
                    ResolvedType type = makeOwnedType("Map");
                    type.params.push_back(peelRefType(
                        numeric_literals::
                            normalizeInferredLiteralType(key)));
                    type.params.push_back(peelRefType(
                        numeric_literals::
                            normalizeInferredLiteralType(value)));
                    candidates.push_back(type);
                }
            }
            if (candidates.empty() && array->elements.empty()) {
                ResolvedType type = makeOwnedType("Map");
                type.params.push_back(makeUnknownType("K"));
                type.params.push_back(makeUnknownType("V"));
                candidates.push_back(type);
            }
            return capOptions(std::move(candidates));
        }
        std::vector<std::vector<ResolvedType>> elements;
        for (auto& element : array->elements) {
            elements.push_back(optionsFor(element.get()));
        }
        std::vector<ResolvedType> candidates;
        for (const ResolvedType& element :
             intersectCandidateOptions(elements)) {
            ResolvedType type = makeOwnedType(collectionName);
            type.params.push_back(peelRefType(
                numeric_literals::normalizeInferredLiteralType(
                    element)));
            if (collectionName == "Array") {
                type.params.push_back(makePlainType(
                    std::to_string(array->elements.size())));
            }
            candidates.push_back(type);
        }
        if (candidates.empty() && array->elements.empty()) {
            ResolvedType type = makeOwnedType(collectionName);
            type.params.push_back(makeUnknownType("T"));
            if (collectionName == "Array") {
                type.params.push_back(makePlainType("0"));
            }
            candidates.push_back(type);
        }
        return capOptions(std::move(candidates));
    }
    if (auto* tuple = dynamic_cast<TupleExpr*>(expr)) {
        std::vector<ResolvedType> combos;
        ResolvedType base;
        base.name = "Tuple";
        base.category = TypeCategory::Plain;
        combos.push_back(base);
        for (auto& element : tuple->elements) {
            const std::vector<ResolvedType> options =
                optionsFor(element.get());
            if (options.empty()) {
                return {};
            }
            std::vector<ResolvedType> next;
            for (const ResolvedType& combo : combos) {
                for (const ResolvedType& option : options) {
                    ResolvedType type = combo;
                    type.params.push_back(peelRefType(
                        numeric_literals::
                            normalizeInferredLiteralType(option)));
                    next.push_back(type);
                }
            }
            combos = capOptions(std::move(next));
            if (combos.empty()) {
                return {};
            }
        }
        return combos;
    }
    if (auto* member = dynamic_cast<MemberExpr*>(expr)) {
        std::vector<ResolvedType> candidates;
        for (const ResolvedType& object :
             optionsFor(member->object.get())) {
            const ResolvedType base = peelRefType(object);
            if (base.name == "Tuple") {
                const auto index =
                    parseTupleProjectionIndex(member->member);
                if (index.has_value() &&
                    *index < base.params.size()) {
                    candidates.push_back(
                        adaptMemberType(object, base.params[*index]));
                }
                continue;
            }
            if (const ShapeInfo* info = lookupShapeForType(base);
                info && info->fields.contains(member->member)) {
                std::unordered_map<std::string, ResolvedType>
                    bindings;
                for (size_t i = 0; i < info->typeParams.size() &&
                                    i < base.params.size();
                     ++i) {
                    bindings[info->typeParams[i]] = base.params[i];
                }
                ResolvedType fieldType = substituteType(
                    info->fields.at(member->member), bindings);
                candidates.push_back(
                    adaptMemberType(object, fieldType));
            }
        }
        return capOptions(std::move(candidates));
    }
    if (auto* index = dynamic_cast<IndexExpr*>(expr)) {
        std::vector<ResolvedType> candidates;
        for (const ResolvedType& object :
             optionsFor(index->object.get())) {
            if ((object.name == "Vec" || object.name == "Array" ||
                 object.name == "Span") &&
                !object.params.empty()) {
                candidates.push_back(object.params.front());
            }
        }
        return capOptions(std::move(candidates));
    }
    if (auto* borrow = dynamic_cast<BorrowExpr*>(expr)) {
        std::vector<ResolvedType> candidates;
        for (const ResolvedType& target :
             optionsFor(borrow->target.get())) {
            candidates.push_back(asViewType(
                peelRefType(target),
                borrow->isMutable ? "ref mut" : "ref"));
        }
        return capOptions(std::move(candidates));
    }
    if (auto* binary = dynamic_cast<BinaryExpr*>(expr)) {
        if (binary->op == "is" || binary->op == "==" ||
            binary->op == "!=" || binary->op == "<" ||
            binary->op == "<=" || binary->op == ">" ||
            binary->op == ">=" || binary->op == "and" ||
            binary->op == "or" || binary->op == "in") {
            return {makePlainType("Bool")};
        }
        if (const auto peek = peekBareCaseExprType(expr)) {
            return {*peek};
        }
        return {};
    }
    if (auto* unary = dynamic_cast<UnaryExpr*>(expr)) {
        if (unary->op == "not") {
            return {makePlainType("Bool")};
        }
        return optionsFor(unary->operand.get());
    }
    if (dynamic_cast<FStringExpr*>(expr)) {
        return {makeOwnedType("String")};
    }
    if (const auto peek = peekBareCaseExprType(expr)) {
        return {*peek};
    }
    return {};
}

void SemanticAnalyzer::reportBareCaseAmbiguous(
    Expr* expr, const std::vector<ResolvedType>& candidates,
    const std::string& contextPhrase) {
    const std::string spelled = bareConstructSpelling(expr);
    std::string message;
    if (!spelled.empty()) {
        message = "`" + spelled + "` could be a case of " +
                  candidateListPhrase(candidates) + ", and " +
                  contextPhrase +
                  ", so its type is not determined. Hint: annotate "
                  "the value first, for example `val value: " +
                  candidates.front().describeDiagnostic() + " = " + spelled +
                  "`, then use `value` here.";
    } else {
        message = "This expression could have type " +
                  candidateListPhrase(candidates) + ", and " +
                  contextPhrase +
                  ", so its type is not determined. Hint: annotate "
                  "the value with the type you mean first, then use "
                  "that binding here.";
    }
    reportError(expr, message, "CAT0116");
}

namespace sema_detail {

bool bareArgOptionViable(const ResolvedType& option,
                         const ResolvedType& pattern) {
    if (pattern.isUnknown() || option.isUnknown()) {
        return true;
    }
    if (numeric_literals::isNumericLiteralType(option)) {
        return numeric_literals::isConcreteNumericType(pattern) ||
               numeric_literals::isNumericLiteralType(pattern);
    }
    const ResolvedType actual = peelRefType(
        numeric_literals::normalizeInferredLiteralType(option));
    const ResolvedType expected = peelRefType(pattern);
    if (actual.name == "Fn" && expected.name == "Fn") {
        if (actual.params.size() != expected.params.size()) {
            return false;
        }
        for (size_t i = 0; i < actual.params.size(); ++i) {
            if (!mergeCandidateTypes(actual.params[i],
                                     expected.params[i])
                     .has_value()) {
                return false;
            }
        }
        return true;
    }
    return canAssignType(actual, expected) ||
           sameType(actual, expected);
}

std::string undeterminedExampleType(
    const SemanticAnalyzer& sema, const ResolvedType& candidate) {
    if (const ChoiceInfo* info = sema.lookupChoiceForType(candidate)) {
        return spelledChoiceType(candidate.name, info);
    }
    return candidate.describeDiagnostic();
}

} // namespace sema_detail

} // namespace claw::frontend
