#include "claw_ownership/ownership_borrow_internal.h"

#include "claw_semantic/type_checking/sema.h"
#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <limits>

// Helper-store proof helpers (integrasi59 residual
// split from ownership_borrow_sibling_transfers.cpp
// to keep both files modular): the no-guard keeping
// store exemption and the harmless-expression /
// header-read grammar the returning-helper proof
// reads.
namespace claw::frontend {

using namespace ownership_detail;

void OwnershipChecker::recordNoGuardStoreExemptions(
    const Expr* call, Expr* arg,
    const IdentExpr* containerRoot) {
    if (!call || !arg || !containerRoot) {
        return;
    }
    const auto containerIt =
        varStates.find(containerRoot->name);
    if (containerIt == varStates.end() ||
        containerIt->second.bindingIdentity.empty() ||
        containerIt->second.isStaticBorrow) {
        return;
    }
    const std::function<void(Expr*)> collect =
        [&](Expr* node) {
            if (!node) {
                return;
            }
            if (auto* ident =
                    dynamic_cast<IdentExpr*>(node)) {
                if (ident->name == containerRoot->name) {
                    return;
                }
                const auto elementIt =
                    varStates.find(ident->name);
                if (elementIt == varStates.end() ||
                    !elementIt->second.activeBorrows
                         .empty() ||
                    elementIt->second.bindingIdentity
                        .empty() ||
                    !elementIt->second.type->viewKind
                         .empty() ||
                    (elementIt->second.type->name !=
                         "Fn" &&
                     !elementIt->second.type->isGeneric)) {
                    return;
                }
                storedSiblingExemptions.insert(
                    {call,
                     elementIt->second.bindingIdentity,
                     containerIt->second
                         .bindingIdentity});
                return;
            }
            if (auto* array =
                    dynamic_cast<ArrayExpr*>(node)) {
                for (size_t i = 0;
                     i < array->elements.size(); ++i) {
                    if (array->isMap && i % 2 == 0) {
                        continue;
                    }
                    collect(array->elements[i].get());
                }
                return;
            }
            if (auto* shape =
                    dynamic_cast<ShapeInitExpr*>(node)) {
                for (auto& field : shape->fields) {
                    collect(field.value.get());
                }
                return;
            }
            if (auto* tuple =
                    dynamic_cast<TupleExpr*>(node)) {
                for (auto& element : tuple->elements) {
                    collect(element.get());
                }
                return;
            }
            if (auto* innerCall =
                    dynamic_cast<CallExpr*>(node)) {
                // A bound-result store nested in the
                // argument is a leaf: its own keeping
                // registration records its exemption
                // when it is checked.
                const auto method =
                    resolveMethodSignature(
                        innerCall->callee.get());
                if (method.has_value() &&
                    method->isBuiltin &&
                    (method->name == "try_push" ||
                     method->name == "insert" ||
                     method->name == "replace")) {
                    return;
                }
                const auto* calleeIdent =
                    dynamic_cast<const IdentExpr*>(
                        innerCall->callee.get());
                const auto* member =
                    dynamic_cast<const MemberExpr*>(
                        innerCall->callee.get());
                const bool wrapperCall =
                    innerCall->args.size() == 1 &&
                    ((calleeIdent &&
                      (calleeIdent->name == "Some" ||
                       calleeIdent->name == "Ok" ||
                       calleeIdent->name == "Err")) ||
                     (member && member->member == "new" &&
                      typeOfExpr(node).name ==
                          "Anchor"));
                if (wrapperCall) {
                    collect(
                        innerCall->args.front().get());
                }
                return;
            }
            const auto collectBranchTail =
                [&](const BlockStmt* block) {
                    if (!block ||
                        block->statements.empty()) {
                        return;
                    }
                    if (auto* tail =
                            dynamic_cast<ExprStmt*>(
                                block->statements.back()
                                    .get())) {
                        collect(tail->expr.get());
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
                for (auto& branch :
                     pickExpr->branches) {
                    collectBranchTail(
                        branch.body.get());
                }
                return;
            }
        };
    collect(arg);
}

namespace ownership_detail {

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
    if (dynamic_cast<const BoolExpr*>(expr) ||
        dynamic_cast<const IntExpr*>(expr) ||
        dynamic_cast<const FloatExpr*>(expr) ||
        dynamic_cast<const CharExpr*>(expr) ||
        dynamic_cast<const StringExpr*>(expr)) {
        // A literal mentions no binding: `return 7`
        // after the store does not mention the stored
        // value (integrasi59 residual: the literal
        // fell through to the mentioning default, so
        // every helper whose body returns a value
        // failed the keeping-store proof where the
        // Unit form was exact).
        return false;
    }
    // If/pick expressions and anything unlisted: treat
    // as mentioning, never guess a body is clean.
    return true;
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

// A harmless helper-body expression beside the store
// (integrasi59 residual: a helper whose body returns
// a value -- `kept.push(bag); return 7`,
// `return kept.len() as Int32`, `return Some(7)`,
// `return "kept".to_string()`, a bind or assign of
// the same forms): it mentions neither the stored
// value nor any call that could reach the container
// through a capture or an alias parameter, so it
// cannot drop, extract, call, or escape the stored
// element. Literals, other bindings, projections,
// arithmetic/casts, aggregate and wrapper literals
// of harmless parts, a capture-free closure, a
// header read (`len`/`is_empty`/`capacity`) of a
// place other than the value, and `to_string` on a
// text literal are harmless; every other call, a
// branch, a borrow, and an f-string (interpolation
// runs `Show`) keep the conflict. The target scan
// below separately admits the proven target only as
// a header read's receiver.
bool harmlessHelperExpr(const Expr* expr,
                        const std::string& valueName) {
    if (!expr) {
        return false;
    }
    if (dynamic_cast<const BoolExpr*>(expr) ||
        dynamic_cast<const IntExpr*>(expr) ||
        dynamic_cast<const FloatExpr*>(expr) ||
        dynamic_cast<const CharExpr*>(expr) ||
        dynamic_cast<const StringExpr*>(expr)) {
        return true;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        return ident->name != valueName;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return harmlessHelperExpr(member->object.get(),
                                  valueName);
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return harmlessHelperExpr(index->object.get(),
                                  valueName) &&
            harmlessHelperExpr(index->index.get(),
                               valueName);
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return harmlessHelperExpr(unary->operand.get(),
                                  valueName);
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return harmlessHelperExpr(binary->left.get(),
                                  valueName) &&
            harmlessHelperExpr(binary->right.get(),
                               valueName);
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (!harmlessHelperExpr(element.get(),
                                    valueName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (!harmlessHelperExpr(element.get(),
                                    valueName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (!harmlessHelperExpr(field.value.get(),
                                    valueName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        return closure->captures.empty();
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        const auto* calleeIdent =
            dynamic_cast<const IdentExpr*>(
                call->callee.get());
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        // A choice wrapper (`Some(7)`, a user variant
        // constructor) moves its payload and runs no
        // user code; `Anchor.new` allocates the cell.
        const bool wrapper =
            calleeIdent && !calleeIdent->name.empty() &&
            calleeIdent->name.front() >= 'A' &&
            calleeIdent->name.front() <= 'Z';
        const auto* memberObject =
            member ? dynamic_cast<const IdentExpr*>(
                         member->object.get())
                   : nullptr;
        const bool anchorNew =
            member && member->member == "new" &&
            memberObject &&
            memberObject->name == "Anchor" &&
            call->args.size() == 1;
        if (wrapper || anchorNew) {
            for (const auto& arg : call->args) {
                if (!harmlessHelperExpr(arg.get(),
                                        valueName)) {
                    return false;
                }
            }
            return true;
        }
        if (!member) {
            return false;
        }
        if (member->member == "len" ||
            member->member == "is_empty" ||
            member->member == "capacity") {
            const auto place =
                placeRootAndPath(member->object.get());
            if (!place.has_value() ||
                place->first == valueName) {
                return false;
            }
            for (const auto& arg : call->args) {
                if (!harmlessHelperExpr(arg.get(),
                                        valueName)) {
                    return false;
                }
            }
            return true;
        }
        if (member->member == "to_string" &&
            call->args.empty() &&
            dynamic_cast<const StringExpr*>(
                member->object.get())) {
            return true;
        }
        return false;
    }
    return false;
}

// The proven target is mentioned only as a header
// read's receiver (`return kept.len() as Int32`,
// `return Some(kept.len() as Int32)`): any other
// mention (a pop, a reset, a hand-off, returning
// the container itself) could drop the stored
// element before the carrier's last use.
bool targetOnlyHeaderRead(const Expr* expr,
                          const std::string& targetName) {
    if (!expr) {
        return true;
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        const auto* member =
            dynamic_cast<const MemberExpr*>(
                call->callee.get());
        if (member &&
            (member->member == "len" ||
             member->member == "is_empty" ||
             member->member == "capacity")) {
            const auto place =
                placeRootAndPath(member->object.get());
            if (place.has_value() &&
                place->first == targetName) {
                for (const auto& arg : call->args) {
                    if (!targetOnlyHeaderRead(
                            arg.get(), targetName)) {
                        return false;
                    }
                }
                return true;
            }
        }
        if (!targetOnlyHeaderRead(call->callee.get(),
                                  targetName)) {
            return false;
        }
        for (const auto& arg : call->args) {
            if (!targetOnlyHeaderRead(arg.get(),
                                      targetName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(expr)) {
        return ident->name != targetName;
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return targetOnlyHeaderRead(member->object.get(),
                                    targetName);
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return targetOnlyHeaderRead(index->object.get(),
                                    targetName) &&
            targetOnlyHeaderRead(index->index.get(),
                                 targetName);
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return targetOnlyHeaderRead(borrow->target.get(),
                                    targetName);
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return targetOnlyHeaderRead(unary->operand.get(),
                                    targetName);
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return targetOnlyHeaderRead(binary->left.get(),
                                    targetName) &&
            targetOnlyHeaderRead(binary->right.get(),
                                 targetName);
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (!targetOnlyHeaderRead(element.get(),
                                      targetName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (!targetOnlyHeaderRead(element.get(),
                                      targetName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (!targetOnlyHeaderRead(field.value.get(),
                                      targetName)) {
                return false;
            }
        }
        return true;
    }
    if (const auto* closure =
            dynamic_cast<const ClosureExpr*>(expr)) {
        for (const ClosureCapture& capture :
             closure->captures) {
            if (capture.name == targetName) {
                return false;
            }
        }
        return true;
    }
    return !exprMentionsName(expr, targetName);
}

} // namespace ownership_detail

} // namespace claw::frontend
