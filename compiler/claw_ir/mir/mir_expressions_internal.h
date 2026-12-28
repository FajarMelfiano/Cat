#pragma once

// Per-node-kind expression lowering entry points shared by
// mir_expressions.cpp, mir_operator_expressions.cpp, and
// mir_call_expressions.cpp (split out of mir_expressions.cpp
// in the i49 modular lane; the dispatch is lowerExpr in
// mir_call_expressions.cpp).
//
// Per-node-kind lowering split out of lowerExpr so a
// recursion level carries only that kind's locals; the
// monolithic -O0 frame (~81 KB measured) overflowed
// the stack on legal deep chains in Debug builds.
#include "claw_ir/mir/mir_internal.h"

namespace claw::frontend {

namespace mir_detail {

MirValue lowerTupleExpr(
    const SemanticAnalyzer& sema,
    const TupleExpr* tuple, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerArrayExpr(
    const SemanticAnalyzer& sema,
    const ArrayExpr* array, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerIfExpr(
    const SemanticAnalyzer& sema,
    const IfExpr* ifExpr, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerPickExpr(
    const SemanticAnalyzer& sema,
    const PickExpr* pickExpr, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerIdentExpr(
    const SemanticAnalyzer& sema,
    const IdentExpr* ident, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerMemberExpr(
    const SemanticAnalyzer& sema,
    const MemberExpr* member, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerIndexExpr(
    const SemanticAnalyzer& sema,
    const IndexExpr* index, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerBorrowExpr(
    const SemanticAnalyzer& sema,
    const BorrowExpr* borrow, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerUnaryExpr(
    const SemanticAnalyzer& sema,
    const UnaryExpr* unary, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerBinaryExpr(
    const SemanticAnalyzer& sema,
    const BinaryExpr* binary, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerShapeInitExpr(
    const SemanticAnalyzer& sema,
    const ShapeInitExpr* shapeInit, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerCallExpr(
    const SemanticAnalyzer& sema,
    const CallExpr* call, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);
MirValue lowerFStringExpr(
    const SemanticAnalyzer& sema,
    const FStringExpr* fstring, const Expr* expr,
    FunctionLoweringContext& context,
    size_t& blockIndex);

MirValue lowerIsExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    FunctionLoweringContext& context, size_t& blockIndex);

MirValue lowerLogicExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    FunctionLoweringContext& context, size_t& blockIndex);

MirValue lowerOperatorMethodExpr(
    const SemanticAnalyzer& sema, const BinaryExpr* binary,
    const Expr* expr, const std::string& opMethod,
    const std::string& fullMethodName,
    const FunctionSignature* opSignature,
    FunctionLoweringContext& context, size_t& blockIndex);

} // namespace mir_detail

} // namespace claw::frontend
