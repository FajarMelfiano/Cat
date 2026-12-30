#pragma once

// Helper internal borrow checker, dipakai bersama file
// ownership_borrow_*.cpp (pecahan ownership_borrows.cpp):
// kandidat token pinjaman dan bukti tempat harmless yang
// dipakai lintas modul borrow.
#include "claw_ownership/ownership_internal.h"

#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace claw::frontend {

struct CallExpr;
struct Expr;

namespace ownership_detail {

// Candidate identity is the owner binding plus access path
// (see the definition in ownership_borrows.cpp).
void addBorrowCandidate(std::vector<BorrowToken>& candidates,
                        const BorrowToken& token);
bool borrowCandidatesUsable(
    const std::vector<BorrowToken>& candidates);
void addStaticClaimCandidates(
    std::vector<BorrowToken>& candidates,
    const FunctionSignature* signature);

// Input expressions a call result may borrow from when the
// callee summary is exact (see ownership_borrows.cpp).
struct CallSourceInput {
    Expr* expr = nullptr;
    std::optional<std::set<std::vector<std::string>>> paths;
};
std::optional<std::vector<CallSourceInput>> callSourceInputExprs(
    CallExpr* call, const FunctionSignature* signature,
    const std::optional<MethodSignature>& methodSignature);

// Harmless-place proofs (ownership_borrow_harmless.cpp),
// also read by the sibling-transfer marking.
std::optional<std::pair<std::string, std::vector<std::string>>>
harmlessPlaceRootAndPath(const Expr* place);
std::optional<std::vector<std::string>>
parseHarmlessPlacePath(const std::string& placePath);
bool harmlessSegmentMatches(const std::string& place,
                            const std::string& step);
bool harmlessPlaceUnder(
    const std::vector<std::string>& place,
    const std::vector<std::string>& prefix);

// Helper-store proof grammar
// (ownership_borrow_helper_proof.cpp), read by the
// sibling-transfer marking: whether an expression
// mentions a binding, the place root/path descent,
// a harmless helper-body expression beside the
// store, and a target mentioned only as a header
// read's receiver.
bool exprMentionsName(const Expr* expr,
                      const std::string& name);
// Whether evaluating this expression may run user
// code (a call, an operator, a branch containing
// one): a plain place/borrow/literal/aggregate of
// such parts runs nothing, a closure literal only
// captures. Used to decide whether another call
// argument could mutate a place whose exact count
// a proof precondition relies on (integrasi63
// residual).
bool exprMayRunCode(const Expr* expr);
std::optional<std::pair<std::string,
                        std::vector<std::string>>>
placeRootAndPath(const Expr* place);
bool harmlessHelperExpr(const Expr* expr,
                        const std::string& valueName);
bool targetOnlyHeaderRead(
    const Expr* expr, const std::string& targetName,
    const std::vector<std::string>& targetPath = {});
// A scan iterable mentioning the proven target
// only as the read-only place being scanned
// (the target itself or its full `span()`,
// integrasi65 residual): the scan reads the
// elements in place and drops, extracts, and
// stores nothing by itself. Any other form
// (a call draining the target, a `clone()`
// copying its elements out) is judged as an
// ordinary side expression.
bool targetOnlyScanIterable(
    const Expr* expr, const std::string& targetName,
    const std::vector<std::string>& targetPath = {});
// An aggregate literal that moves the named value
// exactly once and nothing else that could run user
// code or drop it on the way (`Bag { fs: vec[m] }`,
// `Some(m)`, proven-distinct Map/Set literal keys).
bool aggregateMovesValueOnce(const Expr* expr,
                             const std::string& valueName);

// Helper-store proof local exact counts
// (ownership_borrow_helper_counts.cpp), read by
// the store proof walk: counts keyed by root name
// plus place path, proven from literals and
// counted operations in the helper body alone.
using HelperCountMap =
    std::map<std::vector<std::string>, size_t>;
void helperEraseCountsAtUnder(
    HelperCountMap& counts,
    const std::vector<std::string>& key);
HelperCountMap helperLocalCountsOf(
    const Expr* expr,
    const HelperCountMap& stateCounts,
    const std::function<ResolvedType(const Expr*)>&
        typeOf);
void helperApplyCountEffect(
    HelperCountMap& counts,
    const std::vector<std::string>& key,
    const std::string& effect);
void helperEraseSideEffects(
    const Expr* expr, HelperCountMap& counts,
    std::set<std::vector<std::string>>* mutated,
    const std::map<std::string,
                   std::set<std::string>>&
        sideClosureCaptures,
    const std::function<const FunctionSignature*(
        const Expr*)>& resolveCall,
    const std::function<std::optional<
        MethodSignature>(const Expr*)>&
        resolveMethod);
std::optional<long long> helperEvalLiteralInt(
    const Expr* expr,
    const std::map<std::string, long long>&
        literalBindings);
std::optional<bool> helperEvalLiteralCondition(
    const Expr* expr,
    const std::map<std::string, long long>&
        literalBindings);

} // namespace ownership_detail

} // namespace claw::frontend
