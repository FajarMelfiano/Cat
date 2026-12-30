#pragma once

// Helper-store proof walker (integrasi63 residual,
// split from ownership_borrow_helper_store_proof.cpp
// at 2,453 lines): the shared body walk behind the
// store and extraction proofs, as one walker object
// so the expression classifier and the block walk
// live in their own translation units
// (ownership_borrow_helper_store_expr.cpp and
// ownership_borrow_helper_store_block.cpp) instead
// of two mutually recursive lambdas in one file.
// The proof grammar itself is unchanged by the
// split; see ownership_borrow_helper_store_proof.cpp
// for what the proof admits.
#include "claw_ownership/ownership_borrow_internal.h"

#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

namespace claw::frontend {

namespace helper_store_detail {

struct ProofState {
    bool stored = false;
    // Local binding holding a bound-result /
    // extraction result not yet returned: dropping
    // it would drop the handed-back element, so
    // every return must carry it and it must not
    // fall out of its block.
    std::string boundResult;
    int boundDepth = 0;
    // Whether the pending bound result may hand the
    // incoming or the replaced old element back:
    // carried with the pending result until a return
    // (or an assign into a parameter place) decides
    // the caller classification.
    bool boundIncoming = false;
    bool boundOld = false;
    // The pending result is the old element of a
    // bound store of another element into a
    // parameter place: it may be the guarded
    // element already stored there, or the value
    // just stored and replaced back out
    // (integrasi62 audit).
    bool boundOtherOld = false;
    // Exact element counts of local places in this
    // body (root name plus field/index path), proven
    // from literals and counted stores/extractions
    // in the walk: a scan over a place whose count
    // is proven nonempty runs its body, exactly as
    // a scan over a nonempty literal does
    // (integrasi62 residual).
    std::map<std::vector<std::string>, size_t>
        localCounts;
    // Places a statement on this path may have
    // mutated since entry (integrasi63 residual):
    // a scan over a parameter place is conditional
    // on the caller's nonempty proof only while
    // no mutated place overlaps it -- an assign, a
    // counted store/extraction, or a side call
    // that may mutate it ends the entry value, so
    // `xs = vec[]` or `drain(ref mut xs)` before
    // the scan keeps the ordinary conflict, while
    // a disjoint field assign (`shelf.other = 1`
    // before scanning `shelf.xs`) stays exact.
    std::set<std::vector<std::string>> mutatedPlaces;
};

enum class ExprContext {
    Discard,
    Return,
    Bind,
    Assign,
    Tail,
};

struct ProofContext {
    FnDecl* fn = nullptr;
    std::string valueName;
    bool extractionMode = false;
    int depth = 0;
    std::set<std::pair<const FnDecl*, size_t>>*
        visitingStore = nullptr;
    std::set<const FnDecl*>* visitingExtraction =
        nullptr;
    std::optional<std::pair<size_t,
                            std::vector<std::string>>>
        target;
    std::string targetName;
    bool handBackIncoming = false;
    bool handBackOld = false;
    std::optional<size_t> paramPlaceParam;
    // Side expressions and assign targets, scanned
    // once the target is known: the target may be
    // mentioned only as a header read's receiver,
    // and never as an assign target.
    std::vector<const Expr*> sideExprs;
    std::vector<const Expr*> assignTargets;
    // Local closure bindings proven side beside the
    // store (integrasi61 residual): defined in this
    // body from a closure literal capturing only
    // body locals or parameter places, with a side
    // body. Scoped by
    // proveBlock save/restore, so a shadowing inner
    // definition never leaks out.
    std::set<std::string> sideClosures;
    // Captures of each registered side closure, so
    // calling one ends the local-count proof of
    // every place it may mutate.
    std::map<std::string, std::set<std::string>>
        sideClosureCaptures;
    // Exit-state collectors of enclosing exactly-once
    // loop/scan bodies: a `stop` appends its states
    // to the innermost collector, a `skip` (and a
    // falling-through body) appends to the innermost
    // continue collector and re-enters the body.
    std::vector<std::vector<ProofState>*> loopExits;
    std::vector<std::vector<ProofState>*>
        loopContinues;
    // Scan item/index values known exactly while
    // unrolling a literal/count-proven scan, so a
    // condition on the item (`if n == 1 { skip }`
    // over `vec[1, 2]`) decides per element. An
    // assign or shadowing binding of the name ends
    // the proof for the rest of the walk.
    std::map<std::string, long long> literalBindings;
    bool countUnproven = false;
    // Nonempty parameter places this proof is
    // conditional on (a scan over a `ref Vec`
    // parameter place holding the store,
    // integrasi63 residual): parameter index plus
    // place path inside it, deduplicated.
    std::vector<std::pair<size_t,
                          std::vector<std::string>>>
        nonemptyPreconditions;
    bool failed = false;
};

} // namespace helper_store_detail

struct OwnershipChecker::HelperStoreProofWalker {
    using ProofState = helper_store_detail::ProofState;
    using ProofContext = helper_store_detail::ProofContext;
    using ExprContext = helper_store_detail::ExprContext;

    const OwnershipChecker& checker;
    ProofContext ctx;
    const FunctionSignature* fnSig = nullptr;
    bool hasSelf = false;
    std::vector<ProofState> returns;

    std::optional<ResolvedType> paramType(size_t index) const;
    std::optional<size_t> paramIndexOf(
        const std::string& name) const;
    bool noteTarget(size_t targetIndex,
                    std::vector<std::string> path);
    void noteSideClosure(
        const std::string& name, const Expr* value,
        const std::vector<ProofState>& states);
    // Discharge (or propagate) a forwarded helper's
    // nonempty-scan preconditions at this call: a
    // parameter place propagates as this body's own
    // precondition, a place whose exact count the
    // walk proved discharges, anything else fails
    // the proof (integrasi63 residual).
    bool noteForwardedPreconditions(
        const HelperStoreProof& inner,
        const std::vector<const Expr*>& inputs,
        const ProofState& state);

    static void eraseCountsAtUnder(
        ProofState& state,
        const std::vector<std::string>& key);
    ownership_detail::HelperCountMap localCountsOf(
        const Expr* expr, const ProofState& state) const;
    void applyCountEffect(
        ProofState& state,
        const std::vector<std::string>& key,
        const std::string& effect);
    void eraseSideEffects(const Expr* expr,
                          ProofState& state) const;
    static void notePlaceMutated(
        ProofState& state,
        const std::vector<std::string>& key);
    std::optional<long long> evalLiteralInt(
        const Expr* expr) const;
    std::optional<bool> evalLiteralCondition(
        const Expr* expr) const;
    static std::vector<ProofState> dedupStates(
        std::vector<ProofState> states);

    std::optional<std::vector<ProofState>> classifyExpr(
        const Expr* expr, ProofState state,
        ExprContext context, const std::string& bindName,
        int blockDepth);
    std::optional<std::vector<ProofState>> proveBlockInner(
        const BlockStmt* block,
        std::vector<ProofState> states, int blockDepth,
        std::optional<ExprContext> tailContext,
        const std::string& tailBindName);
    std::optional<std::vector<ProofState>> proveBlock(
        const BlockStmt* block,
        std::vector<ProofState> states, int blockDepth,
        std::optional<ExprContext> tailContext,
        const std::string& tailBindName);
};

} // namespace claw::frontend
