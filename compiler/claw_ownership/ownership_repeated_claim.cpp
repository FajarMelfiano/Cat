#include "claw_ownership/ownership_claim_internal.h"

#include "claw_frontend/ast/ast.h"

#include <algorithm>
#include <functional>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace claw::frontend {

using namespace ownership_detail;

namespace {

template <typename Claim>
void addRepeatedClaim(std::vector<Claim>& claims,
                      const Claim& claim) {
    if (std::find(claims.begin(), claims.end(), claim) ==
        claims.end()) {
        claims.push_back(claim);
    }
}

} // namespace

void OwnershipChecker::recordRepeatedClaim(const Expr* expr) {
    if (!expr || repeatedClaimFrames.empty() ||
        deadBranchDepth > 0 || !pathReachable) {
        return;
    }
    ClaimEnv env;
    recordRepeatedClaimEvent(
        expr,
        resolveClaimDispatches(
            claimEventSummaryIn(expr, env, 0)));
}

void OwnershipChecker::recordRepeatedClaimEvent(
    const Expr* expr, const FnClaimSummary& event) {
    if (!expr || repeatedClaimFrames.empty() ||
        deadBranchDepth > 0 || !pathReachable) {
        return;
    }
    std::vector<RepeatedClaim> claims;
    for (const std::string& root :
         rootsAtClaimDepth(event, 1)) {
        claims.push_back(RepeatedClaim{expr, root});
    }
    // An unknown or symbolic event records only its
    // concrete roots here. In a definition check a
    // parameter closure's summary is unknown, and a
    // builtin call's event summary is unknown too, so
    // recording unknown itself would reject every
    // `println` and every harmless parameter closure
    // in a loop. The instantiation recheck composes
    // the symbolic dependency with the actual closure
    // and records the root there (the extractor
    // composition in the closure-call summary is what
    // names that root), so a claiming instantiation
    // is CAT0202 and a harmless one stays exact.
    if (claims.empty()) {
        return;
    }
    for (RepeatedClaimFrame& frame : repeatedClaimFrames) {
        if (!frame.mayRepeat ||
            frame.closureDepth != closureBodyDepth) {
            continue;
        }
        // A proven once-guard covers the frames it sits
        // inside: the guarded claim executes at most
        // once however often those bodies repeat. A
        // frame pushed inside the guard (a nested loop
        // in the guarded branch) can still repeat the
        // claim within the one guarded entry.
        bool guarded = false;
        for (const OnceGuardContext& guard :
             onceGuardStack) {
            if (guard.closureDepth == closureBodyDepth &&
                frame.id <= guard.frameWatermark) {
                guarded = true;
            }
        }
        if (guarded) {
            continue;
        }
        for (const RepeatedClaim& claim : claims) {
            addRepeatedClaim(frame.executed, claim);
        }
    }
}

void OwnershipChecker::recordRepeatedSkip() {
    if (deadBranchDepth > 0 || !pathReachable) {
        return;
    }
    for (RepeatedClaimFrame& frame : repeatedClaimFrames) {
        if (frame.loopDepth != loopDepth ||
            frame.closureDepth != closureBodyDepth) {
            continue;
        }
        for (const RepeatedClaim& claim : frame.executed) {
            addRepeatedClaim(frame.backEdge, claim);
        }
    }
}

OwnershipChecker::RepeatedExecutedSnapshot
OwnershipChecker::snapshotRepeatedExecuted() const {
    RepeatedExecutedSnapshot snapshot;
    for (const RepeatedClaimFrame& frame :
         repeatedClaimFrames) {
        snapshot[frame.id] = frame.executed;
    }
    return snapshot;
}

void OwnershipChecker::restoreRepeatedExecuted(
    const RepeatedExecutedSnapshot& snapshot) {
    for (RepeatedClaimFrame& frame : repeatedClaimFrames) {
        const auto found = snapshot.find(frame.id);
        if (found != snapshot.end()) {
            frame.executed = found->second;
        }
    }
}

void OwnershipChecker::mergeRepeatedExecuted(
    const std::vector<RepeatedExecutedSnapshot>& flowing) {
    for (RepeatedClaimFrame& frame : repeatedClaimFrames) {
        std::vector<RepeatedClaim> merged;
        for (const RepeatedExecutedSnapshot& snapshot :
             flowing) {
            const auto found = snapshot.find(frame.id);
            if (found == snapshot.end()) {
                continue;
            }
            for (const RepeatedClaim& claim :
                 found->second) {
                addRepeatedClaim(merged, claim);
            }
        }
        frame.executed = std::move(merged);
    }
}

namespace {

// One candidate once-guard: a branch (then or else)
// whose condition implies the flag still holds its
// declared value (`if not done`, `if done { } else`,
// `var go = true; if go`, `if not done and ready`,
// `if done or ready { } else`, `done != true`, ...)
// and that assigns the flipped value as a direct
// statement, with no `skip` that could reach a back
// edge before the assignment lands (integrasi53
// audit: the else, inverted, `and`/`or`, and `!=`
// neighbours of the integrasi52 forms were
// false-rejected CAT0202); or a counter guard whose
// comparison holds for at most one reachable counter
// value and whose step assignment is a direct
// statement of the guarded branch (integrasi53
// residual).
// A counter comparison `i == 0` / `i < 1` normalized
// to the counter on the left.
struct CounterCondition {
    std::string name;
    std::string op;
    long long bound = 0;
};

struct GuardCandidate {
    std::string name;
    const BlockStmt* thenBlock = nullptr;
    const Stmt* assign = nullptr;
    bool declValue = false;
    // Set for a counter guard / counter loop: the
    // comparison whose true set must meet the
    // counter's reachable values at most once.
    std::optional<CounterCondition> counter;
};

struct GuardNameFacts {
    int bindings = 0;
    bool declIsVarFalse = false;
    bool declIsVarTrue = false;
    bool declInRepeatedOrClosure = false;
    int assigns = 0;
    bool tainted = false;
    // Counter facts: a `var i = <int literal>`
    // declaration and the body's one assignment when
    // it is a fixed nonzero step (`i = i + 1`,
    // `i += 1`, `i = i - 1`, `i -= 1`).
    std::optional<long long> declInit;
    const Stmt* stepAssign = nullptr;
    long long step = 0;
};

std::optional<long long> intLiteralValue(
    const Expr* expr) {
    bool negative = false;
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr);
        unary && unary->op == "-") {
        negative = true;
        expr = unary->operand.get();
    }
    const auto* literal =
        dynamic_cast<const IntExpr*>(expr);
    if (!literal || literal->value.empty() ||
        literal->value.size() > 18) {
        return std::nullopt;
    }
    long long value = 0;
    for (const char digit : literal->value) {
        if (digit < '0' || digit > '9') {
            return std::nullopt;
        }
        value = value * 10 + (digit - '0');
    }
    return negative ? -value : value;
}

// The fixed step one assignment applies to `name`,
// or nothing when it is not a plain step form.
std::optional<long long> stepAssignValue(
    const Stmt* stmt, const std::string& name) {
    const auto* assign =
        dynamic_cast<const AssignStmt*>(stmt);
    if (!assign) {
        return std::nullopt;
    }
    const auto* target =
        dynamic_cast<const IdentExpr*>(
            assign->target.get());
    if (!target || target->name != name) {
        return std::nullopt;
    }
    if (assign->op == "+=" || assign->op == "-=") {
        const auto amount =
            intLiteralValue(assign->value.get());
        if (!amount.has_value() || *amount <= 0) {
            return std::nullopt;
        }
        return assign->op == "+=" ? *amount : -*amount;
    }
    if (assign->op != "=") {
        return std::nullopt;
    }
    const auto* binary =
        dynamic_cast<const BinaryExpr*>(
            assign->value.get());
    if (!binary ||
        (binary->op != "+" && binary->op != "-")) {
        return std::nullopt;
    }
    const Expr* sides[2] = {binary->left.get(),
                            binary->right.get()};
    for (int i = 0; i < 2; ++i) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(sides[i]);
        if (!ident || ident->name != name) {
            continue;
        }
        const auto amount =
            intLiteralValue(sides[1 - i]);
        if (!amount.has_value() || *amount == 0) {
            return std::nullopt;
        }
        if (binary->op == "+") {
            return *amount;
        }
        // `i - 1` steps down; `1 - i` is not a step.
        if (i != 0 || *amount < 0) {
            return std::nullopt;
        }
        return -*amount;
    }
    return std::nullopt;
}

std::optional<CounterCondition> pureCounterCondition(
    const Expr* condition) {
    const auto* binary =
        dynamic_cast<const BinaryExpr*>(condition);
    if (!binary) {
        return std::nullopt;
    }
    static const std::map<std::string, std::string>
        flipped{{"==", "=="}, {"!=", "!="},
                {"<", ">"},   {"<=", ">="},
                {">", "<"},   {">=", "<="}};
    const auto op = flipped.find(binary->op);
    if (op == flipped.end()) {
        return std::nullopt;
    }
    const Expr* sides[2] = {binary->left.get(),
                            binary->right.get()};
    for (int i = 0; i < 2; ++i) {
        const auto* ident =
            dynamic_cast<const IdentExpr*>(sides[i]);
        const auto bound =
            intLiteralValue(sides[1 - i]);
        if (ident && bound.has_value()) {
            return CounterCondition{
                ident->name,
                i == 0 ? binary->op : op->second,
                *bound};
        }
    }
    return std::nullopt;
}

// `i == 0 and ready`: the guarded body runs only
// where the counter comparison holds, so one counter
// conjunct decides the once proof. An `or` proves
// nothing for a guard and stays conservative; the
// guard-stop form extracts its counter disjunct
// separately, because there the claim runs where
// the whole exit condition is false.
std::optional<CounterCondition> counterCondition(
    const Expr* condition) {
    const auto* binary =
        dynamic_cast<const BinaryExpr*>(condition);
    if (binary && binary->op == "and") {
        if (auto left =
                counterCondition(binary->left.get())) {
            return left;
        }
        return counterCondition(binary->right.get());
    }
    return pureCounterCondition(condition);
}

std::optional<CounterCondition>
counterStopCondition(const Expr* condition) {
    const auto* binary =
        dynamic_cast<const BinaryExpr*>(condition);
    if (binary && binary->op == "or") {
        if (auto left = counterStopCondition(
                binary->left.get())) {
            return left;
        }
        return counterStopCondition(
            binary->right.get());
    }
    return pureCounterCondition(condition);
}

// Whether the comparison holds for at most one value
// the counter can reach (`init + k * step`, k >= 0).
// The step assignment itself may overflow-panic, but
// a panic ends the program, so no later guard
// evaluation can claim again either way.
bool counterTrueAtMostOnce(long long init,
                           long long step,
                           const std::string& op,
                           long long bound) {
    const __int128 diff =
        static_cast<__int128>(bound) - init;
    const __int128 stride = step > 0 ? step : -step;
    if (op == "==") {
        // Reachable values are distinct, so an
        // equality holds for at most one of them.
        return true;
    }
    if (op == "!=") {
        return false;
    }
    if (step > 0) {
        if (op == "<") {
            return diff <= step;
        }
        if (op == "<=") {
            return diff < step;
        }
        return false;
    }
    if (op == ">") {
        return -diff <= stride;
    }
    if (op == ">=") {
        return -diff < stride;
    }
    return false;
}

std::string negatedCounterOp(const std::string& op) {
    if (op == "==") return "!=";
    if (op == "!=") return "==";
    if (op == "<") return ">=";
    if (op == "<=") return ">";
    if (op == ">") return "<=";
    return "<";
}

bool isBoolLiteral(const Expr* expr, bool value) {
    const auto* literal =
        dynamic_cast<const BoolExpr*>(expr);
    return literal && literal->value == value;
}

// Flag values a condition implies on one branch:
// `taken` is the then-branch (condition true), the
// else-branch is condition false. A conjunction
// implies each conjunct on the taken branch, a
// disjunction implies each disjunct on the untaken
// branch, and neither implies anything on the other
// branch, so `if not done or ready { claim }` and
// `if done and ready { } else { claim }` stay
// unproven. A name implied both ways is dropped.
void collectImpliedFlags(
    const Expr* condition, bool taken,
    std::map<std::string, bool>& implied,
    std::set<std::string>& conflicted) {
    if (!condition) {
        return;
    }
    const auto note = [&](const std::string& name,
                          bool value) {
        const auto found = implied.find(name);
        if (found != implied.end() &&
            found->second != value) {
            conflicted.insert(name);
            implied.erase(found);
        } else if (!conflicted.count(name)) {
            implied[name] = value;
        }
    };
    if (const auto* ident =
            dynamic_cast<const IdentExpr*>(condition)) {
        note(ident->name, taken);
        return;
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(condition);
        unary && unary->op == "not") {
        collectImpliedFlags(unary->operand.get(), !taken,
                            implied, conflicted);
        return;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(condition)) {
        if (binary->op == "and" && taken) {
            collectImpliedFlags(binary->left.get(), true,
                                implied, conflicted);
            collectImpliedFlags(binary->right.get(), true,
                                implied, conflicted);
            return;
        }
        if (binary->op == "or" && !taken) {
            collectImpliedFlags(binary->left.get(), false,
                                implied, conflicted);
            collectImpliedFlags(binary->right.get(), false,
                                implied, conflicted);
            return;
        }
        if (binary->op == "==" || binary->op == "!=") {
            const Expr* sides[2] = {binary->left.get(),
                                    binary->right.get()};
            for (int i = 0; i < 2; ++i) {
                const auto* literal =
                    dynamic_cast<const BoolExpr*>(
                        sides[i]);
                const auto* ident =
                    dynamic_cast<const IdentExpr*>(
                        sides[1 - i]);
                if (literal && ident) {
                    note(ident->name,
                         taken != (binary->op == "!=") !=
                             !literal->value);
                }
            }
        }
    }
}

std::map<std::string, bool> impliedFlags(
    const Expr* condition, bool taken) {
    std::map<std::string, bool> implied;
    std::set<std::string> conflicted;
    collectImpliedFlags(condition, taken, implied,
                        conflicted);
    return implied;
}

bool blockContainsSkip(const BlockStmt* block);
bool stmtContainsSkip(const Stmt* stmt);

bool exprContainsSkip(const Expr* expr) {
    if (!expr) {
        return false;
    }
    if (const auto* ifExpr =
            dynamic_cast<const IfExpr*>(expr)) {
        return exprContainsSkip(ifExpr->condition.get()) ||
            blockContainsSkip(ifExpr->thenBlock.get()) ||
            blockContainsSkip(ifExpr->elseBlock.get());
    }
    if (const auto* pick =
            dynamic_cast<const PickExpr*>(expr)) {
        if (exprContainsSkip(pick->value.get())) {
            return true;
        }
        for (const PickBranch& branch : pick->branches) {
            if (blockContainsSkip(branch.body.get())) {
                return true;
            }
        }
        return false;
    }
    // A skip inside a nested loop/scan targets that
    // body, and a skip inside a closure is not this
    // body's skip at all; both still disqualify the
    // guard conservatively when they sit between the
    // claim and the assignment in program order, which
    // this whole-block test cannot order. The nested
    // loop case is already decided by the frame
    // watermark (its frame records the claim), so only
    // a skip that can target an enclosing body matters
    // here and the walk below treats nested bodies as
    // opaque.
    if (dynamic_cast<const ClosureExpr*>(expr)) {
        return false;
    }
    if (const auto* call =
            dynamic_cast<const CallExpr*>(expr)) {
        if (exprContainsSkip(call->callee.get())) {
            return true;
        }
        for (const auto& arg : call->args) {
            if (exprContainsSkip(arg.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* binary =
            dynamic_cast<const BinaryExpr*>(expr)) {
        return exprContainsSkip(binary->left.get()) ||
            exprContainsSkip(binary->right.get());
    }
    if (const auto* unary =
            dynamic_cast<const UnaryExpr*>(expr)) {
        return exprContainsSkip(unary->operand.get());
    }
    if (const auto* member =
            dynamic_cast<const MemberExpr*>(expr)) {
        return exprContainsSkip(member->object.get());
    }
    if (const auto* index =
            dynamic_cast<const IndexExpr*>(expr)) {
        return exprContainsSkip(index->object.get()) ||
            exprContainsSkip(index->index.get());
    }
    if (const auto* borrow =
            dynamic_cast<const BorrowExpr*>(expr)) {
        return exprContainsSkip(borrow->target.get());
    }
    if (const auto* tuple =
            dynamic_cast<const TupleExpr*>(expr)) {
        for (const auto& element : tuple->elements) {
            if (exprContainsSkip(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* array =
            dynamic_cast<const ArrayExpr*>(expr)) {
        for (const auto& element : array->elements) {
            if (exprContainsSkip(element.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* fstring =
            dynamic_cast<const FStringExpr*>(expr)) {
        for (const FStringPart& part : fstring->parts) {
            if (exprContainsSkip(part.expr.get())) {
                return true;
            }
        }
        return false;
    }
    if (const auto* shape =
            dynamic_cast<const ShapeInitExpr*>(expr)) {
        for (const ShapeInitField& field : shape->fields) {
            if (exprContainsSkip(field.value.get())) {
                return true;
            }
        }
        return false;
    }
    return false;
}

bool stmtContainsSkip(const Stmt* stmt) {
    if (!stmt) {
        return false;
    }
    if (dynamic_cast<const SkipStmt*>(stmt)) {
        return true;
    }
    if (const auto* nested =
            dynamic_cast<const BlockStmt*>(stmt)) {
        if (blockContainsSkip(nested)) {
            return true;
        }
    } else if (const auto* ifStmt =
                   dynamic_cast<const IfStmt*>(
                       stmt)) {
        if (exprContainsSkip(ifStmt->condition.get()) ||
            blockContainsSkip(ifStmt->thenBlock.get()) ||
            blockContainsSkip(ifStmt->elseBlock.get())) {
            return true;
        }
    } else if (const auto* pick =
                   dynamic_cast<const PickStmt*>(
                       stmt)) {
        if (exprContainsSkip(pick->value.get())) {
            return true;
        }
        for (const PickBranch& branch :
             pick->branches) {
            if (blockContainsSkip(branch.body.get())) {
                return true;
            }
        }
    } else if (const auto* scope =
                   dynamic_cast<const ScopeStmt*>(
                       stmt)) {
        if (blockContainsSkip(scope->body.get())) {
            return true;
        }
    } else if (const auto* raw =
                   dynamic_cast<const RawStmt*>(
                       stmt)) {
        if (blockContainsSkip(raw->body.get())) {
            return true;
        }
    } else if (const auto* exprStmt =
                   dynamic_cast<const ExprStmt*>(
                       stmt)) {
        if (exprContainsSkip(exprStmt->expr.get())) {
            return true;
        }
    } else if (const auto* bind =
                   dynamic_cast<const BindingStmt*>(
                       stmt)) {
        if (exprContainsSkip(bind->value.get())) {
            return true;
        }
    } else if (const auto* assign =
                   dynamic_cast<const AssignStmt*>(
                       stmt)) {
        if (exprContainsSkip(assign->value.get())) {
            return true;
        }
    } else if (const auto* ret =
                   dynamic_cast<const ReturnStmt*>(
                       stmt)) {
        if (exprContainsSkip(ret->value.get())) {
            return true;
        }
    }
    if (const auto* tryStmt =
            dynamic_cast<const TryStmt*>(stmt)) {
        // A skip in the fail block reaches the
        // enclosing back edge without landing the
        // guard assignment after the try.
        if (exprContainsSkip(tryStmt->expr.get()) ||
            blockContainsSkip(
                tryStmt->failBlock.get())) {
            return true;
        }
    }
    // Loop/scan bodies are opaque: a skip there
    // targets the nested body, whose frame records
    // the claim through the guard watermark.
    return false;
}

bool blockContainsSkip(const BlockStmt* block) {
    if (!block) {
        return false;
    }
    for (const auto& stmt : block->statements) {
        if (stmtContainsSkip(stmt.get())) {
            return true;
        }
    }
    return false;
}

} // namespace

// Prove the once-guards of one function body. A Bool
// guard name qualifies only when the whole body proves
// the flag flips from its declared value at most once
// per call: one `var done = false` (or `var go = true`)
// declaration outside every loop/scan/closure,
// exactly one assignment in the body (the candidate
// branch's direct flipped assignment),
// no other binding of the name (parameter, scan item,
// pick/try/closure binding, shadowing local), no
// mutable borrow of it, no assignment through a place
// rooted at it, and no mention inside a closure. Any
// other shape stays the conservative CAT0202.
void OwnershipChecker::computeOnceGuardBlocks(FnDecl* fn) {
    onceGuardBlocks.clear();
    onceGuardStopSpans.clear();
    onceGuardLoopBodies.clear();
    if (!fn || !fn->body) {
        return;
    }
    std::map<std::string, GuardNameFacts> facts;
    std::vector<GuardCandidate> candidates;
    struct GuardStopCandidate {
        std::string name;
        const Stmt* start = nullptr;
        const Stmt* end = nullptr;
        bool declValue = false;
        const Stmt* assign = nullptr;
        std::optional<CounterCondition> counter;
    };
    std::vector<GuardStopCandidate> stopCandidates;
    std::vector<GuardCandidate> loopCandidates;
    for (const FnParam& param : fn->params) {
        if (!param.name.empty()) {
            facts[param.name].bindings += 1;
            facts[param.name].tainted = true;
        }
    }

    std::function<void(const Expr*, bool, bool)> walkExpr;
    std::function<void(const BlockStmt*, bool, bool)>
        walkBlock;
    std::function<void(const Stmt*, bool, bool)> walkStmt;

    const auto noteCandidate =
        [&](const Expr* condition,
            const BlockStmt* thenBlock,
            const BlockStmt* elseBlock, bool inClosure) {
            if (inClosure) {
                return;
            }
            const BlockStmt* blocks[2] = {thenBlock,
                                          elseBlock};
            for (int branch = 0; branch < 2; ++branch) {
                const BlockStmt* block = blocks[branch];
                if (!block || blockContainsSkip(block)) {
                    continue;
                }
                for (const auto& [name, declValue] :
                     impliedFlags(condition,
                                  branch == 0)) {
                    for (const auto& stmt :
                         block->statements) {
                        const auto* candidate =
                            dynamic_cast<
                                const AssignStmt*>(
                                stmt.get());
                        if (!candidate ||
                            candidate->op != "=" ||
                            !isBoolLiteral(
                                candidate->value.get(),
                                !declValue)) {
                            continue;
                        }
                        const auto* target =
                            dynamic_cast<
                                const IdentExpr*>(
                                candidate->target.get());
                        if (target &&
                            target->name == name) {
                            candidates.push_back(
                                GuardCandidate{
                                    name, block,
                                    candidate,
                                    declValue});
                        }
                    }
                }
            }
            // Counter guard with the step inside the
            // guarded branch (`if i == 0 { claim;
            // i = i + 1 }`): entering the branch
            // advances the counter past every value
            // the comparison can still hold for, and
            // no skip can reach a back edge before
            // the step lands.
            if (thenBlock &&
                !blockContainsSkip(thenBlock)) {
                if (const auto counter =
                        counterCondition(condition)) {
                    for (const auto& stmt :
                         thenBlock->statements) {
                        if (stepAssignValue(
                                stmt.get(),
                                counter->name)
                                .has_value()) {
                            candidates.push_back(
                                GuardCandidate{
                                    counter->name,
                                    thenBlock,
                                    stmt.get(), false,
                                    counter});
                            return;
                        }
                    }
                }
            }
        };

    walkExpr = [&](const Expr* expr, bool inRepeated,
                   bool inClosure) {
        if (!expr) {
            return;
        }
        if (const auto* ident =
                dynamic_cast<const IdentExpr*>(expr)) {
            if (inClosure) {
                facts[ident->name].tainted = true;
            }
            return;
        }
        if (const auto* borrow =
                dynamic_cast<const BorrowExpr*>(expr)) {
            if (borrow->isMutable) {
                const Expr* root = borrow->target.get();
                while (root) {
                    if (const auto* member =
                            dynamic_cast<
                                const MemberExpr*>(root)) {
                        root = member->object.get();
                    } else if (const auto* index =
                                   dynamic_cast<
                                       const IndexExpr*>(
                                       root)) {
                        root = index->object.get();
                    } else {
                        break;
                    }
                }
                if (const auto* ident =
                        dynamic_cast<const IdentExpr*>(
                            root)) {
                    facts[ident->name].tainted = true;
                }
            }
            walkExpr(borrow->target.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* closure =
                dynamic_cast<const ClosureExpr*>(expr)) {
            for (const ClosureParam& param :
                 closure->params) {
                if (!param.name.empty()) {
                    facts[param.name].bindings += 1;
                    facts[param.name].tainted = true;
                }
            }
            walkExpr(closure->bodyExpr.get(), inRepeated,
                     true);
            walkBlock(closure->bodyBlock.get(),
                      inRepeated, true);
            return;
        }
        if (const auto* ifExpr =
                dynamic_cast<const IfExpr*>(expr)) {
            noteCandidate(ifExpr->condition.get(),
                          ifExpr->thenBlock.get(),
                          ifExpr->elseBlock.get(),
                          inClosure);
            walkExpr(ifExpr->condition.get(), inRepeated,
                     inClosure);
            walkBlock(ifExpr->thenBlock.get(), inRepeated,
                      inClosure);
            walkBlock(ifExpr->elseBlock.get(), inRepeated,
                      inClosure);
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickExpr*>(expr)) {
            walkExpr(pick->value.get(), inRepeated,
                     inClosure);
            for (const PickBranch& branch :
                 pick->branches) {
                for (const std::string& name :
                     branch.bindings) {
                    facts[name].bindings += 1;
                    facts[name].tainted = true;
                }
                walkBlock(branch.body.get(), inRepeated,
                          inClosure);
            }
            return;
        }
        if (const auto* call =
                dynamic_cast<const CallExpr*>(expr)) {
            walkExpr(call->callee.get(), inRepeated,
                     inClosure);
            for (const auto& arg : call->args) {
                walkExpr(arg.get(), inRepeated, inClosure);
            }
            return;
        }
        if (const auto* binary =
                dynamic_cast<const BinaryExpr*>(expr)) {
            walkExpr(binary->left.get(), inRepeated,
                     inClosure);
            walkExpr(binary->right.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* unary =
                dynamic_cast<const UnaryExpr*>(expr)) {
            walkExpr(unary->operand.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* member =
                dynamic_cast<const MemberExpr*>(expr)) {
            walkExpr(member->object.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* index =
                dynamic_cast<const IndexExpr*>(expr)) {
            walkExpr(index->object.get(), inRepeated,
                     inClosure);
            walkExpr(index->index.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* tuple =
                dynamic_cast<const TupleExpr*>(expr)) {
            for (const auto& element : tuple->elements) {
                walkExpr(element.get(), inRepeated,
                         inClosure);
            }
            return;
        }
        if (const auto* array =
                dynamic_cast<const ArrayExpr*>(expr)) {
            for (const auto& element : array->elements) {
                walkExpr(element.get(), inRepeated,
                         inClosure);
            }
            return;
        }
        if (const auto* fstring =
                dynamic_cast<const FStringExpr*>(expr)) {
            for (const FStringPart& part : fstring->parts) {
                walkExpr(part.expr.get(), inRepeated,
                         inClosure);
            }
            return;
        }
        if (const auto* shape =
                dynamic_cast<const ShapeInitExpr*>(expr)) {
            for (const ShapeInitField& field :
                 shape->fields) {
                walkExpr(field.value.get(), inRepeated,
                         inClosure);
            }
            return;
        }
    };

    walkStmt = [&](const Stmt* stmt, bool inRepeated,
                   bool inClosure) {
        if (!stmt) {
            return;
        }
        if (const auto* block =
                dynamic_cast<const BlockStmt*>(stmt)) {
            walkBlock(block, inRepeated, inClosure);
            return;
        }
        if (const auto* bind =
                dynamic_cast<const BindingStmt*>(stmt)) {
            if (!bind->name.empty()) {
                GuardNameFacts& fact = facts[bind->name];
                fact.bindings += 1;
                if (bind->isMutable &&
                    isBoolLiteral(bind->value.get(),
                                  false) &&
                    !bind->tuplePattern) {
                    fact.declIsVarFalse = true;
                }
                if (bind->isMutable &&
                    isBoolLiteral(bind->value.get(),
                                  true) &&
                    !bind->tuplePattern) {
                    fact.declIsVarTrue = true;
                }
                if (bind->isMutable &&
                    !bind->tuplePattern) {
                    fact.declInit = intLiteralValue(
                        bind->value.get());
                }
                if (inRepeated || inClosure) {
                    fact.declInRepeatedOrClosure = true;
                }
            }
            if (bind->tuplePattern) {
                std::function<void(const PickPattern*)>
                    walkPattern =
                        [&](const PickPattern* pattern) {
                            if (!pattern) {
                                return;
                            }
                            if (pattern->kind ==
                                    PickPatternKind::
                                        Binding &&
                                !pattern->name.empty()) {
                                facts[pattern->name]
                                    .bindings += 1;
                                facts[pattern->name]
                                    .tainted = true;
                            }
                            for (const auto& element :
                                 pattern->elements) {
                                walkPattern(
                                    element.get());
                            }
                        };
                walkPattern(bind->tuplePattern.get());
            }
            walkExpr(bind->value.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* assign =
                dynamic_cast<const AssignStmt*>(stmt)) {
            const Expr* root = assign->target.get();
            bool plainIdent = false;
            while (root) {
                if (const auto* member =
                        dynamic_cast<const MemberExpr*>(
                            root)) {
                    root = member->object.get();
                } else if (const auto* index =
                               dynamic_cast<
                                   const IndexExpr*>(
                                   root)) {
                    root = index->object.get();
                } else if (const auto* borrow =
                               dynamic_cast<
                                   const BorrowExpr*>(
                                   root)) {
                    root = borrow->target.get();
                } else {
                    break;
                }
            }
            if (const auto* ident =
                    dynamic_cast<const IdentExpr*>(root)) {
                plainIdent =
                    assign->target.get() == ident;
                GuardNameFacts& fact = facts[ident->name];
                fact.assigns += 1;
                if (plainIdent && !inClosure) {
                    if (const auto step =
                            stepAssignValue(
                                stmt, ident->name)) {
                        fact.stepAssign = stmt;
                        fact.step = *step;
                    }
                }
                if (!plainIdent || inClosure) {
                    fact.tainted = true;
                }
            }
            walkExpr(assign->target.get(), inRepeated,
                     inClosure);
            walkExpr(assign->value.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* ifStmt =
                dynamic_cast<const IfStmt*>(stmt)) {
            noteCandidate(ifStmt->condition.get(),
                          ifStmt->thenBlock.get(),
                          ifStmt->elseBlock.get(),
                          inClosure);
            walkExpr(ifStmt->condition.get(), inRepeated,
                     inClosure);
            walkBlock(ifStmt->thenBlock.get(), inRepeated,
                      inClosure);
            walkBlock(ifStmt->elseBlock.get(), inRepeated,
                      inClosure);
            return;
        }
        if (const auto* loop =
                dynamic_cast<const LoopStmt*>(stmt)) {
            if (!inClosure && loop->condition &&
                loop->body) {
                // `loop go { claim; go = false }` and
                // its neighbours `loop not done`,
                // `loop done == false`, and a
                // conjunction carrying the flag: the
                // direct flipped assignment falsifies
                // the condition, so the body runs at
                // most once.
                for (const auto& [name, declValue] :
                     impliedFlags(loop->condition.get(),
                                  true)) {
                    bool skipBefore = false;
                    for (const auto& bodyStmt :
                         loop->body->statements) {
                        const Stmt* inner =
                            bodyStmt.get();
                        if (const auto* assign =
                                dynamic_cast<
                                    const AssignStmt*>(
                                    inner);
                            assign &&
                            assign->op == "=" &&
                            isBoolLiteral(
                                assign->value.get(),
                                !declValue)) {
                            const auto* target =
                                dynamic_cast<
                                    const IdentExpr*>(
                                    assign->target
                                        .get());
                            if (target &&
                                target->name == name) {
                                if (!skipBefore) {
                                    loopCandidates
                                        .push_back(
                                            GuardCandidate{
                                                name,
                                                loop->body
                                                    .get(),
                                                assign,
                                                declValue});
                                }
                                break;
                            }
                        }
                        if (stmtContainsSkip(inner)) {
                            skipBefore = true;
                        }
                    }
                }
                // Counter loop (`var i = 0; loop
                // i < 1 { claim; i = i + 1 }`): the
                // condition holds for at most one
                // reachable counter value and the
                // step lands before any skip can
                // reach the back edge, so the body
                // runs at most once.
                if (const auto counter =
                        counterCondition(
                            loop->condition.get())) {
                    bool skipBefore = false;
                    for (const auto& bodyStmt :
                         loop->body->statements) {
                        const Stmt* inner =
                            bodyStmt.get();
                        if (stepAssignValue(
                                inner, counter->name)
                                .has_value()) {
                            if (!skipBefore) {
                                loopCandidates.push_back(
                                    GuardCandidate{
                                        counter->name,
                                        loop->body.get(),
                                        inner, false,
                                        counter});
                            }
                            break;
                        }
                        if (stmtContainsSkip(inner)) {
                            skipBefore = true;
                        }
                    }
                }
            }
            walkExpr(loop->condition.get(), true,
                     inClosure);
            walkBlock(loop->body.get(), true, inClosure);
            return;
        }
        if (const auto* scan =
                dynamic_cast<const ScanStmt*>(stmt)) {
            for (const std::string& name :
                 {scan->itemName, scan->indexName}) {
                if (!name.empty()) {
                    facts[name].bindings += 1;
                    facts[name].tainted = true;
                }
            }
            walkExpr(scan->iterable.get(), inRepeated,
                     inClosure);
            walkBlock(scan->body.get(), true, inClosure);
            return;
        }
        if (const auto* pick =
                dynamic_cast<const PickStmt*>(stmt)) {
            walkExpr(pick->value.get(), inRepeated,
                     inClosure);
            for (const PickBranch& branch :
                 pick->branches) {
                for (const std::string& name :
                     branch.bindings) {
                    facts[name].bindings += 1;
                    facts[name].tainted = true;
                }
                walkBlock(branch.body.get(), inRepeated,
                          inClosure);
            }
            return;
        }
        if (const auto* tryStmt =
                dynamic_cast<const TryStmt*>(stmt)) {
            for (const std::string& name :
                 {tryStmt->name, tryStmt->failName}) {
                if (!name.empty()) {
                    facts[name].bindings += 1;
                    facts[name].tainted = true;
                }
            }
            walkExpr(tryStmt->expr.get(), inRepeated,
                     inClosure);
            walkBlock(tryStmt->failBlock.get(),
                      inRepeated, inClosure);
            return;
        }
        if (const auto* scope =
                dynamic_cast<const ScopeStmt*>(stmt)) {
            walkBlock(scope->body.get(), inRepeated,
                      inClosure);
            return;
        }
        if (const auto* raw =
                dynamic_cast<const RawStmt*>(stmt)) {
            walkBlock(raw->body.get(), inRepeated,
                      inClosure);
            return;
        }
        if (const auto* exprStmt =
                dynamic_cast<const ExprStmt*>(stmt)) {
            walkExpr(exprStmt->expr.get(), inRepeated,
                     inClosure);
            return;
        }
        if (const auto* ret =
                dynamic_cast<const ReturnStmt*>(stmt)) {
            walkExpr(ret->value.get(), inRepeated,
                     inClosure);
            return;
        }
    };

    walkBlock = [&](const BlockStmt* block,
                    bool inRepeated, bool inClosure) {
        if (!block) {
            return;
        }
        if (!inClosure) {
            // Guard-stop span: `if done { stop }` (or
            // return) followed in the same block by a
            // direct `done = true`, with no skip that
            // could reach a back edge before the
            // assignment lands. Everything after the
            // guard in the block then runs only on the
            // first entry. The counter forms sit in
            // the same scan: a counter guard whose
            // step is a direct statement after the
            // guard in the same block (`loop i < 3 {
            // if i == 0 { claim } i = i + 1 }` -- the
            // step runs on every entry that evaluated
            // the guard, so successive evaluations
            // see distinct counter values), and a
            // counter guard-stop (`if i != 0 { stop }
            // claim; i = i + 1`).
            for (size_t i = 0;
                 i < block->statements.size(); ++i) {
                const Stmt* stmtI =
                    block->statements[i].get();
                const Expr* condition = nullptr;
                const BlockStmt* thenBlock = nullptr;
                const BlockStmt* elseBlock = nullptr;
                const auto noteIf =
                    [&](const IfExpr* ifExpr) {
                        if (!ifExpr) {
                            return;
                        }
                        condition =
                            ifExpr->condition.get();
                        thenBlock =
                            ifExpr->thenBlock.get();
                        elseBlock =
                            ifExpr->elseBlock.get();
                    };
                if (const auto* ifStmt =
                        dynamic_cast<const IfStmt*>(
                            stmtI)) {
                    condition = ifStmt->condition.get();
                    thenBlock = ifStmt->thenBlock.get();
                    elseBlock = ifStmt->elseBlock.get();
                } else if (const auto* exprStmt =
                               dynamic_cast<
                                   const ExprStmt*>(stmtI)) {
                    noteIf(dynamic_cast<const IfExpr*>(
                        exprStmt->expr.get()));
                } else if (const auto* bind =
                               dynamic_cast<
                                   const BindingStmt*>(
                                   stmtI)) {
                    noteIf(dynamic_cast<const IfExpr*>(
                        bind->value.get()));
                } else if (const auto* assignStmt =
                               dynamic_cast<
                                   const AssignStmt*>(
                                   stmtI)) {
                    noteIf(dynamic_cast<const IfExpr*>(
                        assignStmt->value.get()));
                }
                if (!condition || !thenBlock) {
                    continue;
                }
                // First direct statement after the
                // guard matching `matches`, with no
                // skip that could reach a back edge
                // before it lands.
                const auto findAfter =
                    [&](const auto& matches)
                    -> const Stmt* {
                    bool skipBetween = false;
                    for (size_t j = i + 1;
                         j < block->statements.size();
                         ++j) {
                        const Stmt* stmt =
                            block->statements[j].get();
                        if (matches(stmt)) {
                            return skipBetween
                                ? nullptr
                                : stmt;
                        }
                        if (stmtContainsSkip(stmt)) {
                            skipBetween = true;
                        }
                    }
                    return nullptr;
                };
                if (const auto counter =
                        counterCondition(condition);
                    counter &&
                    !blockContainsSkip(thenBlock)) {
                    if (const Stmt* step = findAfter(
                            [&](const Stmt* stmt) {
                                return stepAssignValue(
                                           stmt,
                                           counter->name)
                                    .has_value();
                            })) {
                        candidates.push_back(
                            GuardCandidate{
                                counter->name,
                                thenBlock, step, false,
                                counter});
                    }
                }
                if (elseBlock ||
                    thenBlock->statements.size() != 1) {
                    continue;
                }
                const Stmt* exitStmt =
                    thenBlock->statements.front().get();
                if (!dynamic_cast<const StopStmt*>(
                        exitStmt) &&
                    !dynamic_cast<const ReturnStmt*>(
                        exitStmt)) {
                    continue;
                }
                if (const auto counter =
                        counterStopCondition(condition)) {
                    if (const Stmt* step = findAfter(
                            [&](const Stmt* stmt) {
                                return stepAssignValue(
                                           stmt,
                                           counter->name)
                                    .has_value();
                            })) {
                        stopCandidates.push_back(
                            GuardStopCandidate{
                                counter->name,
                                block->statements[i]
                                    .get(),
                                block->statements
                                    .back()
                                    .get(),
                                false, step, counter});
                    }
                }
                // The span runs on the untaken branch,
                // so the flag value that branch implies
                // is the declared value and the direct
                // flipped assignment later in the block
                // makes every later entry take the exit
                // (`if done { stop }`, `if not go
                // { stop }` with `go = false`, `if done
                // or ready { stop }`). A conjunction
                // implies nothing untaken and stays
                // unproven.
                for (const auto& [name, declValue] :
                     impliedFlags(condition, false)) {
                    bool skipBetween = false;
                    for (size_t j = i + 1;
                         j < block->statements.size();
                         ++j) {
                        const Stmt* stmt =
                            block->statements[j].get();
                        if (const auto* assign =
                                dynamic_cast<
                                    const AssignStmt*>(
                                    stmt);
                            assign &&
                            assign->op == "=" &&
                            isBoolLiteral(
                                assign->value.get(),
                                !declValue)) {
                            const auto* target =
                                dynamic_cast<
                                    const IdentExpr*>(
                                    assign->target
                                        .get());
                            if (target &&
                                target->name == name) {
                                if (!skipBetween) {
                                    stopCandidates
                                        .push_back(
                                            GuardStopCandidate{
                                                name,
                                                block
                                                    ->statements
                                                        [i]
                                                    .get(),
                                                block
                                                    ->statements
                                                    .back()
                                                    .get(),
                                                declValue});
                                }
                                break;
                            }
                        }
                        if (stmtContainsSkip(stmt)) {
                            skipBetween = true;
                        }
                    }
                }
            }
        }
        for (const auto& stmt : block->statements) {
            walkStmt(stmt.get(), inRepeated, inClosure);
        }
    };

    walkBlock(fn->body.get(), false, false);

    // A counter candidate proves the claim runs at
    // most once per call when the whole body proves
    // the counter starts at a literal outside every
    // loop/scan/closure, moves by exactly one fixed
    // nonzero step assignment (the candidate's own),
    // has no other binding, mutable borrow, or
    // closure mention, and the comparison holds for
    // at most one reachable value. The guard-stop
    // form negates the comparison: the claim runs
    // only where the exit condition is false.
    const auto counterProven =
        [&](const std::string& name,
            const Stmt* assign,
            const CounterCondition& counter,
            bool negated) {
            const auto found = facts.find(name);
            if (found == facts.end()) {
                return false;
            }
            const GuardNameFacts& fact = found->second;
            return fact.bindings == 1 &&
                fact.declInit.has_value() &&
                !fact.declInRepeatedOrClosure &&
                fact.assigns == 1 && !fact.tainted &&
                fact.stepAssign == assign &&
                fact.step != 0 &&
                counterTrueAtMostOnce(
                    *fact.declInit, fact.step,
                    negated
                        ? negatedCounterOp(counter.op)
                        : counter.op,
                    counter.bound);
        };

    for (const GuardCandidate& candidate : candidates) {
        if (candidate.counter.has_value()) {
            if (counterProven(candidate.name,
                              candidate.assign,
                              *candidate.counter,
                              false)) {
                onceGuardBlocks.insert(
                    candidate.thenBlock);
            }
            continue;
        }
        const auto found = facts.find(candidate.name);
        if (found == facts.end()) {
            continue;
        }
        const GuardNameFacts& fact = found->second;
        if (fact.bindings == 1 &&
            (candidate.declValue ? fact.declIsVarTrue
                                 : fact.declIsVarFalse) &&
            !fact.declInRepeatedOrClosure &&
            fact.assigns == 1 && !fact.tainted) {
            onceGuardBlocks.insert(candidate.thenBlock);
        }
    }
    for (const GuardCandidate& candidate :
         loopCandidates) {
        if (candidate.counter.has_value()) {
            if (counterProven(candidate.name,
                              candidate.assign,
                              *candidate.counter,
                              false)) {
                onceGuardLoopBodies.insert(
                    candidate.thenBlock);
            }
            continue;
        }
        const auto found = facts.find(candidate.name);
        if (found == facts.end()) {
            continue;
        }
        const GuardNameFacts& fact = found->second;
        if (fact.bindings == 1 &&
            (candidate.declValue ? fact.declIsVarTrue
                                 : fact.declIsVarFalse) &&
            !fact.declInRepeatedOrClosure &&
            fact.assigns == 1 && !fact.tainted) {
            onceGuardLoopBodies.insert(
                candidate.thenBlock);
        }
    }
    for (const GuardStopCandidate& candidate :
         stopCandidates) {
        if (candidate.counter.has_value()) {
            if (counterProven(candidate.name,
                              candidate.assign,
                              *candidate.counter,
                              true)) {
                onceGuardStopSpans[candidate.start] =
                    candidate.end;
            }
            continue;
        }
        const auto found = facts.find(candidate.name);
        if (found == facts.end()) {
            continue;
        }
        const GuardNameFacts& fact = found->second;
        if (fact.bindings == 1 &&
            (candidate.declValue ? fact.declIsVarTrue
                                 : fact.declIsVarFalse) &&
            !fact.declInRepeatedOrClosure &&
            fact.assigns == 1 && !fact.tainted) {
            onceGuardStopSpans[candidate.start] =
                candidate.end;
        }
    }
}

} // namespace claw::frontend
