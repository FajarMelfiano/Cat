#include "claw_ir/mir/analysis/closure_escape/mir_closure_escape.h"
#include "claw_ir/mir/analysis/closure_escape/mir_closure_escape_internal.h"

#include "claw_ir/mir/analysis/mir_cfg.h"

#include <algorithm>
#include <deque>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace claw::frontend::mir_analysis {

namespace closure_escape_detail {


// Tracks identities derived from `seed` inside one instance
// of a function; true when a derived value escapes. The use
// classification mirrors admission's derived_value_escapes
// over LIR, with MIR binding initialization as the
// local-slot store. Only the call classification is
// instantiation-sensitive: forwarding is judged against the
// callee instance this substitution selects.
//
// The tracking is flow-sensitive per literal: the derived
// identities are a may-set over the CFG, generated at the
// creation instruction (or at entry for a parameter seed),
// propagated through binding initializers and local-slot
// stores, and killed when the slot is rebound to a value
// that is not derived. Two closure literals sharing one
// slot in sequence therefore keep separate fates -- the
// borrow literal that is only called does not poison the
// `move` literal stored after the rebind, and the `move`
// literal stored first does not launder the borrow literal
// stored after it. Branch merges union the may-set (one
// branch keeping the borrow literal is enough to prove the
// escape at a store after the merge; both branches
// rebinding to `move` leaves the slot clean), loop back
// edges carry the set around (a store that receives the
// `move` literal on the first iteration and the borrow
// literal, rebound at the loop tail, on the second is
// proven), and an alias taken before the rebind keeps its
// own derived identity. Blocks no CFG path reaches are not
// judged: a creation there never executes. A literal
// branch condition takes only one CFG edge (mir_cfg.cpp),
// so a store in a constant-dead branch is not judged
// here; admission prunes the same edge, so `check` and
// `build` agree on the dead store.
//
// `forwardingQueries`, when given, collects every
// (callee instance, parameter) pair a derived value was
// forwarded to on a non-escaping evaluation, so the
// parameter fixpoint can re-evaluate only dependents of a
// parameter that flips to escaping.
bool EscapeAnalysis::derivedValueEscapes(
    size_t instanceIndex, const std::string& seed,
    std::optional<std::pair<size_t, size_t>> creation 
,
    std::vector<std::pair<size_t, size_t>>* forwardingQueries 
,
    bool carrierMode ) {
    const size_t functionIndex = instances[instanceIndex].function;
    const MirFunction& function =
        *functions[functionIndex].function;
    if (cfgByFunction.size() != functions.size()) {
        cfgByFunction.assign(functions.size(), std::nullopt);
    }
    if (!cfgByFunction[functionIndex].has_value()) {
        cfgByFunction[functionIndex] = buildMirCfg(function);
    }
    const MirCfg& cfg = *cfgByFunction[functionIndex];
    const size_t blocks = function.blocks.size();
    if (blocks == 0 || cfg.reversePostOrder.empty()) {
        return false;
    }
    std::unordered_set<std::string> paramIdentities;
    for (const MirParam& param : function.params) {
        paramIdentities.insert(
            identity(param.bindingKey, param.name));
    }
    using Derived = std::unordered_set<std::string>;
    std::vector<Derived> in(blocks), out(blocks);
    // One instruction's gen/kill step over the derived set.
    // Definitions kill: a binding, slot store, or result
    // temp holds the derived value exactly when its source
    // does, so rebinding a slot to another literal replaces
    // the identity instead of accumulating it.
    const auto step = [&](Derived& derived, size_t b, size_t n) {
        const MirInst& inst = function.blocks[b].insts[n];
        const auto setDerived =
            [&](const std::string& target, bool value) {
                if (target.empty()) {
                    return;
                }
                if (value) {
                    derived.insert(target);
                } else {
                    derived.erase(target);
                }
            };
        if (const auto* binding =
                std::get_if<MirBindingInst>(&inst)) {
            setDerived(
                identity(binding->bindingKey, binding->name),
                binding->init.has_value() &&
                    derived.contains(
                        valueIdentity(*binding->init)));
        } else if (
            const auto* store =
                std::get_if<MirStoreInst>(&inst)) {
            if (!store->throughBorrow) {
                setDerived(
                    identity(
                        store->targetBindingKey, store->target),
                    derived.contains(
                        valueIdentity(store->value)));
            }
            // A store through a borrow writes the pointee,
            // not the slot identity: the slot may still hold
            // the derived value through another alias, so
            // its identity is kept (the value itself is
            // classified as an escape below when derived).
        } else if (
            const auto* call = std::get_if<MirCallInst>(&inst)) {
            if (carrierMode) {
                // Local storage propagates the identity to
                // the container owner, a capturing closure
                // carries it in its result, and a resolved
                // call may hand its argument back. Only the
                // frame escapes classified below dangle.
                const std::string tag =
                    call->builtinTag.value_or("");
                bool argDerived = false;
                for (const MirValue& arg : call->args) {
                    argDerived = argDerived ||
                        derived.contains(valueIdentity(arg));
                }
                if (argDerived && isStoringBuiltinTag(tag) &&
                    call->builtinReceiver.has_value()) {
                    derived.insert(valueIdentity(
                        *call->builtinReceiver));
                }
                if (argDerived &&
                    (tag.empty() ||
                     tag == "Generic.call" ||
                     tag == "Generic.method")) {
                    // A resolved callee may store the
                    // derived closure through a `ref mut`
                    // place argument (generic stash, a
                    // forwarding store helper): the target
                    // place then carries the identity in
                    // this frame.
                    for (const MirValue& arg : call->args) {
                        if (!derived.contains(
                                valueIdentity(arg)) &&
                            arg.type.rfind("ref mut ", 0) ==
                                0 &&
                            typeMayContainFn(
                                arg.type, instanceIndex)) {
                            derived.insert(
                                valueIdentity(arg));
                        }
                    }
                    if (call->builtinReceiver.has_value() &&
                        !derived.contains(valueIdentity(
                            *call->builtinReceiver)) &&
                        call->builtinReceiver->type.rfind(
                            "ref mut ", 0) == 0 &&
                        typeMayContainFn(
                            call->builtinReceiver->type,
                            instanceIndex)) {
                        derived.insert(valueIdentity(
                            *call->builtinReceiver));
                    }
                }
                if (call->result.has_value()) {
                    const bool receiverDerived =
                        call->builtinReceiver.has_value() &&
                        derived.contains(valueIdentity(
                            *call->builtinReceiver));
                    const bool resultDerived =
                        (creation.has_value() &&
                         creation->first == b &&
                         creation->second == n) ||
                        (argDerived &&
                         (tag == "Closure.create" ||
                          tag == "Closure.create_move" ||
                          isLiteralBuiltinTag(tag) ||
                          ((tag.empty() ||
                            tag == "Generic.call" ||
                            tag == "Generic.method") &&
                           typeMayContainFn(
                               call->type, instanceIndex)))) ||
                        (receiverDerived &&
                         typeMayContainFn(
                             call->type, instanceIndex) &&
                         // An `Id[fn]` result is an index
                         // into the container, not the
                         // closure: handing it back to
                         // `try_get` does not forward the
                         // derived value.
                         call->type.find("Id[") ==
                             std::string::npos);
                    setDerived(*call->result, resultDerived);
                }
            } else if (call->result.has_value()) {
                if (creation.has_value() &&
                    creation->first == b &&
                    creation->second == n) {
                    derived.insert(seed);
                } else {
                    derived.erase(*call->result);
                }
            }
        } else if (
            const auto* fieldStore =
                std::get_if<MirStoreFieldInst>(&inst)) {
            if (carrierMode &&
                derived.contains(
                    valueIdentity(fieldStore->value))) {
                derived.insert(
                    valueIdentity(fieldStore->object));
            }
        } else if (
            const auto* indexStore =
                std::get_if<MirStoreIndexInst>(&inst)) {
            if (carrierMode &&
                derived.contains(
                    valueIdentity(indexStore->value))) {
                derived.insert(
                    valueIdentity(indexStore->object));
            }
        } else if (
            const auto* field =
                std::get_if<MirFieldInst>(&inst)) {
            setDerived(
                field->result,
                carrierMode &&
                    derived.contains(
                        valueIdentity(field->object)) &&
                    typeMayContainFn(field->type,
                                     instanceIndex));
        } else if (
            const auto* index =
                std::get_if<MirIndexInst>(&inst)) {
            setDerived(
                index->result,
                carrierMode &&
                    derived.contains(
                        valueIdentity(index->object)) &&
                    typeMayContainFn(index->type,
                                     instanceIndex));
        } else if (
            const auto* unary =
                std::get_if<MirUnaryInst>(&inst)) {
            derived.erase(unary->result);
        } else if (
            const auto* binary =
                std::get_if<MirBinaryInst>(&inst)) {
            derived.erase(binary->result);
        } else if (
            const auto* choice =
                std::get_if<MirChoiceMakeInst>(&inst)) {
            bool payloadDerived = false;
            if (carrierMode) {
                for (const MirValue& payload :
                     choice->payloads) {
                    payloadDerived = payloadDerived ||
                        derived.contains(
                            valueIdentity(payload));
                }
            }
            setDerived(choice->result, payloadDerived);
        } else if (
            const auto* scan =
                std::get_if<MirScanInitInst>(&inst)) {
            if (!scan->itemName.empty()) {
                derived.erase(identity(
                    scan->itemBindingKey, scan->itemName));
            }
            if (!scan->indexName.empty()) {
                derived.erase(identity(
                    scan->indexBindingKey, scan->indexName));
            }
        } else if (
            const auto* tryInst =
                std::get_if<MirTryInst>(&inst)) {
            // The ok binding is defined for the continuation
            // and the fail binding only on the fail edge; a
            // derived scrutinee is classified as an escape
            // below, so both payload identities are clean,
            // and killing both keeps a loop-carried identity
            // from a previous iteration out of either path.
            if (carrierMode &&
                derived.contains(
                    valueIdentity(tryInst->value))) {
                derived.insert(identity(
                    tryInst->okBindingKey, tryInst->okName));
            } else {
                derived.erase(identity(
                    tryInst->okBindingKey, tryInst->okName));
            }
            derived.erase(identity(
                tryInst->failBindingKey, tryInst->failName));
        }
    };
    // The derived set an edge carries into its target. Edge
    // definitions kill the identities they bind: pick case
    // payloads and scan item/index are fresh values
    // extracted from a scrutinee or iterable whose own
    // derived use is classified as an escape at the
    // defining instruction. The try fail edge is mid-block,
    // so it snapshots the set at the try instruction, not
    // at block end -- a rebind after the try in the same
    // block must not kill (or create) the identity the
    // fail path carries.
    const auto edgeOut = [&](const MirEdge& edge) {
        Derived derived;
        if (edge.kind == MirEdgeKind::TryFail) {
            derived = in[edge.from];
            const MirBlock& from = function.blocks[edge.from];
            if (from.insts.empty()) {
                return derived;
            }
            const size_t last =
                std::min(edge.instIndex, from.insts.size() - 1);
            for (size_t n = 0; n <= last; ++n) {
                step(derived, edge.from, n);
            }
            return derived;
        }
        derived = out[edge.from];
        const MirBlock& from = function.blocks[edge.from];
        if (edge.instIndex >= from.insts.size()) {
            return derived;
        }
        const MirInst& inst = from.insts[edge.instIndex];
        if (edge.kind == MirEdgeKind::PickCase) {
            if (const auto* pick =
                    std::get_if<MirPickInst>(&inst);
                pick != nullptr &&
                edge.caseIndex < pick->cases.size()) {
                const MirPickCase& item =
                    pick->cases[edge.caseIndex];
                const bool scrutineeDerived =
                    carrierMode &&
                    derived.contains(
                        valueIdentity(pick->value));
                for (size_t i = 0; i < item.bindings.size();
                     ++i) {
                    const std::string key = identity(
                        i < item.bindingKeys.size()
                            ? item.bindingKeys[i]
                            : std::string{},
                        item.bindings[i]);
                    if (scrutineeDerived) {
                        derived.insert(key);
                    } else {
                        derived.erase(key);
                    }
                }
            }
        } else if (
            edge.kind == MirEdgeKind::ScanBody ||
            edge.kind == MirEdgeKind::ScanExit) {
            if (const auto* scan =
                    std::get_if<MirScanInst>(&inst)) {
                if (!scan->itemName.empty()) {
                    const std::string key = identity(
                        scan->itemBindingKey, scan->itemName);
                    if (carrierMode &&
                        edge.kind ==
                            MirEdgeKind::ScanBody &&
                        derived.contains(
                            valueIdentity(scan->iterable)) &&
                        typeMayContainFn(scan->itemType,
                                         instanceIndex)) {
                        derived.insert(key);
                    } else {
                        derived.erase(key);
                    }
                }
                if (!scan->indexName.empty()) {
                    derived.erase(identity(
                        scan->indexBindingKey,
                        scan->indexName));
                }
            }
        }
        return derived;
    };
    // Forward may-dataflow to the least fixpoint. Every
    // transfer is a positive boolean function of the input
    // set (an identity survives, is generated from a
    // derived source, or is killed by a definition whose
    // source is not derived), so growing in/out by union
    // converges to that fixpoint.
    bool changed = true;
    while (changed) {
        changed = false;
        for (const size_t b : cfg.reversePostOrder) {
            Derived nextIn;
            if (b == 0 && !creation.has_value()) {
                nextIn.insert(seed);
            }
            for (const size_t edgeIndex : cfg.predecessors[b]) {
                const MirEdge& edge = cfg.edges[edgeIndex];
                if (!edge.to.has_value() ||
                    !cfg.reachable[edge.from]) {
                    continue;
                }
                Derived pred = edgeOut(edge);
                nextIn.insert(pred.begin(), pred.end());
            }
            const size_t inBefore = in[b].size();
            in[b].insert(nextIn.begin(), nextIn.end());
            if (in[b].size() != inBefore) {
                changed = true;
            }
            Derived nextOut = in[b];
            for (size_t n = 0;
                 n < function.blocks[b].insts.size(); ++n) {
                step(nextOut, b, n);
            }
            const size_t outBefore = out[b].size();
            out[b].insert(nextOut.begin(), nextOut.end());
            if (out[b].size() != outBefore) {
                changed = true;
            }
        }
    }
    // Final classification pass over reachable blocks with
    // the derived set at each instruction point.
    for (const size_t b : cfg.reversePostOrder) {
        Derived derived = in[b];
        const MirBlock& block = function.blocks[b];
        for (size_t n = 0; n < block.insts.size(); ++n) {
            const MirInst& inst = block.insts[n];
            const auto isDerived = [&](const MirValue& value) {
                return derived.contains(valueIdentity(value));
            };
            const auto forwards =
                [&](const CalleeResolution& callee, size_t param) {
                    if (forwardingQueries != nullptr &&
                        !callee.optimistic) {
                        for (const size_t index :
                             callee.instances) {
                            forwardingQueries->emplace_back(
                                index, param);
                        }
                    }
                    return forwardsSafely(callee, param);
                };
            if (const auto* store =
                    std::get_if<MirStoreInst>(&inst)) {
                if (store->throughBorrow &&
                    isDerived(store->value)) {
                    return true;
                }
            } else if (
                const auto* call =
                    std::get_if<MirCallInst>(&inst)) {
                const std::string tag =
                    call->builtinTag.value_or("");
                if (tag == "Closure.call") {
                    // Calling the derived closure is the
                    // local use; handing it to another
                    // closure as an argument is not: that
                    // closure's parameter is unknown here,
                    // exactly as admission treats it.
                    for (const MirValue& arg : call->args) {
                        if (isDerived(arg)) {
                            return true;
                        }
                    }
                } else if (
                    tag == "Closure.create" ||
                    tag == "Closure.create_move") {
                    // Captured by another closure: the
                    // derived value now lives in that
                    // closure's environment. In carrier
                    // mode the identity propagates to the
                    // outer closure instead; only its own
                    // frame escape dangles.
                    if (!carrierMode) {
                        for (const MirValue& arg :
                             call->args) {
                            if (isDerived(arg)) {
                                return true;
                            }
                        }
                    }
                } else {
                    const CalleeResolution callee =
                        tag.empty() || tag == "Generic.call" ||
                                tag == "Generic.method"
                            ? calleeResolution(instanceIndex, *call)
                            : CalleeResolution{};
                    if (call->builtinReceiver.has_value() &&
                        isDerived(*call->builtinReceiver)) {
                        // A generic method's receiver is its
                        // `self` parameter (parameter 0); any
                        // other builtin receiver (push, alloc,
                        // Show, ...) keeps the value.
                        if (tag == "Generic.method") {
                            if (!forwards(callee, 0)) {
                                return true;
                            }
                        } else if (!carrierMode) {
                            return true;
                        }
                        // Carrier mode: a method on a local
                        // container holding the closure
                        // (`fs.len()`, `fs.push(other)`)
                        // keeps it in this frame.
                    }
                    // A generic method spells its receiver as
                    // the builtin receiver, so explicit
                    // arguments start at parameter 1; every
                    // other resolved call (free function, or
                    // a method whose receiver is args[0])
                    // aligns arguments with parameters.
                    const size_t paramOffset =
                        tag == "Generic.method" ? 1 : 0;
                    for (size_t a = 0; a < call->args.size();
                         ++a) {
                        if (!isDerived(call->args[a])) {
                            continue;
                        }
                        if (carrierMode &&
                            isLiteralBuiltinTag(tag)) {
                            continue;
                        }
                        if (carrierMode && !tag.empty() &&
                            tag != "Generic.call" &&
                            tag != "Generic.method" &&
                            call->args[a].type.rfind(
                                "Id[", 0) == 0) {
                            // An index into the local
                            // container (`arena.try_get(id)`)
                            // does not forward the closure.
                            continue;
                        }
                        if (carrierMode &&
                            isStoringBuiltinTag(tag)) {
                            // Storing into a local container
                            // is frame-local; storing through
                            // a parameter container escapes.
                            if (call->builtinReceiver
                                    .has_value() &&
                                paramIdentities.contains(
                                    valueIdentity(
                                        *call
                                             ->builtinReceiver))) {
                                return true;
                            }
                            continue;
                        }
                        if (carrierMode &&
                            (callee.optimistic ||
                             !callee.instances.empty())) {
                            // Implicit fn provenance: a
                            // resolved callee may return the
                            // closure or store it through a
                            // place argument; both keep it
                            // guarded in this frame (the
                            // result/target identity
                            // propagates above), and a
                            // static store is rejected in
                            // the callee body. It escapes
                            // only through a place rooted at
                            // a parameter of this function,
                            // whose caller cannot guard a
                            // local owner.
                            bool throughParamPlace = false;
                            for (size_t q = 0;
                                 q < call->args.size();
                                 ++q) {
                                if (q != a &&
                                    call->args[q].type.rfind(
                                        "ref mut ", 0) == 0 &&
                                    typeMayContainFn(
                                        call->args[q].type,
                                        instanceIndex) &&
                                    paramIdentities.contains(
                                        valueIdentity(
                                            call->args[q]))) {
                                    throughParamPlace = true;
                                }
                            }
                            if (call->builtinReceiver
                                    .has_value() &&
                                call->builtinReceiver->type
                                        .rfind("ref mut ",
                                               0) == 0 &&
                                typeMayContainFn(
                                    call->builtinReceiver->type,
                                    instanceIndex) &&
                                paramIdentities.contains(
                                    valueIdentity(
                                        *call
                                             ->builtinReceiver))) {
                                throughParamPlace = true;
                            }
                            if (throughParamPlace) {
                                return true;
                            }
                            continue;
                        }
                        if (!forwards(callee,
                                      a + paramOffset)) {
                            return true;
                        }
                    }
                }
            } else if (
                const auto* ret =
                    std::get_if<MirReturnInst>(&inst)) {
                if (isDerived(ret->value)) {
                    return true;
                }
            } else if (
                const auto* field =
                    std::get_if<MirStoreFieldInst>(&inst)) {
                if (carrierMode) {
                    if (isDerived(field->value) &&
                        paramIdentities.contains(
                            valueIdentity(field->object))) {
                        return true;
                    }
                } else if (isDerived(field->object) ||
                           isDerived(field->value)) {
                    return true;
                }
            } else if (
                const auto* index =
                    std::get_if<MirStoreIndexInst>(&inst)) {
                // The stored value itself escapes into the
                // element, exactly as admission classifies
                // it; judging only object/index laundered a
                // borrow literal rebound into a slot and
                // index-assigned (`fs[0] = f`) past `check`.
                if (carrierMode) {
                    if (isDerived(index->value) &&
                        paramIdentities.contains(
                            valueIdentity(index->object))) {
                        return true;
                    }
                } else if (isDerived(index->object) ||
                           isDerived(index->index) ||
                           isDerived(index->value)) {
                    return true;
                }
            } else if (
                const auto* choice =
                    std::get_if<MirChoiceMakeInst>(&inst)) {
                for (const MirValue& payload : choice->payloads) {
                    if (!carrierMode && isDerived(payload)) {
                        return true;
                    }
                }
            } else if (
                const auto* branch =
                    std::get_if<MirBranchInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(branch->condition)) {
                    return true;
                }
            } else if (
                const auto* scan =
                    std::get_if<MirScanInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(scan->iterable)) {
                    return true;
                }
            } else if (
                const auto* scan =
                    std::get_if<MirScanInitInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(scan->iterable)) {
                    return true;
                }
            } else if (
                const auto* pick =
                    std::get_if<MirPickInst>(&inst)) {
                if (!carrierMode && isDerived(pick->value)) {
                    return true;
                }
            } else if (
                const auto* tryInst =
                    std::get_if<MirTryInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(tryInst->value)) {
                    return true;
                }
            } else if (
                const auto* field =
                    std::get_if<MirFieldInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(field->object)) {
                    return true;
                }
            } else if (
                const auto* index =
                    std::get_if<MirIndexInst>(&inst)) {
                if (!carrierMode &&
                    (isDerived(index->object) ||
                     isDerived(index->index))) {
                    return true;
                }
            } else if (
                const auto* unary =
                    std::get_if<MirUnaryInst>(&inst)) {
                if (!carrierMode &&
                    isDerived(unary->operand)) {
                    return true;
                }
            } else if (
                const auto* binary =
                    std::get_if<MirBinaryInst>(&inst)) {
                if (!carrierMode &&
                    (isDerived(binary->left) ||
                     isDerived(binary->right))) {
                    return true;
                }
            }
            // Binding/local store/discard/drop/goto/stop/
            // skip carry no derived value operand that can
            // escape: dropping the closure cannot keep it
            // alive.
            step(derived, b, n);
        }
    }
    return false;
}


// Fixpoint over instances: a parameter of an instance
// escapes when the value derived from it escapes inside
// that instance. Starting from non-escaping and only
// marking escapes keeps forwarding and (mutual) recursion
// admitted while a storing/returning callee instance
// poisons every parameter that forwards to it -- and only
// those: the same template at a call-only instantiation
// stays clean. Every parameter is summarized: a generic
// type parameter can be instantiated with a closure type,
// and the summary is only consulted for a borrow-closure
// argument, which type checking only admits where a closure
// value fits.
//
// Worklist form: each non-escaping evaluation records the
// (callee instance, parameter) pairs it forwarded a derived
// value to, and a parameter flipping to escaping
// re-evaluates only its recorded dependents. A forwarding
// chain of any length therefore costs one evaluation per
// hop per flip instead of a full rescan per hop, which is
// what lets the instance breadth cap sit far above the old
// 256 without a quadratic check on chain-shaped programs.
void EscapeAnalysis::computeParamEscapes() {
    using ParamRef = std::pair<size_t, size_t>;
    std::map<ParamRef, std::set<ParamRef>> dependents;
    std::deque<ParamRef> work;
    std::set<ParamRef> queued;
    const auto enqueue = [&](ParamRef ref) {
        if (ref.first < instances.size() &&
            ref.second <
                instances[ref.first].paramEscapes.size() &&
            !instances[ref.first].paramEscapes[ref.second] &&
            queued.insert(ref).second) {
            work.push_back(ref);
        }
    };
    // Callees are discovered after their callers, so
    // evaluating in reverse discovery order settles most
    // summaries before the parameters forwarding to them.
    for (size_t i = instances.size(); i-- > 0;) {
        for (size_t p = 0;
             p < instances[i].paramEscapes.size(); ++p) {
            enqueue({i, p});
        }
    }
    std::vector<ParamRef> queries;
    size_t knownInstances = instances.size();
    while (!work.empty()) {
        const ParamRef ref = work.front();
        work.pop_front();
        queued.erase(ref);
        const size_t i = ref.first;
        const size_t p = ref.second;
        if (i >= instances.size() ||
            instances[i].paramEscapes[p]) {
            continue;
        }
        const MirFunction& function =
            *functions[instances[i].function].function;
        const std::string seed = identity(
            function.params[p].bindingKey,
            function.params[p].name);
        queries.clear();
        const bool escapes = derivedValueEscapes(
            i, seed, std::nullopt, &queries);
        // Resolution during evaluation can still discover
        // an instance discovery did not reach; summarize it
        // too instead of leaving its parameters optimistic.
        while (knownInstances < instances.size()) {
            const size_t fresh = knownInstances++;
            for (size_t q = 0;
                 q < instances[fresh].paramEscapes.size();
                 ++q) {
                enqueue({fresh, q});
            }
        }
        if (escapes) {
            instances[i].paramEscapes[p] = 1;
            const auto found = dependents.find(ref);
            if (found != dependents.end()) {
                for (const ParamRef dependent : found->second) {
                    enqueue(dependent);
                }
            }
        } else {
            for (const ParamRef query : queries) {
                dependents[query].insert(ref);
            }
        }
    }
}


bool isBorrowCreation(const MirInst& inst) {
    const auto* call = std::get_if<MirCallInst>(&inst);
    return call != nullptr && call->builtinTag.has_value() &&
        *call->builtinTag == "Closure.create" && !call->args.empty() &&
        call->result.has_value();
}


// A `move` creation whose environment copies a view of
// borrowed storage (`Span`, `Str`, `ref`, `Maybe[Str]`, a
// closure value that may itself view an owner). With the
// instance substitution applied, a generic capture `T`
// instantiated as `Span[Int32]` counts; the abstract
// template instance does not report.
bool isCarrierCreation(
    const MirInst& inst, const Substitution& subst) {
    const auto* call = std::get_if<MirCallInst>(&inst);
    if (call == nullptr || !call->builtinTag.has_value() ||
        *call->builtinTag != "Closure.create_move" ||
        call->args.empty() || !call->result.has_value()) {
        return false;
    }
    for (const MirValue& arg : call->args) {
        std::string captureType = arg.type;
        if (arg.mutatedCapture &&
            captureType.rfind("ref mut ", 0) == 0) {
            // The `ref mut` spelling names the environment
            // slot of a mutated capture; only the captured
            // value's own type can carry a borrow.
            captureType = captureType.substr(8);
        }
        if (typeSpellingCarriesBorrow(
                substituteType(captureType, subst))) {
            return true;
        }
    }
    return false;
}


// Identities whose value may borrow from a parameter of
// this function (implicit fn provenance, ratified design decision
// 2026-12-26): parameters seed the set, and every
// projection, payload, container store/extract, and
// provenance-stamped call result propagates it. A carrier
// capture in this set may cross the frame; the caller
// guards the source owner while the closure lives. A
// capture outside the set borrows a local owner (or is
// unproven) and keeps the frame-escape rejection.
std::unordered_set<std::string> paramDerivedIdentities(
    const MirFunction& function) {
    std::unordered_set<std::string> derived;
    for (const MirParam& param : function.params) {
        derived.insert(identity(param.bindingKey, param.name));
    }
    const auto isDerived = [&](const MirValue& value) {
        return derived.contains(valueIdentity(value)) ||
            (!value.borrowRootKey.empty() &&
             derived.contains(value.borrowRootKey)) ||
            (!value.borrowRootName.empty() &&
             derived.contains(value.borrowRootName));
    };
    bool changed = true;
    while (changed) {
        changed = false;
        const auto add = [&](const std::string& id) {
            if (!id.empty() && derived.insert(id).second) {
                changed = true;
            }
        };
        for (const MirBlock& block : function.blocks) {
            for (const MirInst& inst : block.insts) {
                if (const auto* binding =
                        std::get_if<MirBindingInst>(&inst)) {
                    if (binding->init.has_value() &&
                        isDerived(*binding->init)) {
                        add(identity(binding->bindingKey,
                                     binding->name));
                    }
                } else if (const auto* store =
                               std::get_if<MirStoreInst>(&inst)) {
                    if (isDerived(store->value)) {
                        add(identity(store->targetBindingKey,
                                     store->target));
                    }
                } else if (const auto* fieldStore =
                               std::get_if<MirStoreFieldInst>(
                                   &inst)) {
                    if (isDerived(fieldStore->value)) {
                        add(valueIdentity(fieldStore->object));
                    }
                } else if (const auto* indexStore =
                               std::get_if<MirStoreIndexInst>(
                                   &inst)) {
                    if (isDerived(indexStore->value)) {
                        add(valueIdentity(indexStore->object));
                    }
                } else if (const auto* field =
                               std::get_if<MirFieldInst>(&inst)) {
                    if (isDerived(field->object)) {
                        add(field->result);
                    }
                } else if (const auto* index =
                               std::get_if<MirIndexInst>(&inst)) {
                    if (isDerived(index->object)) {
                        add(index->result);
                    }
                } else if (const auto* choice =
                               std::get_if<MirChoiceMakeInst>(
                                   &inst)) {
                    for (const MirValue& payload :
                         choice->payloads) {
                        if (isDerived(payload)) {
                            add(choice->result);
                        }
                    }
                } else if (const auto* pick =
                               std::get_if<MirPickInst>(&inst)) {
                    if (isDerived(pick->value)) {
                        for (const MirPickCase& item :
                             pick->cases) {
                            for (size_t i = 0;
                                 i < item.bindings.size(); ++i) {
                                add(identity(
                                    i < item.bindingKeys.size()
                                        ? item.bindingKeys[i]
                                        : std::string{},
                                    item.bindings[i]));
                            }
                        }
                    }
                } else if (const auto* tryInst =
                               std::get_if<MirTryInst>(&inst)) {
                    if (isDerived(tryInst->value)) {
                        add(identity(tryInst->okBindingKey,
                                     tryInst->okName));
                        add(identity(tryInst->failBindingKey,
                                     tryInst->failName));
                    }
                } else if (const auto* scan =
                               std::get_if<MirScanInst>(&inst)) {
                    if (isDerived(scan->iterable)) {
                        add(identity(scan->itemBindingKey,
                                     scan->itemName));
                    }
                } else if (const auto* call =
                               std::get_if<MirCallInst>(&inst)) {
                    const std::string tag =
                        call->builtinTag.value_or("");
                    bool argDerived = false;
                    for (const MirValue& arg : call->args) {
                        argDerived =
                            argDerived || isDerived(arg);
                    }
                    const bool receiverDerived =
                        call->builtinReceiver.has_value() &&
                        isDerived(*call->builtinReceiver);
                    if (argDerived &&
                        isStoringBuiltinTag(tag) &&
                        call->builtinReceiver.has_value()) {
                        add(valueIdentity(
                            *call->builtinReceiver));
                    }
                    if (!call->result.has_value()) {
                        continue;
                    }
                    bool resultDerived = false;
                    if (call->borrowStaticResult) {
                        resultDerived = true;
                    }
                    if (call->borrowFromReceiver &&
                        receiverDerived) {
                        resultDerived = true;
                    }
                    std::vector<size_t> sources =
                        call->borrowSourceArgs;
                    if (sources.empty() &&
                        call->borrowSourceArg.has_value()) {
                        sources.push_back(
                            *call->borrowSourceArg);
                    }
                    for (const size_t source : sources) {
                        if (source < call->args.size() &&
                            isDerived(call->args[source])) {
                            resultDerived = true;
                        }
                    }
                    if (argDerived &&
                        (tag == "Closure.create" ||
                         tag == "Closure.create_move" ||
                         isLiteralBuiltinTag(tag) ||
                         call->type.find("fn(") !=
                             std::string::npos ||
                         typeSpellingCarriesBorrow(call->type))) {
                        resultDerived = true;
                    }
                    if (receiverDerived &&
                        (call->type.find("fn(") !=
                             std::string::npos ||
                         typeSpellingCarriesBorrow(call->type))) {
                        resultDerived = true;
                    }
                    if (resultDerived) {
                        add(*call->result);
                    }
                }
            }
        }
    }
    return derived;
}


bool carrierCreationProvenanceIsParam(
    const MirFunction& function, const MirCallInst& call,
    const Substitution& subst) {
    const std::unordered_set<std::string> derived =
        paramDerivedIdentities(function);
    for (const MirValue& arg : call.args) {
        std::string captureType = arg.type;
        if (arg.mutatedCapture &&
            captureType.rfind("ref mut ", 0) == 0) {
            captureType = captureType.substr(8);
        }
        if (!typeSpellingCarriesBorrow(
                substituteType(captureType, subst))) {
            continue;
        }
        if (!derived.contains(valueIdentity(arg)) &&
            (arg.borrowRootKey.empty() ||
             !derived.contains(arg.borrowRootKey)) &&
            (arg.borrowRootName.empty() ||
             !derived.contains(arg.borrowRootName))) {
            return false;
        }
    }
    return true;
}


// Trigger form: a generic capture may instantiate as a
// carrier, so the analysis must run to judge the concrete
// instance even when no spelling names a view yet.
bool mayBeCarrierCreation(
    const MirInst& inst,
    const std::vector<std::string>& typeParams) {
    if (isCarrierCreation(inst, {})) {
        return true;
    }
    const auto* call = std::get_if<MirCallInst>(&inst);
    if (call == nullptr || !call->builtinTag.has_value() ||
        *call->builtinTag != "Closure.create_move") {
        return false;
    }
    for (const MirValue& arg : call->args) {
        for (const std::string& param : typeParams) {
            if (mentionsToken(arg.type, param)) {
                return true;
            }
        }
    }
    return false;
}

} // namespace closure_escape_detail

} // namespace claw::frontend::mir_analysis
