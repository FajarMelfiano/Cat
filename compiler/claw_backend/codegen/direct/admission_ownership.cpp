#include "claw_backend/codegen/direct/admission_internal.h"

#include <algorithm>
#include <cstdint>
#include <unordered_map>
#include <utility>
#include <vector>

namespace claw::codegen::direct {

using namespace claw::frontend;
using namespace admission_detail;

namespace admission_detail {
namespace {

// CFG initialization/ownership-state verification. Admission must not
// trust the frontend to have scheduled drops correctly: double drop,
// use-after-drop, use of an uninitialized object, and moving an owned
// value into storage then dropping the source all generate double
// frees in the builder, so they reject here.
//
// State per identity, joined at block entries (must-analysis):
//   Unknown  no predecessor information yet (top)
//   Uninit   object allocated, no store yet on every path
//   Live     initialized and owned on every path
//   Dropped  dropped/moved on every path
//   Maybe    paths disagree (bottom; any use/drop rejects)
enum class OwnState : std::uint8_t { Unknown, Uninit, Live, Dropped, Maybe };

// Copyable-closure provenance, joined alongside ownership: a
// `fn(A) -> R` value proven to carry a borrow or
// non-capturing environment (created by `Closure.create`,
// never `Closure.create_move`, a parameter, or a container
// element) copies by duplicating the fat pointer -- its
// environment drop header is null, so both copies may call
// and drop without freeing anything. The frontend accepts
// exactly those copies (`var g = f` with `f` a borrow/static
// closure, both called afterwards) and rejects copying a
// `move`/parameter closure as use-after-move (CAT0201), so
// admission must not mark the source dropped for the proven
// copy, or a legal program rejects here as used-after-move.
// Provenance is a must-analysis: an identity is copyable at a
// join only when every reaching path proves it, and any
// rebind from an unproven source clears it.
//
// Absent is distinct from False exactly as a missing map entry
// was distinct from a stored false: joining Absent with a
// proven value records that value (and counts as a change),
// joining True with False clears to False.
enum class CopyableState : std::uint8_t { Absent, False, True };

// Dense per-identity state. Identities are interned to small
// integer ids once per function (IdentityTable below) and the
// state is two byte vectors indexed by id, so copying,
// comparing and joining a state are linear byte scans with no
// hashing or allocation. The hash-map form this replaced made
// the nested-scan depth workload cubic with a huge constant:
// the fixpoint needs depth+1 full passes (each pass bubbles
// the accumulated identities one nesting level outward), every
// block state accumulates every identity defined so far, and
// each pass copied/compared/joined every block's hash map of
// string keys. Admission was ~96% of `claw llvm` CPU at
// depth80 and `claw build` pays admission twice.
struct StateMap {
    std::vector<OwnState> own;
    std::vector<CopyableState> copyable;
    bool operator==(const StateMap&) const = default;
};

OwnState join_state(OwnState left, OwnState right) {
    if (left == OwnState::Unknown) return right;
    if (right == OwnState::Unknown) return left;
    return left == right ? left : OwnState::Maybe;
}

bool join_into(StateMap& target, const StateMap& source) {
    bool changed = false;
    for (std::size_t id = 0; id < source.own.size(); ++id) {
        const OwnState state = source.own[id];
        if (state != OwnState::Unknown) {
            const OwnState joined = join_state(target.own[id], state);
            if (joined != target.own[id]) {
                target.own[id] = joined;
                changed = true;
            }
        }
        const CopyableState copyable = source.copyable[id];
        if (copyable != CopyableState::Absent) {
            if (target.copyable[id] == CopyableState::Absent) {
                target.copyable[id] = copyable;
                changed = true;
            } else if (target.copyable[id] == CopyableState::True &&
                       copyable == CopyableState::False) {
                target.copyable[id] = CopyableState::False;
                changed = true;
            }
        }
    }
    return changed;
}

// Every identity the transfer function can touch, interned
// once: definition and binding identities first (so every
// tracked identity has an id), then every identity named by an
// instruction operand, result, object, store target, drop or
// inline try binding. tracked/owned are precomputed per id
// with exactly the rules the per-use lookups applied before
// (definition kind, first binding match, ref/owned-drop type
// resolution), so the fixpoint never re-resolves a type or
// rescans the binding list per use per pass. The sentinel id
// stands for an identity outside the table: untracked, not
// owned, state permanently Unknown/Absent, which is how the
// map form read a missing entry. No transfer assignment can
// reach the sentinel because every assignment target is
// interned by the instruction scan.
struct IdentityTable {
    std::unordered_map<std::string, std::size_t> ids;
    std::vector<char> tracked;
    std::vector<char> owned;
    // Binding identities materializing at each block start, in
    // binding_definitions order.
    std::vector<std::vector<std::size_t>> bindings_by_block;
    std::size_t sentinel = 0;

    std::size_t id_of(const std::string& identity) const {
        const auto found = ids.find(identity);
        return found == ids.end() ? sentinel : found->second;
    }
    std::size_t state_size() const { return sentinel + 1; }
};

IdentityTable build_identity_table(FunctionContext& context) {
    IdentityTable table;
    std::vector<std::string> names;
    const auto intern = [&](const std::string& identity) {
        if (!table.ids.contains(identity)) {
            table.ids.emplace(identity, names.size());
            names.push_back(identity);
        }
    };
    for (const auto& [identity, definition] : context.definitions) {
        (void)definition;
        intern(identity);
    }
    for (const auto& [identity, definition] : context.binding_definitions) {
        (void)definition;
        intern(identity);
    }
    const auto intern_value = [&](const LirValue& value) {
        intern(binding_identity(value.bindingKey, value.text));
    };
    for (const LirBlock& block : context.function.blocks) {
        for (const LirInst& inst : block.insts) {
            if (const auto* object = std::get_if<LirObjectInst>(&inst)) {
                intern(binding_identity(object->bindingKey, object->name));
            } else if (const auto* store = std::get_if<LirStoreInst>(&inst)) {
                intern(binding_identity(store->targetBindingKey, store->target));
                intern_value(store->value);
            } else if (const auto* store = std::get_if<LirStoreFieldInst>(&inst)) {
                intern_value(store->object);
                intern_value(store->value);
            } else if (const auto* store = std::get_if<LirStoreIndexInst>(&inst)) {
                intern_value(store->object);
                intern_value(store->index);
                intern_value(store->value);
            } else if (const auto* drop = std::get_if<LirDropInst>(&inst)) {
                intern(binding_identity(drop->bindingKey, drop->name));
            } else if (const auto* call = std::get_if<LirCallInst>(&inst)) {
                if (call->builtinReceiver.has_value()) {
                    intern_value(*call->builtinReceiver);
                }
                for (const LirValue& arg : call->args) {
                    intern_value(arg);
                }
                if (call->result.has_value()) {
                    intern(*call->result);
                }
            } else if (const auto* unary = std::get_if<LirUnaryInst>(&inst)) {
                intern_value(unary->operand);
                intern(unary->result);
            } else if (const auto* binary = std::get_if<LirBinaryInst>(&inst)) {
                intern_value(binary->left);
                intern_value(binary->right);
                intern(binary->result);
            } else if (const auto* field = std::get_if<LirFieldInst>(&inst)) {
                intern_value(field->object);
                intern(field->result);
            } else if (const auto* index = std::get_if<LirIndexInst>(&inst)) {
                intern_value(index->object);
                intern_value(index->index);
                intern(index->result);
            } else if (const auto* make = std::get_if<LirChoiceMakeInst>(&inst)) {
                for (const LirValue& payload : make->payloads) {
                    intern_value(payload);
                }
                intern(make->result);
            } else if (const auto* view = std::get_if<LirStrRangeViewInst>(&inst)) {
                intern_value(view->receiver);
                intern_value(view->range);
                intern(view->result);
            } else if (const auto* ret = std::get_if<LirReturnInst>(&inst)) {
                intern_value(ret->value);
            } else if (const auto* discard = std::get_if<LirDiscardInst>(&inst)) {
                intern_value(discard->value);
            } else if (const auto* branch = std::get_if<LirBranchInst>(&inst)) {
                intern_value(branch->condition);
            } else if (const auto* switch_inst = std::get_if<LirSwitchInst>(&inst)) {
                intern_value(switch_inst->value);
            } else if (const auto* try_inst = std::get_if<LirTryInst>(&inst)) {
                intern_value(try_inst->value);
                intern(binding_identity(try_inst->okBindingKey, try_inst->okName));
            } else if (const auto* init = std::get_if<LirScanInitInst>(&inst)) {
                intern_value(init->iterable);
            } else if (const auto* bounds = std::get_if<LirBoundsCheckInst>(&inst)) {
                if (bounds->receiver.has_value()) {
                    intern_value(*bounds->receiver);
                }
                for (const LirValue& arg : bounds->args) {
                    intern_value(arg);
                }
            }
        }
    }
    table.sentinel = names.size();
    table.tracked.assign(table.state_size(), 0);
    table.owned.assign(table.state_size(), 0);
    std::unordered_map<std::string, bool> owned_by_type;
    for (std::size_t id = 0; id < names.size(); ++id) {
        const std::string& identity = names[id];
        bool tracked = false;
        std::string type;
        const auto found = context.definitions.find(identity);
        const bool in_definitions = found != context.definitions.end();
        if (in_definitions) {
            tracked = found->second.kind != Definition::Kind::PhiControl;
            type = found->second.normalized_type;
        }
        for (const auto& [candidate, definition] : context.binding_definitions) {
            if (candidate == identity) {
                tracked = true;
                if (!in_definitions) {
                    type = definition.normalized_type;
                }
                break;
            }
        }
        table.tracked[id] = tracked ? 1 : 0;
        if (type.empty() || is_direct_ref_type(type)) {
            continue;
        }
        const auto cached = owned_by_type.find(type);
        if (cached != owned_by_type.end()) {
            table.owned[id] = cached->second ? 1 : 0;
            continue;
        }
        const auto info = resolve_direct_type(context.program, type);
        const bool owned = info.has_value() && info->owned_drop;
        owned_by_type.emplace(type, owned);
        table.owned[id] = owned ? 1 : 0;
    }
    table.bindings_by_block.assign(context.function.blocks.size(), {});
    for (const auto& [identity, definition] : context.binding_definitions) {
        if (!definition.inline_try_binding &&
            definition.block_index < table.bindings_by_block.size()) {
            table.bindings_by_block[definition.block_index].push_back(
                table.id_of(identity));
        }
    }
    return table;
}

struct FlowChecker {
    FunctionContext& context;
    const IdentityTable& table;
    bool verify = false;

    // Type facts the transfer reads per operand, cached by the
    // operand's type spelling (which lives in the LIR program
    // for the whole validation): ref-ness and fn-ness of the
    // normalized type, and whether an object of the type is a
    // zero-size value present at allocation.
    struct TypeFacts {
        bool is_ref = false;
        bool is_fn = false;
        bool zero_size = false;
    };
    std::unordered_map<std::string_view, TypeFacts> type_facts_cache{};

    TypeFacts type_facts(std::string_view type) {
        const auto found = type_facts_cache.find(type);
        if (found != type_facts_cache.end()) {
            return found->second;
        }
        const std::string normalized = normalize_direct_type(type);
        TypeFacts facts;
        facts.is_ref = is_direct_ref_type(normalized);
        facts.is_fn = normalized.starts_with("fn(");
        const auto info = resolve_direct_type(
            context.program, strip_direct_ref(normalized));
        facts.zero_size = info.has_value() && info->size_bytes == 0;
        type_facts_cache.emplace(type, facts);
        return facts;
    }

    void require_live(StateMap& state, const std::string& identity,
                      const std::string& role) {
        if (!verify) {
            return;
        }
        const std::size_t id = table.id_of(identity);
        if (!table.tracked[id]) {
            return;
        }
        const OwnState current = state.own[id];
        if (current == OwnState::Live || current == OwnState::Unknown) {
            return;
        }
        const char* problem = current == OwnState::Uninit
            ? "is used before initialization"
            : current == OwnState::Dropped
                ? "is used after drop/move"
                : "may be uninitialized or already dropped on some path";
        reject_admission(context.where() + ": " + role + " value '" + identity +
            "' " + problem + " (ownership-state verification).");
    }

    void use_value(StateMap& state, const LirValue& value, const std::string& role) {
        require_live(state, binding_identity(value.bindingKey, value.text), role);
    }

    // Moving an owned identity into storage/choice payload transfers
    // ownership; the source is dead afterwards.
    void move_value(StateMap& state, const LirValue& value, const std::string& role) {
        const std::string identity = binding_identity(value.bindingKey, value.text);
        require_live(state, identity, role);
        const TypeFacts facts = type_facts(value.type);
        // A borrowed store (value type ref T) copies the borrow; the
        // owner stays live and is dropped by its own cleanup.
        if (facts.is_ref) {
            return;
        }
        const std::size_t id = table.id_of(identity);
        // A proven borrow/static closure copies: the source
        // stays live (see CopyableState). Every other owned value,
        // including an unproven `fn` value, moves.
        if (state.copyable[id] == CopyableState::True && facts.is_fn) {
            return;
        }
        if (table.tracked[id] && table.owned[id]) {
            state.own[id] = OwnState::Dropped;
        }
    }

    void define_live(
        StateMap& state, const std::string& identity,
        bool copyable_closure = false) {
        const std::size_t id = table.id_of(identity);
        if (table.tracked[id]) {
            state.own[id] = OwnState::Live;
            state.copyable[id] =
                copyable_closure ? CopyableState::True : CopyableState::False;
        }
    }

    bool copyable_source(StateMap& state, const LirValue& value) {
        if (!type_facts(value.type).is_fn) {
            return false;
        }
        return state.copyable[table.id_of(
                   binding_identity(value.bindingKey, value.text))] ==
            CopyableState::True;
    }

    void transfer_block(std::size_t block_index, StateMap& state) {
        const LirBlock& block = context.function.blocks[block_index];
        context.block_label = block.label;
        context.block_index = block_index;
        // Payload/scan bindings materialize at their target block start.
        for (const std::size_t id : table.bindings_by_block[block_index]) {
            state.own[id] = OwnState::Live;
            state.copyable[id] = CopyableState::False;
        }
        for (std::size_t j = 0; j < block.insts.size(); ++j) {
            context.inst_index = j;
            const LirInst& inst = block.insts[j];
            context.set_inst_span(inst);
            if (const auto* object = std::get_if<LirObjectInst>(&inst)) {
                // A zero-size object (an empty shape literal's
                // temporary) has no bytes and no field stores to
                // initialize it: its one value is present at
                // allocation, so it starts Live.
                const std::size_t id = table.id_of(
                    binding_identity(object->bindingKey, object->name));
                state.own[id] = type_facts(object->type).zero_size
                    ? OwnState::Live
                    : OwnState::Uninit;
                state.copyable[id] = CopyableState::False;
            } else if (const auto* store = std::get_if<LirStoreInst>(&inst)) {
                const bool copyable = copyable_source(state, store->value);
                move_value(state, store->value, "store");
                const std::size_t id = table.id_of(
                    binding_identity(store->targetBindingKey, store->target));
                state.own[id] = OwnState::Live;
                state.copyable[id] =
                    copyable ? CopyableState::True : CopyableState::False;
            } else if (const auto* store = std::get_if<LirStoreFieldInst>(&inst)) {
                // Field store may be partial initialization of the object.
                move_value(state, store->value, "field store");
                const std::size_t id = table.id_of(
                    binding_identity(store->object.bindingKey, store->object.text));
                state.own[id] = OwnState::Live;
                state.copyable[id] = CopyableState::False;
            } else if (const auto* store = std::get_if<LirStoreIndexInst>(&inst)) {
                use_value(state, store->object, "index store object");
                use_value(state, store->index, "index store index");
                move_value(state, store->value, "index store");
            } else if (const auto* drop = std::get_if<LirDropInst>(&inst)) {
                const std::string identity =
                    binding_identity(drop->bindingKey, drop->name);
                if (!drop->conditional) {
                    require_live(state, identity, "drop");
                }
                // A conditional drop is guarded by the hidden
                // drop flag: a value present on some paths drops,
                // an absent one does not, and afterwards the
                // binding is absent on every path.
                const std::size_t id = table.id_of(identity);
                if (table.tracked[id]) {
                    state.own[id] = OwnState::Dropped;
                    state.copyable[id] = CopyableState::False;
                }
            } else if (const auto* call = std::get_if<LirCallInst>(&inst)) {
                if (call->builtinReceiver.has_value()) {
                    use_value(state, *call->builtinReceiver, "builtin receiver");
                }
                for (const LirValue& arg : call->args) {
                    use_value(state, arg, "call argument");
                }
                if (call->result.has_value()) {
                    define_live(
                        state, *call->result,
                        call->builtinTag.has_value() &&
                            *call->builtinTag == "Closure.create");
                }
            } else if (const auto* unary = std::get_if<LirUnaryInst>(&inst)) {
                use_value(state, unary->operand, "unary operand");
                define_live(state, unary->result);
            } else if (const auto* binary = std::get_if<LirBinaryInst>(&inst)) {
                use_value(state, binary->left, "binary left operand");
                use_value(state, binary->right, "binary right operand");
                define_live(state, binary->result);
            } else if (const auto* field = std::get_if<LirFieldInst>(&inst)) {
                use_value(state, field->object, "field access object");
                define_live(state, field->result);
            } else if (const auto* index = std::get_if<LirIndexInst>(&inst)) {
                use_value(state, index->object, "index object");
                use_value(state, index->index, "index");
                define_live(state, index->result);
            } else if (const auto* make = std::get_if<LirChoiceMakeInst>(&inst)) {
                for (const LirValue& payload : make->payloads) {
                    move_value(state, payload, "choice payload");
                }
                define_live(state, make->result);
            } else if (const auto* view = std::get_if<LirStrRangeViewInst>(&inst)) {
                use_value(state, view->receiver, "Str range receiver");
                use_value(state, view->range, "Str range");
                define_live(state, view->result);
            } else if (const auto* ret = std::get_if<LirReturnInst>(&inst)) {
                use_value(state, ret->value, "return");
            } else if (const auto* discard = std::get_if<LirDiscardInst>(&inst)) {
                use_value(state, discard->value, "discard");
            } else if (const auto* branch = std::get_if<LirBranchInst>(&inst)) {
                use_value(state, branch->condition, "branch condition");
            } else if (const auto* switch_inst = std::get_if<LirSwitchInst>(&inst)) {
                use_value(state, switch_inst->value, "switch value");
            } else if (const auto* try_inst = std::get_if<LirTryInst>(&inst)) {
                use_value(state, try_inst->value, "try value");
                if (try_inst->successLabel.empty()) {
                    define_live(state, binding_identity(
                        try_inst->okBindingKey, try_inst->okName));
                }
            } else if (const auto* init = std::get_if<LirScanInitInst>(&inst)) {
                use_value(state, init->iterable, "scan iterable");
            } else if (const auto* bounds = std::get_if<LirBoundsCheckInst>(&inst)) {
                if (bounds->receiver.has_value()) {
                    use_value(state, *bounds->receiver, "bounds check receiver");
                }
                for (const LirValue& arg : bounds->args) {
                    use_value(state, arg, "bounds check argument");
                }
            }
            // Phi/goto/break/continue/defect/iter-next carry no values.
        }
    }
};

} // namespace

void validate_ownership_flow(FunctionContext& context) {
    const std::size_t block_count = context.function.blocks.size();
    const IdentityTable table = build_identity_table(context);
    const StateMap empty_state{
        std::vector<OwnState>(table.state_size(), OwnState::Unknown),
        std::vector<CopyableState>(table.state_size(), CopyableState::Absent)};
    std::vector<StateMap> in_states(block_count, empty_state);
    std::vector<StateMap> out_states(block_count, empty_state);

    // Definite assignment (ratified design decision, 2026-12-22) reaches admission
    // as CFG edges, so the join must follow the edges that can
    // actually run: a literal branch condition (`if true { x =
    // 1 }`) never takes its dead edge, and a scan over an Array
    // (always at least one element) or a provably non-empty
    // range literal reaches its exit only after a body
    // iteration, i.e. with the back-edge state, not the
    // zero-iteration header state. Reachability/dominators and
    // the builder keep every edge; only this join prunes.
    std::unordered_map<std::string, std::size_t> block_index;
    for (std::size_t i = 0; i < block_count; ++i) {
        block_index.emplace(context.function.blocks[i].label, i);
    }
    std::unordered_map<std::string, bool> literal_temps;
    for (const LirBlock& block : context.function.blocks) {
        for (const LirInst& inst : block.insts) {
            if (const auto* unary = std::get_if<LirUnaryInst>(&inst)) {
                if (unary->op == "not" &&
                    (unary->operand.text == "true" ||
                     unary->operand.text == "false")) {
                    literal_temps[unary->result] =
                        unary->operand.text == "false";
                }
            }
        }
    }
    const auto literal_condition =
        [&](const LirValue& condition) -> std::optional<bool> {
        if (condition.text == "true") return true;
        if (condition.text == "false") return false;
        const auto found = literal_temps.find(condition.text);
        if (found != literal_temps.end()) return found->second;
        return std::nullopt;
    };
    // For each scan-over-Array header block, the exit block whose
    // in-state comes from the header's back edges instead.
    std::unordered_map<std::size_t, std::size_t> scan_exit_of_header;
    std::unordered_map<std::size_t, std::size_t> scan_init_block_of_header;
    for (std::size_t i = 0; i < block_count; ++i) {
        for (const LirInst& inst : context.function.blocks[i].insts) {
            if (const auto* iter = std::get_if<LirIterNextInst>(&inst)) {
                std::string type = iter->iterable.type;
                if (type.starts_with("ref mut ")) type = type.substr(8);
                if (type.starts_with("ref ")) type = type.substr(5);
                if (iter->mustEnter || type.starts_with("Array[")) {
                    const auto exit_found = block_index.find(iter->exitLabel);
                    if (exit_found != block_index.end()) {
                        scan_exit_of_header[i] = exit_found->second;
                    }
                }
            }
        }
    }
    // The scan-init block is the header predecessor that is not
    // a back edge; every other predecessor completed an
    // iteration. Identify it as the predecessor holding the
    // matching scan_init (same item binding key as iter_next).
    // Indexed by item binding key once (last matching block in
    // program order wins, as the nested search it replaces did)
    // instead of rescanning every instruction per header.
    std::unordered_map<std::string, std::size_t> scan_init_block_by_key;
    for (std::size_t i = 0; i < block_count; ++i) {
        for (const LirInst& inst : context.function.blocks[i].insts) {
            if (const auto* init = std::get_if<LirScanInitInst>(&inst)) {
                if (!init->itemBindingKey.empty()) {
                    scan_init_block_by_key[init->itemBindingKey] = i;
                }
            }
        }
    }
    for (const auto& [header, exit_block] : scan_exit_of_header) {
        (void)exit_block;
        std::string item_key;
        for (const LirInst& inst : context.function.blocks[header].insts) {
            if (const auto* iter = std::get_if<LirIterNextInst>(&inst)) {
                item_key = iter->itemBindingKey;
            }
        }
        if (!item_key.empty()) {
            const auto found = scan_init_block_by_key.find(item_key);
            if (found != scan_init_block_by_key.end()) {
                scan_init_block_of_header[header] = found->second;
            }
        }
    }
    const auto edge_is_live = [&](std::size_t from,
                                  std::size_t successor) -> bool {
        const LirBlock& block = context.function.blocks[from];
        if (!block.insts.empty()) {
            if (const auto* branch =
                    std::get_if<LirBranchInst>(&block.insts.back())) {
                if (const auto literal = literal_condition(branch->condition)) {
                    const std::string& taken =
                        *literal ? branch->trueLabel : branch->falseLabel;
                    const auto found = block_index.find(taken);
                    return found != block_index.end() &&
                        found->second == successor;
                }
            }
        }
        return true;
    };
    // Live successors and scan back-edge predecessors, computed
    // once: the fixpoint below reuses them every pass instead
    // of re-deriving edge liveness and rescanning every block
    // for header predecessors on each header visit. Order and
    // duplicates match the per-pass derivation exactly.
    std::vector<std::vector<std::size_t>> live_successors(block_count);
    for (std::size_t i = 0; i < block_count; ++i) {
        for (const std::size_t successor : context.successor_edges[i]) {
            if (edge_is_live(i, successor)) {
                live_successors[i].push_back(successor);
            }
        }
    }
    std::vector<std::vector<std::size_t>> back_edge_preds(block_count);
    // Headers whose scan-exit join must rerun when a back-edge
    // predecessor's out-state changes, even if the header's own
    // in-state did not (the exit join reads predecessor
    // out-states directly, bypassing the header).
    std::vector<std::vector<std::size_t>> exit_join_headers_of_pred(block_count);
    for (const auto& [header, exit_block] : scan_exit_of_header) {
        (void)exit_block;
        const auto init_found = scan_init_block_of_header.find(header);
        for (std::size_t pred = 0; pred < block_count; ++pred) {
            if (init_found != scan_init_block_of_header.end() &&
                pred == init_found->second) {
                continue;
            }
            const auto& edges = context.successor_edges[pred];
            if (std::find(edges.begin(), edges.end(), header) == edges.end()) {
                continue;
            }
            back_edge_preds[header].push_back(pred);
            exit_join_headers_of_pred[pred].push_back(header);
        }
    }
    for (const auto& [identity, definition] : context.definitions) {
        if (definition.kind == Definition::Kind::Param) {
            const std::size_t id = table.id_of(identity);
            in_states[0].own[id] = OwnState::Live;
            in_states[0].copyable[id] = CopyableState::False;
        }
    }
    FlowChecker checker{context, table, false};
    // Fixpoint in the same pass order as the full-pass form:
    // blocks are visited in index order, pass after pass, and a
    // join into a later block is seen later in the same pass
    // while a join into an earlier block waits for the next
    // pass. The only difference is that a block whose inputs
    // have not changed since it was last processed is skipped:
    // its transfer would reproduce the same out-state and its
    // joins would re-join the same out-state into successor
    // in-states that have only grown since (join is monotone
    // and idempotent per identity), so skipping it cannot
    // change any state. A block's inputs are its in-state plus,
    // for a scan header, the back-edge predecessor out-states
    // its exit join reads; both mark the block dirty when they
    // change. The state trajectory and the final in-states the
    // verify pass judges are therefore identical to the
    // full-pass form, without re-transferring every block on
    // every one of the depth+1 passes nested scans need.
    std::vector<char> dirty(block_count, 0);
    for (std::size_t i = 0; i < block_count; ++i) {
        dirty[i] = context.reachable_blocks[i] ? 1 : 0;
    }
    bool any_dirty = true;
    while (any_dirty) {
        any_dirty = false;
        for (std::size_t i = 0; i < block_count; ++i) {
            if (!context.reachable_blocks[i] || !dirty[i]) {
                continue;
            }
            dirty[i] = 0;
            StateMap state = in_states[i];
            checker.transfer_block(i, state);
            if (state != out_states[i]) {
                out_states[i] = state;
                for (const std::size_t header : exit_join_headers_of_pred[i]) {
                    dirty[header] = 1;
                }
            }
            for (const std::size_t successor : live_successors[i]) {
                const auto scan_exit = scan_exit_of_header.find(i);
                if (scan_exit != scan_exit_of_header.end() &&
                    scan_exit->second == successor) {
                    // Exit after at least one iteration: join the
                    // back-edge out-states (every header
                    // predecessor except the scan-init block),
                    // never the zero-iteration header state.
                    for (const std::size_t pred : back_edge_preds[i]) {
                        if (join_into(in_states[successor], out_states[pred])) {
                            dirty[successor] = 1;
                        }
                    }
                    continue;
                }
                if (join_into(in_states[successor], out_states[i])) {
                    dirty[successor] = 1;
                }
            }
        }
        any_dirty = std::any_of(dirty.begin(), dirty.end(),
                                [](char flag) { return flag != 0; });
    }
    checker.verify = true;
    for (std::size_t i = 0; i < block_count; ++i) {
        if (!context.reachable_blocks[i]) {
            continue;
        }
        StateMap state = in_states[i];
        checker.transfer_block(i, state);
    }
}

} // namespace admission_detail

} // namespace claw::codegen::direct
