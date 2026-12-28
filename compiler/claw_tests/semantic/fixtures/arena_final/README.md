# Final Arena fixtures (`Arena[T]` / `Id[T]`)

Contract: [`spec/memory_model/arena.md`](../../../../../spec/memory_model/arena.md);
decision: PRD section 21. The fixtures in this folder are registered in `compiler/claw_tests/semantic/run_frontend_tests.sh`
as final-Arena frontend positive/negative checks; a negative fixture must
match on its diagnostic content, not merely fail. The runtime output below
is the backend expectation. Diagnostics and panic messages are in English.

The contract these fixtures prove: `alloc` (`ref mut` receiver, abort on
OOM) → `Id[T]`; `try_alloc` → `Maybe[Id[T]]`; `get` → `ref T` and
`get_mut` → `ref mut T` directly, **not** `Maybe`; `try_get` →
`Result[ref T, ArenaError]` and `try_get_mut` →
`Result[ref mut T, ArenaError]`, which never panic (`Fail(ArenaError)`
for a stale/foreign id, generation+tag check in every profile); the failure
cause is discriminated with `pick` over `ArenaError` (`StaleId`/`ForeignId`/
`OutOfBounds`, exhaustive; `OutOfBounds` is unreachable from the safe surface);
`reset` (`ref mut` receiver) drops owned payloads in reverse order, including
a recursive `Arena[Node]` payload exactly once per level (a nested `Anchor`
payload stays rejected by name in sema);
`Id[T]` stored in `Array[Id[T], N]`/`Vec[Id[T]]`/`Span[Id[T]]`;
a self-referential payload
through `Id[T]`; a stale/foreign `Id` is a logic bug — debug generation+tag
panic, release bounds check only, never `None`, never
memory-unsafe. `Pool[T, N]` (2026-12-19 revision) has the identical API
including `try_get_mut`, a positive compile-time capacity, full = OOM, no
per-slot `free`; this slice is frontend only
(parser/sema/HIR/MIR/LIR), inline lowering rejected by name at
admission.

## Positive (must pass `claw check`, exact output when run)

| Fixture | Slice | Proves | Output |
| --- | --- | --- | --- |
| `revise_arena_final_basic.cat` | S1 | `alloc` → `Id[T]`, `get` → `ref T` directly, `len`, `Id` `==`/`!=` | `2`, `100`, `200`, `different` |
| `revise_arena_final_graph.cat` | S1 | Self-reference `Maybe[Id[Node]]`, a cycle through direct `get_mut`, `Id` traversal | `1`, `2` |
| `revise_arena_final_try_alloc.cat` | S1 | `try_alloc` → `Some(id)`, then direct `get` | `42`, `1` |
| `revise_arena_final_reset_stale.cat` | S1 | `reset` → `len` 0, slot refilled, old `Id` `!=` new `Id` (different generation) | `0`, `2`, `different` |
| `revise_arena_final_wrong_arena.cat` | S1 | Each arena reads its own `Id`, `Id`s across arenas `!=` | `7`, `9`, `different` |
| `revise_arena_final_owned_payload.cat` | S2 | Owned `String` payload, drop at `reset`, reallocation read directly | `3`, `0`, `4` |
| `revise_arena_final_try_get.cat` | S1 | `try_get` Ok, `try_get_mut` mutation, stale id after `reset` → `Fail(ArenaError)` | `10`, `11`, `stale`, `0` |
| `revise_arena_final_try_get_foreign.cat` | S1 | `try_get` of another arena's id → `Fail(ArenaError)`, own id Ok | `foreign`, `9` |
| `revise_arena_final_error_cases.cat` | S1 | `pick` over `ArenaError` + `Fail(StaleId)`/`Fail(ForeignId)` patterns, value forwarded to a function, foreign `try_get_mut` | `10`, `2`, `foreign-mut`, `stale`, `1`, `30` |
| `revise_arena_final_recursive_drop.cat` | S2 | `Node { String, Arena[Node] }` payload nested 3 levels, `reset` then reallocation; the native sanitizer proves exactly-once | `grandchild`, `first`, `second`, `parent`, `sibling`, `2`, `0`, `fresh` |
| `revise_arena_final_id_collections.cat` | S1 | `Array[Id[Node], 2]`/`Vec[Id[Node]]`/`Span[Id[Node]]`: literals (annotated+inferred), index read/write, `scan` (+indexed), `span()`, `shape` field, move into a function, empty `vec[]` | `10`, `30`, `same`, `0`, `10`, `1`, `30`, `40`, `30`, `3`, `30`, `30`, `30`, `20`, `30`, `3`, `20`, `30`, `20`, `30`, `0`, `true`, `2`, `30`, `30`, `10` |

## Debug-panic runtime (passes `claw check`; panic only in debug)

These fixtures deliberately use an invalid `Id`. It is not a compile
rejection and not `None`: debug must panic with the English message below,
release only bounds-checks (an in-bounds slot reads the payload now in
that slot — a wrong logic result that must not be relied on, so release
output is not asserted).

| Fixture | Slice | Intended debug panic |
| --- | --- | --- |
| `revise_arena_final_stale_debug_panic.cat` | S1 | `panic: arena id is invalid for this arena: it is stale (issued before the last \`reset()\`), belongs to a different arena, or is out of bounds; use \`try_get\` or \`try_get_mut\` to handle an invalid id` (the same combined message is printed by the release bounds check) |
| `revise_arena_final_foreign_debug_panic.cat` | S1 | `panic: arena id belongs to a different arena` |

## Negative (must be rejected, equivalent diagnostic content, English)

| Fixture | Intended rejection |
| --- | --- |
| `revise_bad_arena_final_untyped.cat` | ``error: `Arena` needs a payload type, for example `Arena[Node]` `` |
| `revise_bad_arena_final_alloc_type.cat` | ``error: `alloc` needs `Node`, but got `Int32` `` |
| `revise_bad_arena_final_get_type.cat` | ``error: this arena's `get` needs `Id[Node]`, but got `Id[Edge]` `` |
| `revise_bad_arena_final_borrowed_payload.cat` | ``error: arena payloads must be owned and cannot borrow (`Str`); use `String` for owned text or `Id[...]` to link payloads`` |
| `revise_bad_arena_final_id_construct.cat` | ``error: `Id[Node]` cannot be constructed directly; handles only come from `arena.alloc(...)` or `arena.try_alloc(...)` `` |
| `revise_bad_arena_final_reset_borrowed.cat` | ``error: `arena` is changed by `reset()` while the borrow from `get` is still in use``, plus the right way |
| `revise_bad_arena_final_discard_try_alloc.cat` | ``error: the `Maybe` from `try_alloc` must be used; handle `None` for allocation failure`` |
| `revise_bad_arena_final_immutable_alloc.cat` | ``error: `alloc` needs a mutable arena (`var` or `ref mut`), not `val` `` |
| `revise_bad_arena_final_discard_try_get.cat` | ``error: the `Result` from `try_get` must be used; handle `Fail(ArenaError)` `` |
| `revise_bad_arena_final_try_get_borrowed.cat` | Borrow checker: `reset` while the Ok `try_get` borrow is live |
| `revise_bad_arena_final_try_get_mut_borrowed.cat` | Borrow checker: `alloc` while the `try_get_mut` result is live |
| `revise_bad_arena_final_get_mut_borrowed.cat` | Borrow checker: `get_mut` while the `get` borrow is live |
| `revise_bad_arena_final_alloc_borrowed.cat` | Borrow checker: `alloc` while the `get` borrow is live |
| `revise_bad_arena_final_unknown_constructor.cat` | ``error: `Arena[Node]` has no constructor `Arena[Node].frobnicate(...)` `` + hint `Arena[T].new()` |
| `revise_bad_arena_final_unknown_method.cat` | ``error[CAT0103]: Type 'Arena' does not provide method 'frobnicate'`` (generic unknown method) |
| `revise_pool_basic.cat` / `revise_pool_field_param.cat` | Pool positive end-to-end: frontend (check/HIR/MIR/LIR) and default-backend native inline lowering; exact output pinned by the native runner |
| `revise_bad_pool_zero_capacity.cat` | ``error: Pool capacity must be a positive integer literal`` |
| `revise_bad_pool_missing_capacity.cat` | ``error: `Pool` needs a payload type and a compile-time capacity`` |
| `revise_bad_pool_borrowed_payload.cat` | ``error: arena payloads must be owned and cannot borrow`` |
| `revise_bad_pool_alloc_borrowed.cat` | Borrow checker: `alloc` while the `get` borrow is live |
| `revise_bad_pool_immutable_alloc.cat` | ``error: `alloc` needs a mutable pool (`var` or `ref mut`), not `val` `` |
| `revise_bad_pool_free.cat` | ``error[CAT0103]: Type 'Pool' does not provide method 'free'`` |
| `revise_bad_pool_layout_cycle.cat` | ``error: Owned type layout cycle requires indirection`` (inline slot) |
| `revise_bad_arena_final_id_order.cat` | ``error: `Id[Node]` handles support `==` and `!=` only`` |
| `revise_bad_arena_final_index.cat` | ``error: indexing `arena[id]` is not supported; read the payload with `arena.get(id)` `` |
| `revise_bad_arena_final_id_name.cat` | ``error: 'Id' is a built-in type name and cannot be redeclared`` |
| `revise_bad_arena_final_error_non_exhaustive.cat` | ``error: Non-exhaustive pick for choice type 'ArenaError'. Missing case: `OutOfBounds` `` |
| `revise_bad_arena_final_error_unknown_case.cat` | ``error: Unknown choice variant 'Stale' for type 'ArenaError'`` |
| `revise_bad_arena_final_error_redeclare.cat` | ``error: 'ArenaError' is a built-in type name and cannot be redeclared`` |
| `revise_bad_arena_final_id_vec_mismatch.cat` | ``error: Vec literal elements must have one matching element type; expected Id[Node], got Id[Edge]`` |

No diagnostic above may mention lifetimes
(`spec/ownership/`). The old heap fixtures (`revise_arena.cat`,
`revise_arena_heap.cat`, `arena_rejected/`) are a deleted old surface;
their check registration in the frontend runner is replaced by these
fixtures, and their codegen files await a backend update.
