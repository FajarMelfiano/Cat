# Final Arena — normative contract for `Arena[T]` / `Id[T]`

Status: semantics **decided** (ledger label `[diputuskan]`) in [`docs/design/prd/PRD.md`](../../docs/design/prd/PRD.md)
section 21; compiler acceptance per slice S1–S2 there. This document is
its normative contract, and the final surface below is what is implemented
today (the old experimental heap profile — untyped `Arena`, `alloc`
returning `ref T` — has been deleted).
Fixtures: [`compiler/claw_tests/semantic/fixtures/arena_final/`](../../compiler/claw_tests/semantic/fixtures/arena_final/README.md).

## 1. Types

- `Arena[T]` is a built-in generic type with exactly one payload type
  parameter `T`. `Arena` without `[T]`, `Arena[T, U]`, and a user declaration
  named `Arena` or `Id` are semantic errors.
- `Id[T]` is a built-in generic handle type over one payload
  `T` in one arena. `Id` without `[T]` is a semantic error.
- `Arena[T]` is an owned value: it may be moved, stored in a `shape` field,
  returned from a function; it must not be copied and must not be discarded
  as a statement. It drops its payloads when dropped (section 5).
- `Id[T]` is a plain value: freely copied, stored in a
  `shape`/`choice`/tuple field, in `Array[Id[T], N]`, `Vec[Id[T]]` and
  `Span[Id[T]]` (literals, index read/write, `scan`, buffer move and drop
  follow the existing collection contracts), wrapped in `Maybe[Id[T]]` and
  `Result[Id[T], E]`, passed and returned freely. Copying an `Id`
  does not copy the payload and extends no lifetime.
- `Id[T]` is opaque: no literal, constructor, field access, conversion
  to/from integer or pointer, arithmetic, ordering comparison, or
  printing. The only valid operators are `==` and `!=`, comparing
  handle identity (owner arena tag, generation, slot); two `Id`s from
  different arenas are never equal, and an `Id` from before `reset` is never
  equal to one after it even if the slot is the same.
- `Send`/`Sync` are derived automatically and never written manually
  (PRD section 22 item 3, superseding the old statement here): `Id[T]`
  is `Send` and `Sync` unconditionally; `Arena[T]` and `Pool[T, N]`
  are `Send` if `T: Send` and `Sync` if `T: Sync`. The threading runtime
  follows the post-v1 roadmap, so no thread executes this rule today.

## 2. Payload

- `T` must be an owned type with no borrow content, recursively: scalars, `Char`,
  `Bool`, floats, `shape`/`choice`/tuple/`Array` over valid payloads,
  `String`, `Anchor[...]`, collections over valid payloads, `Id[...]` (including
  `Id[T]` itself, for self-referential and cyclic structures),
  nested `Arena[...]`, and `Unit`/other zero-size types (one-byte dummy
  slot; `Arena[Unit]`/`Pool[Unit, N]` native exact in debug and
  `--release`, fixtures `revise_unit_collections.cat` and
  `revise_pool_unit_payload.cat`).
- A `T` containing `ref`, `ref mut`, `Span`, or `Str` is rejected
  semantically, with a diagnostic naming the payload and
  suggesting `Id[...]` for links between payloads or an owned type
  (`String` for text). An `fn(...)` function-type payload is valid for
  owned/non-capturing closures (native exact, fixture
  `revise_closure_collection_native.cat`); borrow captures follow the
  ordinary closure escape rules. The borrowed-field rule on ordinary `shape`s
  does not change; `Id[...]` is not a borrowed field.
- A scalar literal as an `alloc`/`try_alloc` argument follows the same inference
  as `Anchor.new` (integer `Int32` with range check,
  float `Float64`) only if `T` is that type; otherwise the argument
  type must be exactly `T`, with no silent conversion.

## 3. Operations

| Operation | Receiver | Signature | Failure |
| --- | --- | --- | --- |
| Construction | — | `Arena[T].new() -> Arena[T]` | OOM: abort |
| Allocation | `ref mut Arena[T]` | `alloc(value: T) -> Id[T]` | OOM: abort |
| Fallible allocation | `ref mut Arena[T]` | `try_alloc(value: T) -> Maybe[Id[T]]` | `None` if allocation fails |
| Read | `ref Arena[T]` | `get(id: Id[T]) -> ref T` | Invalid `Id`: section 4 |
| Fallible read | `ref Arena[T]` | `try_get(id: Id[T]) -> Result[ref T, ArenaError]` | `Fail(ArenaError)` |
| Fallible write | `ref mut Arena[T]` | `try_get_mut(id: Id[T]) -> Result[ref mut T, ArenaError]` | `Fail(ArenaError)` |
| Write | `ref mut Arena[T]` | `get_mut(id: Id[T]) -> ref mut T` | Invalid `Id`: section 4 |
| Reset | `ref mut Arena[T]` | `reset()` statement | — |
| Size | `ref Arena[T]` | `len() -> USize` | — |

- `get`/`get_mut` return a direct borrow — `ref T` / `ref mut T` —
  not `Maybe[ref T]` / `Maybe[ref mut T]`. There is no `Some`/`None` to
  unwrap to read or write a payload; `Maybe` on this surface
  is only the `try_alloc` result (and a user-chosen `Maybe[Id[T]]` for
  an optional link).
- The receiver of `alloc`/`try_alloc`/`get`/`get_mut`/`reset`/`len` must be a named
  binding or field, not a temporary: `Arena[Node].new().alloc(node)` is
  rejected. `alloc`/`try_alloc`/`get_mut`/`reset` require a mutable arena
  (`var` or `ref mut`); calling them on a `val` is an error
  hinting to change `val` to `var` or pass `ref mut`.
- `alloc`/`try_alloc` move `value` into the arena; the user no longer
  owns that value. `alloc` aborts when memory runs out (OOM).
  `try_alloc` returns `Some(id)` on success and `None` if
  allocation fails; on `None`, the already-moved `value` is dropped
  exactly once, neither leaked nor returned to the user. The
  `try_alloc` result is a must-use `Maybe`: discarding it as a statement
  is the same must-use error as any other `Maybe`.
- A payload address is stable while the payload lives, but the address is not part of the
  surface: there is no way to observe it other than the borrow from
  `get`/`get_mut`.
- `reset()` is a statement, not a value; using it as a value
  is an error. `reset` keeps capacity for the next
  allocation, drops live payloads (section 5), raises the generation, and
  makes `len()` 0.
- There are no other operations: indexing `arena[id]`, per-element
  `remove`/`free`, `scan` over an arena, and user methods on `Arena[T]`/`Id[T]` are
  rejected. Iteration is over the user's own `Id[T]` collection.

## 4. `Id` validity: a precondition, not `None`

`try_get(id)`/`try_get_mut(id)` never panic: both check
generation and arena tag in debug and release alike and return
`Fail(ArenaError)` with the failure cause (`StaleId`, `ForeignId`, or
`OutOfBounds`) if the `Id` is invalid, or `Ok(borrow)` if valid. An `Id`
always carries index + generation; the arena stores a generation counter
that rises at `reset`. `ArenaError` is a built-in must-use error type
through `Result`.

`ArenaError` is a built-in payload-less `choice` with exactly three cases
— `StaleId`, `ForeignId`, `OutOfBounds` — and the only way to
discriminate the failure cause is an ordinary `pick`, directly on an
`ArenaError` value or as a nested pattern inside `Fail(...)`. There are no
special methods, fields, or comparisons:

```cat
pick arena.try_get(id) {
    Ok(node) { println(node.value) }
    Fail(error) {
        pick error {
            StaleId { println("stale") }
            ForeignId { println("foreign") }
            OutOfBounds { println("out of bounds") }
        }
    }
}
```

A `pick` over `ArenaError` must be exhaustive like any other `choice`: a
missing case is named in the diagnostic. An `ArenaError` value is an ordinary plain
value — it may be stored, copied, passed to a function with an
`ArenaError` parameter, and `pick`ed there; its cases may also be constructed
with an expected type (`val e: ArenaError = StaleId`), just like
`None` in `Maybe`. The name `ArenaError` must not be redeclared.

The `try_get`/`try_get_mut` check order is arena tag, then
generation, then slot bounds. Consequently `OutOfBounds` cannot be
produced through the safe surface: an `Id` whose tag and generation
match was certainly issued by this arena since the last `reset`, so its slot is
in bounds; after `reset` the generation changes so the cause is
`StaleId`. The `OutOfBounds` case still exists so an exhaustive `pick` names
every contractually possible cause, and the bounds check still
runs in every profile.

`get(id)`/`get_mut(id)` require `id` to have been issued by this receiving
arena itself since its last `reset`. Using a stale `Id`
(issued before the last `reset`) or another arena's `Id` is a logic bug in the
user program. It does not produce `None`, and it never
becomes an unsafe memory access:

- **Debug:** `get`/`get_mut` check the arena tag and generation of `id`
  (besides slot bounds) and **panic** on a mismatch, with an English
  message (section 6). An arena tag is never reused
  by another arena while the process lives, so this check has no
  ABA problem.
- **Release:** the tag and generation checks are removed; what remains is
  only a slot **bounds check** against the receiving arena's `len()`. If the slot
  is out of bounds, panic. If the slot is in bounds — for example a stale `Id`'s slot
  has been refilled with a new payload after `reset`, or another arena's `Id` slot
  happens to exist in the receiving arena — the returned borrow
  points at the live payload now occupying that slot in the receiving arena.
  That is a logically wrong result, but still a valid borrow of a
  live payload: not dangling, not use-after-free, not undefined
  behavior. A correct program never depends on it; a debug
  build is the tool for finding it.
- Bounds-check consequence: a stale `Id` used right after
  `reset`, before its slot is refilled, panics in release too because
  `len()` is already 0.

An `Id[T]` whose `T` does not match the receiving arena is a compile
error, not a panic and not `None`. An `Id` itself cannot be used
without a receiving arena, so there is no path to using an `Id` from an arena that
has been dropped: `get`/`get_mut` always borrow a still-live arena.

## 5. Borrows and drop

- A `ref T` from `get` borrows the receiving arena for reading; a `ref mut T`
  from `get_mut` borrows it exclusively. While any borrow is live,
  `alloc`, `try_alloc`, `reset`, and `get_mut` on the same arena are
  rejected by the compiler; while a `get_mut` borrow is live, `get` is also rejected.
  Read borrows from `get` may be live together. This rule
  is the existing borrow checker over the receiver, not a special arena
  rule, and its diagnostics do not mention lifetimes. The right pattern:
  keep the `Id`, finish using the borrow, then fetch again through
  `get`/`get_mut` if needed.
- `Id[T]` itself is not a borrow: storing an `Id` does not block `reset`,
  `alloc`, `try_alloc`, moving the arena, or dropping the arena. Moving an arena does not
  invalidate already-issued `Id`s; an `Id` stays valid against the
  same arena at its new owner.
- `reset` and dropping an arena drop every live payload exactly once,
  in reverse allocation order. A payload containing an `Id`
  (including a self-referential cycle) is not dropped through that `Id`. Dropping a
  payload must not borrow the arena being reset/dropped; compiler-generated
  drop does not.
- Drop is recursive: a payload containing an arena of its own type
  (`shape Node { text: String, children: Arena[Node] }`) is dropped exactly
  once at every level,
  reverse order per arena, at `reset` and at dropping the outermost arena alike.
  `Arena` and `Anchor` are the two heap indirections where an owned type can
  cycle; their drop glue is an outlined function per payload type, so
  recursion crosses a call boundary, not inline expansion. An `Anchor`
  payload containing another `Anchor` (including through a `shape`) stays
  rejected by name semantically; that boundary does not change with this slice.
- After `reset`, old payloads cannot be reached through any valid
  path: old borrows are already rejected by the compiler, and old `Id`s violate the
  section 4 precondition.

## 6. Diagnostics and panic messages (English)

Every compile rejection carries a source span and a local repair
hint, in user-program terms, with no lifetime terminology. Diagnostics
and runtime panic messages are in English. Intended forms (exact wording
belongs to the compiler, content must be equivalent):

```text
error: `Arena` needs a payload type, for example `Arena[Node]`
error: `alloc` needs `Node`, but got `Int32`
error: this arena's `get` needs `Id[Node]`, but got `Id[Edge]`
error: arena payloads must be owned and cannot borrow (`Str`); use
       `String` for owned text or `Id[...]` to link payloads
error: `Id[Node]` cannot be constructed directly; handles only come
       from `arena.alloc(...)` or `arena.try_alloc(...)`
error: `alloc` needs a mutable arena (`var` or `ref mut`), not `val`
error: `arena` is changed by `reset()` while the borrow from `get` is
       still in use
       the right way: finish using that borrow before `reset()`, or
       keep the `Id` and call `get` again afterwards
error: the `Maybe` from `try_alloc` must be used; handle `None` for
       allocation failure
```

Runtime panic messages (debug for tag/generation, every profile for
bounds):

```text
panic: arena id belongs to a different arena
panic: arena id is stale: it was issued before the last `reset()`
panic: arena id is out of bounds for this arena
```

## 7. Staging and non-goals

- Slices S1 (plain payload) and S2 (owned payload + drop) are defined
  in PRD section 21 item 9.
- `Pool[T, N]` is **decided** (PRD section 22 item 14, Arena revision
  2026-12-19), no longer reserved for v1.x: inline storage of
  `N` slots with no heap, `N` a compile-time constant, an API
  identical to `Arena[T]` (`alloc`, `try_alloc`, `get`, `get_mut`,
  `try_get`, `try_get_mut`, `reset`), a full pool is OOM semantics
  (`alloc` aborts, `try_alloc` returns `Maybe[Id[T]]`), no
  per-slot `free`, and a fixed address through `static`. Its native inline
  lowering has been **implemented** since 2026-12-21 (G2-POOL-NATIVE),
  and a no-drop-payload `static` Pool with `take()` since the
  ratified design decision of 2026-12-21 (G2-STATIC-TAKE). There is no mixed-type
  arena/pool, and a ref stored inside an arena/pool
  stays rejected as a design decision, not a deferral. `try_get_mut` exists
  (affirmed in the design decision of 2026-12-19 19:13 WIB) mirroring `try_get`:
  never panics, `Result[ref mut T, ArenaError]`, generation+tag check in every mode; `get_mut` panics on a stale id in debug
  because the caller guarantees a valid id.
- `Pool[T, N]` (author's Arena revision, 2026-12-19) is a second profile
  with an identical API: `alloc`, `try_alloc`, `get`, `get_mut`,
  `try_get`, `try_get_mut`, `reset`, `len`. Its storage is inline
  `N` slots (a positive compile-time constant, part of the type)
  with no heap; a full pool is treated like OOM (`alloc` aborts,
  `try_alloc` returns `None`). There is no per-slot `free`, no
  mixed-type arena (a mixed-type need is met by several
  `Arena[T]`/`Pool[T, N]`). An unknown associated
  name on Arena is a generic constructor error tutoring
  `Arena[T].new()`. The borrow rules, owned payload, `Id[T]`
  index+generation+tag, `ArenaError`, reverse-order drop at
  `reset`/drop, and `get`/`get_mut` semantics (debug panic on a stale/foreign
  id, release bounds check) plus `try_get`/`try_get_mut`
  (never panic, generation+tag check in every profile) are exactly the same
  as `Arena[T]`. Because the slots are inline, a layout cycle through
  `Pool[T, N]` (e.g. `shape Node { children: Pool[Node, 2] }`) has no
  finite size and is rejected semantically; heap `Arena[T]` is an
  indirection and stays valid for recursion. A fixed address through `static`
  is part of the revision contract and accepted by the compiler in the form of
  `take()` (ratified design decision 2026-12-21): `static pool: Pool[Node, 64]
  = Pool[Node, 64].new()` only if payload `T` needs no drop
  (drop need follows `T`; `Pool[String, N]` is rejected because
  a static is never dropped), exclusive access only through
  `var taken = pool.take()` — the general rule for a static whose type has a
  mutating method, one atomic flag per static, a second `take()` panics in
  every mode, afterwards an ordinary pool with no extra cost; direct
  use of a static pool is rejected by name.
- Pool implementation status: **native inline** on the default backend
  since 2026-12-21 (G2-POOL-NATIVE). Parser, sema (type, capacity,
  payload, borrow, must-use), HIR, MIR and LIR (builtin `Pool.*` tags
  separate from `Arena.*`) track it; the inline representation is a
  `{tag, generation, len}` header then `N` payload slots inside the
  owner value (frontend layout), not silently heap-allocated
  like `Arena[T]`. A full `alloc` aborts with a fatal diagnostic,
  a full `try_alloc` is `None` with the moved owned payload
  dropped exactly once, `get`/`get_mut` debug-panic on a stale/foreign id
  and bounds-check in release, `try_get`/`try_get_mut` do not panic
  with a generation+tag check in every mode, `reset`/drop drop owned payloads
  exactly once in reverse order, tags unique across Arena/Pool.
  A `Unit`/zero-size payload is valid native exact with the same boundary
  as `Arena[Unit]` (one-byte dummy slot), not remaining
  work. Fixture:
  `compiler/claw_tests/codegen/native/fixtures/revise_pool_native.cat` plus
  companion panic/rejection fixtures.
- Non-goals: a heterogeneous arena without `choice`, per-element deletion,
  a user-forgeable generational `Id`, `raw` access to slots,
  and any layout/ABI guarantee for `Id[T]` or `Arena[T]`.
