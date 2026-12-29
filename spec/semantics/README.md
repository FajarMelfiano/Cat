# spec/semantics — normative semantics of the final decisions

This document is the normative semantic contract for the author's 13 final
decisions (2026-12-19), the Arena/`Pool[T, N]` revision including point 14
`static` + `take()` (2026-12-21), and the `Set`/`Map`/`Queue` decision
(2026-12-24, point 15 below), as decided in
[`docs/design/prd/PRD.md`](../../docs/design/prd/PRD.md)
[section 21](../../docs/design/prd/PRD.md#21-final-arena-arenat-and-idt) and
[section 22](../../docs/design/prd/PRD.md#22-final-decisions-of-19-december-2026-13-decisions-and-the-arena-revision).
The rules below are written in actual Cat syntax (`val`/`var`,
`ref`/`ref mut`, `pick`, `Maybe[T]`/`Result[T, E]`); other-language-style
examples in the source decision documents are illustrations and not normative.

Authority: the PRD wins for decided design. Today's implementation state
is referenced from the G2 ledger
[`docs/design/FEATURE-STATUS.md`](../../docs/design/FEATURE-STATUS.md) and
[`docs/compiler/STATUS.md`](../../docs/compiler/STATUS.md); the implemented
and tested surface is also summarised in
[`SPEC.md`](../../spec/SPEC.md). This document raises no G2 label:
the per-point labels below copy the ledger atom labels, and where only a slice
is accepted by the compiler, that slice is named and the rest of the point stays
**[diputuskan]** or staged by name. Decided does not mean
implemented, and compiler-accepted for one slice does not mean
the point is finished.

Related contracts: ownership in
[`spec/ownership/`](../ownership/README.md), the detailed
`Arena[T]`/`Id[T]`/`Pool[T, N]` contract in
[`spec/memory_model/arena.md`](../memory_model/arena.md). Syntax and ABI
remain staged markers in `spec/syntax/` and `spec/abi/`; this document does not
change either.

## Per-point status summary

| Point | Decision | Ledger atom label | Accepted slice / remainder |
| --- | --- | --- | --- |
| 1 | Generic functions + `with` | `G2-PRD-22-GENERIC-FN`, `G2-MONOMORPH-SCALAR-NATIVE`, `G2-MONOMORPH-METHOD-OWNED-NATIVE` [diterima compiler] | Full frontend; native monomorphization slices 1-2 (free fn and generic methods, concrete type arguments including owned/aggregate/text, builtin bounds and user contracts) execute; closures naming a type parameter are instantiated per concrete argument |
| 2 | Generic `implements` + orphan | `G2-PRD-22-GENERIC-IMPLEMENTS` [diterima compiler] | Frontend + native lowering of generic methods on concrete arguments/receivers (monomorphization slice 2) |
| 3 | `Show`/`Default`/`Send`/`Sync` | `G2-PRD-22-BUILTIN-CONTRACTS` [diterima compiler] | Frontend + native lowering of builtin scalar/text/Unit Show, `@derive(Show)` construction form (2026-12-23), and builtin/container/`@derive(Default)` shape Default; choice derive Default rejected by design, container/hand-written field/`ArenaError` Show native in construction form, `Set`/`Map`/`Queue` Show staged by name rejected in `check` `CAT0109` tutoring `scan`/`len()`, threading after v1 |
| 4 | `Span[T]` | `G2-PRD-22-SPAN` [diterima compiler] | Frontend + default-backend native for natively resolved elements; `span()` conflict open |
| 5 | Free collection elements + borrow dataflow | `G2-PRD-22-COLLECTION-ELEMENTS` [diterima compiler] | Frontend + native `Array`/`Vec`/`Span`/`Set`/`Map`/`Queue` (2026-12-24); full dataflow checker staged; `Unit` legal in every Set/Map/Queue position via builtin `Hash`+`Equal` (ratified design decision 2026-12-24, point 11 finished) |
| 6 | `foreign c` + `claw.toml` | `G2-PRD-22-FOREIGN` [diterima compiler] | Frontend + native scalar lowering to default libc; `as_c_str` borrow `Result[raw CStr, CStrError]` + `[link] libraries` native (ratified design decision 2026-12-26), CStr return/callback/variadic/search path rejected by name |
| 7 | Annotation `@` | `G2-PRD-22-ANNOTATION` [diputuskan] | Slice `G2-PRD-6-KEPUTUSAN-FE1` [diterima compiler]; `@inline` conflict open |
| 8 | Positional `choice` payloads | (no §22 atom of its own) | Slice `G2-PRD-6-KEPUTUSAN-FE1` [diterima compiler] |
| 9 | Bitwise + `is` | `G2-PRD-22-BITWISE-IS` [diputuskan] | Slice `G2-PRD-6-KEPUTUSAN-FE1` [diterima compiler]; explicit shift variants not yet decided |
| 10 | Closure | `G2-PRD-22-CLOSURE` [diputuskan] | Slices `G2-CLOSURE-FRONTEND` and `G2-CLOSURE-NATIVE` [diterima compiler] (local borrow captures, owned/aggregate move captures, storing owned closures in fields/collections/payloads, binding/parameter return); owned/aggregate signatures staged by name |
| 11 | F-string without format-spec | `G2-PRD-22-FSTRING` [diputuskan] | Slices `G2-FSTRING-FRONTEND` + `G2-FSTRING-NATIVE` [diterima compiler]; derived Show construction-form + hand-written/container/`ArenaError`/`Anchor` interpolation native; `Set`/`Map`/`Queue` Show staged by name rejected in `check` |
| 12 | `Char`/`String`/`Unit` | `G2-PRD-22-CHAR-STRING-UNIT` [diputuskan] | Slice `G2-SCALAR-FINAL` [diterima compiler]; `Unit` collection elements + stored `Unit` lowering native (2026-12-21); Char arithmetic open |
| 13 | Overflow panic in every mode | `G2-PRD-22-OVERFLOW` [diterima compiler] | Default backend; integer→integer `x.to[T]()` `Maybe[T]` implemented (2026-12-21) |
| 14 | `Pool[T, N]` + `static` `take()` | `G2-PRD-22-POOL` [diputuskan] | Slices `G2-ARENA-FINAL`, `G2-POOL-FRONTEND`, `G2-POOL-NATIVE`, `G2-STATIC-TAKE` [diterima compiler] |
| 15 | `Set`/`Map`/`Queue`: `Hash`+`Equal`, insertion order (2026-12-24) | `G2-PRD-2-SET`, `G2-PRD-2-MAP`, `G2-PRD-2-QUEUE`, `G2-PRD-2-HASH-EQUALITY`, `G2-PRD-2-EQUALITY` [diterima compiler] | Semantics frozen in point 15; literals/methods/scan/storage native exact debug+release since the 2026-12-24 integration gate; the `Unit` position closed by the ratified design decision of 2026-12-24 (builtin `Hash`+`Equal`, point 11 finished) |
| 16 | Zero-size in every container + generics (2026-12-25) | `G2-PRD-22-COLLECTION-ELEMENTS` [diterima compiler] (no new label) | Empty shape/all-zero-size-field shape size 0 alignment 1 legal in `Vec`/`Array`/`Span`/`Set`/`Map`/`Queue`/`Arena`/`Pool` + generics; `@derive(Hash, Equal)` constant/`true`; internal 1-byte dummy slot (not layout/ABI, unique address not a promise); count-only no-allocation optimization to follow; `foreign c` stays closed |

## 1. Generic functions and the `with` clause

- Type parameters are written in square brackets after the function name; constraints are written
  as a `with` clause after the parameter list (and after the return type when
  present): `fn show_it[T](value: ref T) -> String with T: Show { ... }`.
  The old in-brackets constraint form (`fn f[T with Show](...)`) is
  superseded and rejected.
- A function body is checked against its constraints at definition, not at
  use: inside the body, `T` may only use operations guaranteed by
  its `with` constraints.
- Instantiation is monomorphization: one copy per concrete type,
  no dynamic dispatch and no specialization. Type arguments are inferred
  from the call and may be written explicitly, e.g.
  `show_it[Int32](ref n)`.

Status: `G2-PRD-22-GENERIC-FN` **[diterima compiler]** for the limited
frontend slice (parser/sema/HIR/MIR/LIR track the template, bounds, and
per-call instantiation; bounds checked at definition).
`G2-MONOMORPH-SCALAR-NATIVE` **[diterima compiler]** for the first native
slice: free generic functions called on concrete scalar type arguments
(integer widths, USize, Bool, Char, Float32/Float64, Unit) with
builtin Show/Default/Send/Sync bounds are lowered one copy per type-argument
set (dedupe, ordinary recursion uses its own copy, nested generic
calls instantiated recursively); an unused template does not
poison the native build. Generic methods, owned/aggregate/text type arguments,
user-contract bounds, nested generic types in signatures, and
closures naming a type parameter are instantiated per concrete argument
and lowered natively (monomorphization slices 2–3); what stays staged
by name in admission is `ref T` carrier captures and owned closure
signatures on owned arguments. Evidence: fixture
[`compiler/claw_tests/semantic/fixtures/generic_contracts/generic_fn_show.cat`](../../compiler/claw_tests/semantic/fixtures/generic_contracts/generic_fn_show.cat)
and its negatives in the same directory, runner
`compiler/claw_tests/semantic/run_frontend_tests.sh`.

## 2. Generic `implements` and the orphan rule

- `implements` may be generic with constraints: `Vec[T]` implements
  `Show` when `T: Show`. The implemented spelling is the 2026-12-19
  implementation pin: the first `with` names the contract, the second `with`
  is the bound clause — `implements Box[T] with Show with T: Show { ... }`;
  a generic inherent block carries bounds only,
  `implements Box[T] with T: Show { ... }`. This spelling pin awaits
  design ratification (see open conflicts); its semantics are decided.
- Orphan rule: an `implements` is legal only in the module that
  defines its type or the module that defines its contract
  (PRD §13; importing a `share contract` does not make the importing module
  the contract module). An implementation for a third-party type
  uses one's own wrapper shape.
- Two `implements` that could apply to the same (type, contract) pair
  are rejected at definition, including generic-vs-concrete overlap
  and derive-vs-manual. There is no specialization: always exactly one
  implementation per pair.

Status: `G2-PRD-22-GENERIC-IMPLEMENTS` **[diterima compiler]** for the
limited frontend slice including the orphan rule and overlap rejection.
Native lowering of generic methods on concrete arguments/receivers works (monomorphization slice 2); manual implementations
cross modules with their `share shape`/`share contract` since
2026-12-22, and imports still count as foreign for orphan purposes. Evidence:
fixture
[`compiler/claw_tests/semantic/fixtures/generic_contracts/generic_implements.cat`](../../compiler/claw_tests/semantic/fixtures/generic_contracts/generic_implements.cat)
and the orphan/overlap negatives in the same directory.

## 3. `Show`, `Default`, `Send`, `Sync`

- `Show` (text conversion, `fn show(self: ref) -> String`) and `Default`
  (initial value, `fn default() -> Self`, called `Type.default()`) are
  ordinary contracts in the stdlib.
- Both can be derived with `@derive(Show, Default)` on `shape`
  and `choice`; the compiler checks every field/payload has that contract,
  and derive over a generic type is conditional on its type
  parameters.
- `Send` and `Sync` are derived automatically from a type's contents and never
  written manually; writing them is an error. `Id[T]` is `Send` and
  `Sync` unconditionally. `Arena[T]` and `Pool[T, N]` are `Send` when
  `T: Send` and `Sync` when `T: Sync`; shared access only reads,
  mutation needs an exclusive borrow (`ref mut`). This supersedes the
  PRD section 21 point 7 statement that `Arena[T]`/`Id[T]` are not `Send`/`Sync`.
- The `Send`/`Sync` rules are set now; the threading runtime follows the
  roadmap after v1, so no thread executes these rules yet.

Status: `G2-PRD-22-BUILTIN-CONTRACTS` **[diterima compiler]** for the
limited frontend slice plus native lowering of builtin scalar/text `Show` (rendered
as f-string interpolation) and builtin scalar/text/`Unit` `Default`
(zero initial value), containers (empty `Vec`, `Array` per element, `Maybe`
`None`), and `@derive(Default)` shapes per field — generic shapes on
their concrete type arguments — on the default backend
(`G2-DERIVE-DEFAULT-NATIVE`); derived `Show` construction-form lowering native;
`choice` derive `Default` rejected by name in the frontend at the declaration
(ratified design decision 2026-12-23: no variant is chosen for you,
tutoring a manual `implements ... with Default`);
hand-written contract methods on concrete types remain ordinary lowering. The list of builtin `Show`/`Default` types and the
`Send`/`Sync` rules for borrow/raw are implementation pins, awaiting
ratification if the author wants to change them. Evidence: fixtures
[`derive_show_default.cat`](../../compiler/claw_tests/semantic/fixtures/generic_contracts/derive_show_default.cat)
and
[`send_sync_bounds.cat`](../../compiler/claw_tests/semantic/fixtures/generic_contracts/send_sync_bounds.cat).

## 4. `Span[T]`

- `Span[T]` is a borrowed view (address + length) over consecutive
  elements of an `Array` or `Vec`; it does not own its elements and never
  drops its elements — the owner drops exactly once.
- Created with `x.span(a, b)` (half-open range; panic when out of
  range) or `x.try_span(a, b)` returning must-use `Maybe[Span[T]]`
  and never panicking. Range indexing over a collection to
  produce a `Span` is superseded by these two forms; the byte-range view over
  `Str` is a separate surface (point 12).
- A span must not outlive its source and must not escape
  its source. From a shared borrow the span is read-only; from an exclusive
  borrow the span may write. While a span is live, its source must not
  change size (e.g. `push` is rejected); this is enforced by the same borrow
  rules as an ordinary borrow, with the point 5 dataflow specification.
- Bounds checks are active in every mode and dropped only when proven safe.
  A sub-span of a span (`Span.span`) is rejected by name; make a new span from
  the owner.
- A contract method may spell its return `-> ref mut Span[T]`
  (ratified design decision 2026-12-27, option A), and only
  there: the implementation must spell exactly the same form and
  prove every return path derives the Span from a unique
  `ref mut` source (a shared source, a plain `Span[T]` parameter, a local
  owner, or one mixed branch is rejected `CAT0109` with a tutor at the
  implementation). Generic dispatch through a bound, a concrete local, and
  import/`share` produce a plain writable `Span[T]`;
  contract dispatch without the spelling stays read-only, and the same
  spelling in an ordinary fn/inherent method stays rejected by the old
  `CAT0114` rule. What crosses is still a plain Span
  (address + length), not a borrow of the Span slot.

Status: `G2-PRD-22-SPAN` **[diterima compiler]**: frontend tracking
(sema/HIR/MIR/LIR) plus default-backend native lowering for natively
resolved elements including owned. The old no-argument `span()` form over
the whole collection still exists and lowers for the same elements — that is
retained old surface, recorded as an open conflict, not
a second form decided here. The silent `span(a, b)` out-of-range
trap (like the index bounds check) is an implementation choice not separately
ratified. Evidence: fixture
[`revise_span_range_frontend.cat`](../../compiler/claw_tests/semantic/fixtures/revise_span_range_frontend.cat),
native
[`revise_span_range.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_span_range.cat)
and
[`revise_span_owned_elements.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_span_owned_elements.cat);
the `ref mut Span[T]` contract spelling proven by
[`revise_span_contract_writable_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_span_contract_writable_native.cat)
and `revise_span_contract_workspace/` exact debug+release.

## 5. `Array[T, N]`, collection elements, and borrow dataflow

- In `Array[T, N]`, `N` is a compile-time constant part of the type
  and `T` is free, including types with drop. `Vec[T]`, `Set[T]`,
  `Map[K, V]`, and `Arena[T]` elements are likewise unrestricted; drop runs per
  element in reverse order. Borrowed elements and `Float128` are
  rejected by name in check. `Unit` positions: `Vec`/`Span`/`Array`/
  `Queue` element, `Arena[Unit]`/`Pool[Unit, N]` payload,
  `Map[K, Unit]` value, `Set[Unit]` element, and
  `Map[Unit, V]` key all run natively — the ratified design decision of
  2026-12-24 gives `Unit` builtin `Hash`+`Equal` (one fixed constant
  hash, equality always `true`; point 15, conflict 11 finished).
  Non-`Unit` zero-size elements (empty shape, shape with all fields
  zero-size, their generic instantiations) are legal in every container
  above plus `Arena`/`Pool` and generics since the ratified design decision of
  2026-12-25 (point 16).
- Indexing means borrow, not move: `names[0]` borrows the element, and
  taking an element out uses `replace`, e.g.
  `val old = names.replace(0, "z")` with a `ref mut` receiver. `scan` over
  owned elements binds the element as `ref T`. An array literal is evaluated
  in full before the array is formed; a layout cycle through an inline `Array` is
  rejected by name. Index bounds checks are active in every mode.
- The borrow checker specification is **dataflow**: a borrow lives until
  its last use in control flow (PRD section 9), and error messages
  never discuss lifetime (the
  [`spec/ownership/`](../ownership/README.md) contract). Today's lexical checker is
  only implementation scaffolding that rejects more, plus a partial MIR
  gate; a program passing the lexical checker also passes dataflow, so
  replacing the checker does not break old code.

Status: `G2-PRD-22-COLLECTION-ELEMENTS` **[diterima compiler]** for
frontend tracking plus native lowering of `Array[T, N]`/`Vec[T]`/`Span[T]`
over natively resolved elements including owned (reverse-order drop glue,
`replace`/store/`scan` `ref T`, owned-element `push`/`try_push`/`pop`,
recursion through `Vec[Node]`). `Set`/`Map`/`Queue` storage, literals, and methods
had their semantics decided 2026-12-24 (point 15) and were
accepted natively at the same day's integration gate. The full dataflow checker has not yet replaced the
lexical scaffolding. Evidence: fixture
[`revise_span_range_frontend.cat`](../../compiler/claw_tests/semantic/fixtures/revise_span_range_frontend.cat),
native
[`revise_array_owned_elements.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_array_owned_elements.cat)
and
[`revise_vec_owned_elements.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_vec_owned_elements.cat).

## 6. `foreign c` and `claw.toml`

- Foreign function signatures are written only in code, in a
  `foreign c { fn ... }` block. `claw.toml` holds only linking-related things
  (library names, search paths) beside project configuration; the old dependency
  signature entries in `claw.toml` are deleted — one source of
  truth.
- A foreign call is legal only inside `raw { }` and wrapped by a
  safe function. A language other than `c`, a body, `self`, `share`, an annotation, and an empty
  block on a `foreign c` block are rejected by name.
- Signature types are limited to the scalars proven in admission
  (`Int32`/`Int64`/`UInt32`/`UInt64`/`USize`/`Float32`/`Float64`);
  a `raw CStr` parameter only from an `as_c_str()` payload
  (ratified design decision 2026-12-26, below); `raw CStr` return,
  callbacks, variadics, and other forms are rejected by name.

Status: `G2-PRD-22-FOREIGN` **[diterima compiler]** for the frontend slice
plus the native scalar slice and the 2026-12-26 `as_c_str`/link slice:
signatures parsed and tracked sema/HIR/MIR/LIR as a raw-only external
contract, scalar calls (parameters
`Int32`/`Int64`/`UInt32`/`UInt64`/`USize`/`Float32`/`Float64`, scalar/`Unit`
return) lowered natively and linked against default libc. The author's
exact decision: "as_c_str borrow raw/foreign only, interior NUL Result,
CStr return rejected, link libraries in claw.toml."
`Str.as_c_str()`/`String.as_c_str()` ->
must-use `Result[raw CStr, CStrError]` (`pick`/`try`): `Ok` is an
allocation/copy-free borrow of the source bytes, NUL-terminated and
without interior NUL, legal only as a foreign `raw CStr` parameter argument
inside `raw { }` while the owner is not mutated/moved/dropped
(not stored in a container/field/static, not returned, not
captured by a closure/generic, not annotated); `Fail(InteriorNul)` for
NUL inside the text and `Fail(NotTerminated)` for a `Str` view whose following
byte is not NUL, an O(n) scan without truncation/panic. `[link]
libraries = [...]` in `claw.toml` links non-libc libraries including
libm (`fabs`/`fabsf` exact debug+release) with plain names
validated against injection and duplicates dropped deterministically; search
paths are not yet decided and rejected by name as staged. `raw CStr` return,
`fn(...)` callbacks, variadic `...`, implicit text conversion, and
`OwnedCStr` stay rejected by name with a tutor (`CAT0115` for the
raw/foreign boundary); a signature-shaped entry in `claw.toml` is a
generic unknown-config-key error tutoring `foreign c` in code
(deleted 2026-12-24, breaking). Evidence: fixtures
[`compiler/claw_tests/semantic/fixtures/foreign_c/revise_foreign_c_basic.cat`](../../compiler/claw_tests/semantic/fixtures/foreign_c/revise_foreign_c_basic.cat),
[`compiler/claw_tests/codegen/native/fixtures/revise_foreign_c_cstr_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_foreign_c_cstr_native.cat),
and `revise_foreign_c_link_m/` in the same folder.

## 7. Annotation

- An annotation must start with `@`: `@constructor`, `@test`, `@deprecated`,
  and `@derive(Show, Default)` (point 3). Writing an annotation name without
  `@` is rejected by name.
- The list is closed: an annotation the compiler does not know is a coded
  error, not ignored, so a typo does not pass silently.
  An annotation on the wrong declaration kind is rejected with the correct
  target named; stray and duplicate arguments are rejected.
- `@constructor` on a non-generic `shape` generates
  `Name.new(field, ...)` in the same module (generic/view shapes rejected
  by name); `@test` on a top-level `fn` is a dead-code root with a
  fixed signature: no parameters, non-generic, `Unit` return (parameters,
  generics, `@test` on `main`, and a value return including `Bool` rejected
  `CAT0002` because the runner and the pass/fail meaning of a return are not yet ratified);
  `@deprecated` on an `fn`/method makes every call site warn.

Status: atom `G2-PRD-22-ANNOTATION` **[diputuskan]**; slice
`G2-PRD-6-KEPUTUSAN-FE1` **[diterima compiler]** for the closed list
above. `@inline`, named in PRD section 22 point 7, is today unknown
and rejected as an unknown annotation — an open conflict below,
not applicable semantics. Evidence: fixture
[`revise_annotation_builtins.cat`](../../compiler/claw_tests/semantic/fixtures/revise_annotation_builtins.cat)
and negatives `revise_bad_annotation_*.cat`.

## 8. Positional `choice` payloads

- `choice` variant payloads are positional only, consistent with positional
  function arguments: `choice Shape { circle(Float64), rect(Float64, Float64), none }`.
- A named payload in a declaration, pattern, and construction is rejected with
  a hint to wrap it in a `shape`, e.g. variant `circle(Circle)`
  with `shape Circle { radius: Float64 }`.

Status: implemented in slice `G2-PRD-6-KEPUTUSAN-FE1`
**[diterima compiler]** (points 7–9); this point has no §22 atom
of its own in the ledger and this document creates no new label. Evidence: fixture
[`revise_choice_positional_payload.cat`](../../compiler/claw_tests/semantic/fixtures/revise_choice_positional_payload.cat)
and negatives `revise_bad_choice_named_payload_*.cat`.

## 9. Bitwise and `is`

- The bitwise operators are `&`, `|`, `^`, `~`, `<<`, `>>` (and their
  compound forms), only for integer types with operands of one type.
- Bitwise precedence is higher than comparison, so `a & b == c`
  means `(a & b) == c`, unlike C.
- Shifting by a negative bit count, or one equal to or exceeding the type width, is
  a panic/defect in every mode. A left shift whose result is outside the type
  range is also an overflow defect in every mode; an exact boundary result such as
  `-1 << 31` = MIN stays legal. `>>` on a signed number is an arithmetic
  shift, on unsigned a logical shift.
- `is` only tests a `choice` variant and produces `Bool`, without
  binding and without consuming the value; binding a value uses `pick`.
  The old meaning of `is` as a `ref` address comparison is superseded.

Status: atom `G2-PRD-22-BITWISE-IS` **[diputuskan]**; slice
`G2-PRD-6-KEPUTUSAN-FE1` **[diterima compiler]** including the all-mode
overshift defect on the default backend. Explicit shift variants
`checked_*`/`wrapping_*`/`saturating_*` for shifting are not yet decided and are
rejected by name. Evidence: fixtures
[`revise_bitwise_is_annotation.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_bitwise_is_annotation.cat),
[`revise_is_operator.cat`](../../compiler/claw_tests/semantic/fixtures/revise_is_operator.cat),
and suite `compiler/claw_tests/codegen/native/run_shift_defect_tests.py`.

## 10. Closure

- Closure syntax is `|x| x * 2` for the expression form and
  `|x, y| -> { ... }` for the block form. The function type for parameters,
  bindings, and fields is written `fn(Int32, Int32) -> Int32`, and a call
  through that type is checked for arity and types.
- A closure captures by borrow by default; `move |x| ...` takes
  ownership of the captured values. A closure returned or
  stored longer than the captured variables must be `move`; an escaping
  borrow closure is rejected by the borrow checker, and mutating a borrow capture
  is rejected.
- `return` inside a closure exits that closure.

Status: atom `G2-PRD-22-CLOSURE` **[diputuskan]**; slice
`G2-CLOSURE-FRONTEND` **[diterima compiler]** for frontend tracking
(parser/sema/ownership/HIR/MIR/LIR) and slice `G2-CLOSURE-NATIVE`
**[diterima compiler]** for native lowering of plain/owned/aggregate
borrow captures that stay local (admission proves
non-escape) and owned/aggregate `move` captures including mutation
through the environment slot, scalar/Str parameters, scalar/Str/Unit
return, exact debug+release on the default backend. An owned
closure (non-capturing or `move`) can be stored in a field, a
`Vec`/`Array` element, an `Arena`/`Pool`/`Anchor`/`Maybe`/`Result`/
choice payload, returned as a binding/parameter, or stored through
a parameter, with the environment dropped exactly once; a borrow-capture
closure stored/returned/captured is rejected
by name with a `move` hint. Outside that slice (owned/aggregate/borrow/nested-fn
signatures, borrow captures of borrowed
storage, nested mutation captures, zero-size captures) lowering is
staged and rejected by name in admission. The `fn` type does not yet
distinguish borrow/owned captures in the type itself: sema
tracks a borrow literal as a view, the instantiation-sensitive frontend
param-escape summary at the MIR gate proves
non-escape through parameters/methods/generics/`share`/bound-contract
dispatch in `check` (`CAT0202`; the bound implementation is
chosen per concrete instantiation, one that only calls stays
legal), and admission keeps the same proof as a backstop.
Evidence: fixtures
[`compiler/claw_tests/semantic/fixtures/closure_fstring/revise_closure_basic.cat`](../../compiler/claw_tests/semantic/fixtures/closure_fstring/revise_closure_basic.cat),
[`compiler/claw_tests/codegen/native/fixtures/revise_closure_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_closure_native.cat),
[`compiler/claw_tests/codegen/native/fixtures/revise_closure_collection_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_closure_collection_native.cat),
and negatives `revise_bad_closure_*.cat` in the same directory.

## 11. F-string

- The form is `f"point = {pt}"`; `{{` and `}}` write literal braces, and
  nested interpolation follows the modal lexer.
- An expression inside `{}` must have the `Show` contract (point 3), checked
  at compile time; the f-string result is `String`, expanded at compile time
  into string addition with no format parser at runtime.
- **There is no format mini-language**: `{x:spec}` is rejected by name.
  Number formatting and width use ordinary stdlib methods. This is an explicit
  revision of the earlier summary naming `{expr:spec}` and
  supersedes the f-string postponement in PRD section 12.

Status: atom `G2-PRD-22-FSTRING` **[diputuskan]**; slice
`G2-FSTRING-FRONTEND` **[diterima compiler]** for frontend tracking
(nested modal lexer, sema requiring `Show`, HIR/MIR/LIR) and slice
`G2-FSTRING-NATIVE` **[diterima compiler]** for native lowering of
builtin `Show` interpolation on the default backend: every integer width,
`Bool`, `Char` (rendered as itself, UTF-8), `Float32`/`Float64`
(rendered exactly as `print`: `%.9g`/`%.17g`), and borrowed `Str`/`String`;
the caller-owned `String` result is dropped exactly once and an interpolated
owned temporary is dropped exactly once after
expansion. Interpolation of a hand-written or `@derive` `Show` type is still
staged and rejected by name in admission (call `show()` then
interpolate the resulting `String`). Evidence: fixture
[`compiler/claw_tests/semantic/fixtures/closure_fstring/revise_fstring_basic.cat`](../../compiler/claw_tests/semantic/fixtures/closure_fstring/revise_fstring_basic.cat),
negatives `revise_bad_fstring_*.cat` in the same directory, and
[`compiler/claw_tests/codegen/native/fixtures/revise_fstring_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_fstring_native.cat)
exact debug+release plus the pinned rejections
`revise_fstring_rejected.cat`/`revise_fstring_derived_rejected.cat`.

## 12. `Char`, `String`, and `Unit`

- `Char` is one Unicode scalar value, not a byte and not a grapheme
  cluster; bytes use `UInt8`. `Char` is not an `as` target:
  `Char.from(n)` takes a `UInt32` and returns `Maybe[Char]`
  (`None` for surrogates and values above U+10FFFF).
- `String` is always valid UTF-8 and cannot be indexed by a number,
  because byte positions and character positions differ; `text[0]` on a
  `String`/`Str` is a coded error naming the UTF-8 boundary. Bytes are
  walked explicitly with `scan byte over text` (producing
  `UInt8`), and the byte-range view `text[a..b]` over `Str` is an openly
  declared byte surface, not a character index
  (`String` via `as_str()` first). Cat has no byte-position methods
  on text (ratified design decision, 2026-12-20; the old names were removed from the
  active surface 2026-12-23): start/end via
  `starts_with`/`ends_with`/`scan`/range view, search/count/contains
  via `contains`/`scan`, and an unknown text method is a generic
  error tutoring those legal forms. A scalar iteration surface producing `Char` is not yet
  decided and does not exist yet.
- `Unit` is the empty value type, written `()`, and may be stored
  as a value; a function with no return type returns `Unit`.

Status: atom `G2-PRD-22-CHAR-STRING-UNIT` **[diputuskan]**; slice
`G2-SCALAR-FINAL` **[diterima compiler]**: scalar `Char`, rejection of numeric
indexing over text, and stored `Unit` in the frontend (binding, parameter,
shape field, choice payload, tuple element, `Maybe[Unit]`/`Result[Unit, E]`,
Arena/Pool payload, `ref Unit`, `static`, `==`/`!=`). Collection elements
`Vec[Unit]`/`Span[Unit]`/`Array[Unit, N]`, payloads `Arena[Unit]`/
`Pool[Unit, N]`, and native lowering of stored `Unit` were implemented
2026-12-21 (a one-byte dummy slot following the `max(size, 1)` layout
stride; the stored value `[0 x i8]`; exact debug+release).
`Unit` elements in `Queue[Unit]`, `Map[K, Unit]` values,
`Set[Unit]` elements, and `Map[Unit, V]` keys are all legal and native:
the ratified design decision of 2026-12-24 gives `Unit` builtin `Hash`+`Equal`
(one fixed constant hash, equality always `true`), closing open
conflict 11 (point 15). Non-`Unit` zero-size elements are legal in
every container and generics since the ratified design decision of 2026-12-25
(point 16: size 0, alignment 1, an internal one-byte dummy
slot, `@derive(Hash, Equal)` constant/`true` on par with `Unit`).
`Char` arithmetic is not decided by this point and stays
open. Evidence: fixture
[`compiler/claw_tests/semantic/fixtures/scalar_final/revise_unit_value.cat`](../../compiler/claw_tests/semantic/fixtures/scalar_final/revise_unit_value.cat),
`compiler/claw_tests/codegen/native/fixtures/revise_unit_collections.cat`, and
other `scalar_final/` fixtures in the frontend runner.

## 13. Overflow and explicit arithmetic

- Overflow is never undefined behaviour. Ordinary operators (`+`, `-`, `*`,
  `/`, `%`, negation, compound assignment, a left shift `<<`/`<<=` whose
  result is out of range, and narrowing conversion via `as`) are checked
  in **every mode**, including release: out of range means
  panic/defect, and division or remainder by zero always panics. There is
  no per-mode switch changing this behaviour; the old release-wraps-without-check
  policy is superseded, and `MIN / -1` is a panicking overflow.
  `MIN % -1` = 0 because the result is in range.
- Other behaviour is chosen explicitly via methods for the 11 integer types:
  `checked_add`/`checked_sub`/`checked_mul`/`checked_div`/`checked_rem`/
  `checked_neg` return must-use `Maybe[T]` (`None` out of range;
  `checked_div`/`checked_rem` by zero is `None`, and
  `checked_rem(MIN, -1)` = `Some(0)`); `wrapping_*` wraps without a check;
  `saturating_*` clamps at the bounds. `wrapping_*`/`saturating_*` div/rem
  by zero remain a zero-divisor defect.
- An out-of-range `as` cast defects also for a same-width sign change
  and a negative signed to a wider unsigned; in-range widening
  is not checked. Floating-point numbers follow IEEE 754 and do not panic;
  float-to-integer conversion saturates with NaN becoming 0.
- The compiler drops checks proven unnecessary; today that elision is
  only through the LLVM optimizer, there is no proven-safe representation in
  MIR/LIR yet, and the release check cost has not been measured.

Status: `G2-PRD-22-OVERFLOW` **[diterima compiler]** on the default backend
including `--release`. The safe conversion `x.to[T]()` was implemented
2026-12-21: integer to integer (11 types) returning must-use `Maybe[T]`,
`None` out of range in every mode; `to[Char]()` rejected
by name pointing at `Char.from`, float receiver/target rejected by name
because float conversion keeps the decided `as` behaviour.
A `ref T` receiver for the explicit methods is rejected by sema. Evidence: suite
`compiler/claw_tests/codegen/native/run_overflow_tests.py`, fixtures
[`revise_overflow_checked_methods.cat`](../../compiler/claw_tests/semantic/fixtures/revise_overflow_checked_methods.cat)
and
[`scalar_final/revise_overflow_methods.cat`](../../compiler/claw_tests/semantic/fixtures/scalar_final/revise_overflow_methods.cat).

## 14. Arena revision: `Pool[T, N]` and `static` `take()`

The detailed normative `Arena[T]`/`Id[T]`/`Pool[T, N]` contract is in
[`spec/memory_model/arena.md`](../memory_model/arena.md); this point
sets the semantics binding it.

- The two types use an identical API — `alloc`, `try_alloc`, `get`, `get_mut`,
  `try_get`, `try_get_mut`, `reset` (plus `len`): `Arena[T]` is a
  growing homogeneous heap, and `Pool[T, N]` is inline storage
  of `N` slots with no heap, `N` a positive compile-time constant
  part of the type. There is no mixed-type arena/pool, no per-slot `free`,
  no `arena[id]` indexing, and no `scan` iteration over an
  arena/pool.
- `alloc` (`ref mut` receiver) moves the payload in and
  returns a plain `Id[T]` handle (index + generation + tag), not a
  `ref`; OOM — including a full pool — is an abort. `try_alloc`
  returns must-use `Maybe[Id[T]]`, `None` on OOM/full pool, and
  an already-moved owned payload is dropped exactly once on `None`.
- `get`/`get_mut` borrow the arena/pool and return a direct borrow
  `ref T`/`ref mut T`, not `Maybe`. Both require a valid `id`
  from the receiving arena/pool since the last `reset`: a stale or foreign `id`
  is a logic bug — debug checks tag+generation then panics, release
  only bounds-checks, never `None` and never memory-unsafe.
  `try_get`/`try_get_mut` never panic: both return
  `Result[ref T, ArenaError]` / `Result[ref mut T, ArenaError]` with generation+tag
  checks in every mode, and the failure cause (`StaleId`/`ForeignId`/
  `OutOfBounds`) is discriminated by an exhaustive `pick` over the builtin
  payload-less `choice` `ArenaError`. `try_get_mut`'s existence was affirmed in the design decision of
  2026-12-19 19:13 WIB as the mirror of `try_get`.
- `reset` safety is proven by the existing borrow rules: while a borrow from
  `get`/`get_mut` is live, `alloc`/`try_alloc`/`reset`/`get_mut` on the
  same arena/pool are rejected. Self-reference goes through `Id[T]`, not a ref:
  storing an `Id[T]` inside a payload does not make the arena borrow
  itself, and no ref is stored inside an arena or pool.
  Owned payloads are dropped exactly once in reverse allocation order at `reset`
  and at scope end, including recursively; borrowed payloads are rejected
  by name and a nested `Anchor` payload stays rejected by name in sema,
  while `Unit`/zero-size payloads are legal and native exact
  (`Arena[Unit]`/`Pool[Unit, N]`, points 12 and 16).
  Stable addresses are not promised for `Arena[T]`.
- `static` Pool and `take()` (ratified design decision, 2026-12-21):
  `static pool: Pool[Node, 64] = Pool[Node, 64].new()` is accepted only when
  payload `T` needs no drop — `Pool[T, N]`'s drop need follows `T`
  and its classification follows the API, so `Pool[Node, 64]` with a plain Node
  passes while `Pool[String, 64]` in a `static` is rejected because a
  `static` is never dropped. The old rule stands: a `static` must not
  have a drop effect.
- Exclusive access to a `static` only via `var taken = pool.take()`:
  `take()` is a general rule for every `static` whose type has
  mutating methods, not a Pool exception. It takes exclusive access
  once for the whole program using one atomic flag per static,
  a second call panics in every mode, and afterwards the pool is ordinary with no
  extra per-call cost. Direct use of a static pool (method,
  borrow, or value) is rejected by name with a `take()` hint; scalar/text
  statics are read directly and have no `take()`. Accepted static types
  remain the scalar/text whitelist plus `Pool[T, N]` with a no-drop
  payload; `static` `Vec`/`shape` are not accepted along with it.

Status: atom `G2-PRD-22-POOL` **[diputuskan]**; slices
`G2-ARENA-FINAL`, `G2-POOL-FRONTEND`, `G2-POOL-NATIVE`, and
`G2-STATIC-TAKE` **[diterima compiler]**, including native inline Pool
lowering and `static` `take()` on the default backend. This is not proof of
thread-safety beyond the atomic `take()` flag. Evidence: fixture
[`revise_arena_final_basic.cat`](../../compiler/claw_tests/semantic/fixtures/arena_final/revise_arena_final_basic.cat),
native
[`revise_pool_native.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_pool_native.cat)
and
[`revise_pool_static_take.cat`](../../compiler/claw_tests/codegen/native/fixtures/revise_pool_static_take.cat).

## 15. `Set`/`Map`/`Queue`: `Hash` + `Equal`, insertion order (2026-12-24)

Ratified design decision of 2026-12-24, recorded normatively in the final section of
[`docs/design/prd/PRD.md`](../../docs/design/prd/PRD.md). This point
copies its frozen semantics; where wording differs, the PRD wins.

- **Key contracts.** Builtin `Hash`: `fn hash(self: ref) -> UInt64`.
  Builtin `Equal`: `fn equal(self: ref, other: ref Self) -> Bool`.
  The two are separate contracts (not one combined contract), case-free
  like other builtins, and legal as bounds `with K: Hash, K: Equal`.
  Builtin implementations: every integer width, `USize`, `Bool`, `Char`,
  `String` (over UTF-8 bytes), and `Unit` (ratified design decision 2026-12-24:
  one fixed constant hash for every `Unit` value, equality
  always `true`, without reading zero-size element memory; so
  `Set[Unit]` holds at most one element, `Map[Unit, V]` exactly one
  key whose insert replaces the value, and a `Unit` field in
  `@derive(Hash, Equal)` contributes that constant/`true`). `Str` has `Hash`/`Equal` as a borrowed
  value, but borrowed elements are not stored, so a stored text key
  is `String` and `Set[Str]`/`Map[Str, V]` are rejected.
  `Float32`/`Float64`/`Float128` have no builtin `Hash`/`Equal` and are
  not keys: `Set[Float64]`/`Map[Float64, V]` are rejected in check
  tutoring an integer/text key or an explicit bit-pattern wrapper.
  A closure is never a key (ratified design decision 2026-12-27,
  option B): `fn(...)` has no `Hash`/`Equal` forever — code/environment
  identity is never key identity — so
  `Set[fn(...)]`/`Map[fn(...), V]` are rejected by name `CAT0109` in every
  key position (literal, insert/contains/remove/get, generic `fn`
  bound, `fn` field in `@derive(Hash, Equal)`) tutoring explicit
  identity: a wrapper with an `id` field + closure with hand-written
  `Hash`/`Equal` over `id` only, or `Map[Int32, fn(...)]`; a closure
  remains a `Vec` value/`Map` value/shape field
  (`revise_closure_identity_wrapper_native.cat` exact).
- **Derive and manual.** A shape gets both via
  `@derive(Hash, Equal)` (each separately allowed): every field is checked to
  have its contract, hashes are combined in field declaration order,
  equality is per field; a generic shape is conditional on its parameters.
  `choice` derive is not decided and staged by name; a choice key
  writes manual `implements ... with Hash`/`with Equal`. Manual implementations are subject to the
  point 2 orphan rule and overlap ban; derive + manual for the same
  (type, contract) pair is rejected as overlap.
- **Invariant.** `a.equal(ref b)` true requires
  `a.hash() == b.hash()`. The compiler does not prove it for manual
  code; a violation is a logic bug (key not found), never
  memory-unsafe, because identity is decided by `Equal` and the hash
  only picks a bucket. Builtin hash values are not a contract across compiler
  versions. `Set`/`Map`/`Queue`/`Vec` themselves are not `Hash`/`Equal`/
  `Show` under this decision; a container as a key is rejected by name.
- **Order and duplicates.** Iteration = first insertion order,
  deterministic, independent of hash/collision/capacity/rehash. A duplicate
  keeps the first key and position: a duplicate `Set` insert changes
  nothing; a duplicate `Map` insert replaces the value and
  returns the old value; a literal is left-to-right sequential inserts
  (`map{1: 10, 1: 20}` one entry, first position, value `20`,
  the old value dropped exactly once). `remove` deletes the position; a re-insert
  afterwards enters at the end.
- **`Set[T]`** (requires `T: Hash`, `T: Equal`; borrowed elements/
  `Float128` rejected by name; `Unit` legal via its builtin `Hash`+`Equal`
  and its set holds at most one element): construction
  only by the `set(...)` literal, `set()` needing a `Set[T]` context, or empty via
  `Set[T].default()` (the container `Default` contract); no
  `new`/`from` constructor.
  `insert(value: T) -> Bool` `ref mut` receiver (`true` newly entered,
  `false` duplicate and its argument dropped exactly once, OOM abort,
  no `try_insert`); `contains(value: ref T) -> Bool` `ref` receiver;
  `remove(value: ref T) -> Bool` `ref mut` receiver (the stored element
  dropped exactly once when present); `len() -> USize`,
  `is_empty() -> Bool` `ref` receiver; `scan item over set` borrows the
  set, elements `ref T` (plain or owned).
- **`Map[K, V]`** (requires `K: Hash`, `K: Equal`; `V` free including
  drop; borrowed/`Float128` rejected by name; `Unit` legal as a
  key — one key, insert replaces the value — and as a value):
  construction by the `map{k: v, ...}` literal, `map{}` needing a
  `Map[K, V]` context, or empty via `Map[K, V].default()`. `insert(key: K, value: V) -> Maybe[V]` `ref mut`
  receiver, must-use (`None` a new key; `Some(old_value)` the value
  replaced, key+position kept, the new key argument dropped exactly
  once, the old value moves to the caller; OOM abort).
  `get(key: ref K) -> Maybe[ref V]` `ref` receiver, must-use, never
  panics and inserts nothing; lookup is exactly `ref K`
  (searching a `String` key with a borrowed `Str` is not decided, not a
  silent overload; a `ref mut` key argument is rejected by name because
  keys are read-only). `get_mut(key: ref K) -> Maybe[ref mut V]` `ref mut`
  receiver (ratified design decision 2026-12-26) mirrors `get` exactly: absent
  `None` must-use with no insert/panic, an exclusive value borrow bound to the
  owner (insert/remove/move/reassign and another get/get_mut while live
  rejected `CAT0202`), insertion order and the stored key/hash do not
  change, writing through a `Some(cell)` binding replaces the value in place
  (the old one dropped exactly once) and is visible to get/scan after the borrow
  ends; direct assignment `get_mut(...) = value` is a separate postponed
  decision, rejected by name tutoring pick/binding. `Set`
  still has no `get_mut` (the element is the key; mutation would break the stored
  hash), rejected by name tutoring remove+insert.
  `contains(key: ref K) -> Bool` `ref` receiver.
  `remove(key: ref K) -> Maybe[V]` `ref mut` receiver, must-use (the value
  moves out, the stored key dropped exactly once).
  `len()`/`is_empty()` `ref` receiver. `scan entry over map` borrows the
  map, `entry: ref (K, V)` — the key is only readable through the borrow,
  never changeable inside the map.
- **`Queue[T]`** (no hash requirement; elements free including drop,
  borrowed/`Float128` rejected by name; `Queue[Unit]` legal, native
  dummy slot like `Vec[Unit]`): construction by
  `Queue[T].default()` + `push`; a `Queue` literal is staged, rejected by name
  tutoring that form, `Queue.new()` is not a Cat form.
  `push(value: T)` `ref mut` receiver (at the back, OOM abort),
  `try_push(value: T) -> Maybe[T]` mirroring `Vec` (`None` stored,
  `Some(value)` allocation failed, must-use), `pop() -> Maybe[T]` `ref mut`
  receiver (out at the front, FIFO exactly push order, `None` when empty,
  never panics, must-use), `len()`/`is_empty()` `ref` receiver,
  `scan item over queue` borrows and visits front to back
  without removing (`ref T`, plain or owned).
- **Borrow, drop, closed surface.** A live `get`/`scan` borrow
  blocks the mutating methods (`insert`/`remove`/`push`/`try_push`/`pop`)
  through the ordinary exclusive-borrow rule; a live `get_mut` borrow
  blocks every other owner access (insert/remove/move/reassign,
  another get/get_mut) `CAT0202`. Dropping a container drops its remaining
  elements/entries exactly once in reverse scan order; values moved
  out are not dropped inside; values refused entry are dropped exactly
  once by the operation. Outside this surface — `capacity`/
  `reserve`/`clear`/`truncate` and the like, `map[k]` indexing,
  the `in` operator, direct assignment through a call result
  (`get_mut(...) = value`), this container's `Show` — is not decided
  and rejected by name tutoring the surface above.

Status: atoms `G2-PRD-2-SET`, `G2-PRD-2-MAP`, `G2-PRD-2-QUEUE`,
`G2-PRD-2-HASH-EQUALITY`, `G2-PRD-2-EQUALITY`
**[diterima compiler]** — literals, methods, `scan`, and insertion-order
buffer storage for all three native exact debug+release
(`revise_set_map_queue_native.cat`) + OOM fault injection at the
2026-12-24 integration gate; `Map.get_mut` added by the ratified design decision of
2026-12-26 within the same label scope
(`revise_map_get_mut_native.cat` + workspace exact
debug+release, changelog `2026-12-26-map-get-mut`); a Queue
literal, indexing, and this container's `Show` stay rejected by name.

## 16. Zero-size in every container and generics (2026-12-25)

Ratified design decision of 2026-12-25 — "keep the dummy for now, prove the
semantics, the no-allocation optimization follows" — recorded normatively in
the final section of [`docs/design/prd/PRD.md`](../../docs/design/prd/PRD.md).
This point copies its semantics; where wording differs, the PRD
wins.

- **Zero-size types.** An empty shape (`shape Empty {}`) and a shape
  whose fields are all zero-size (e.g. `shape OnlyUnit { u: Unit }`,
  nested, including a zero-size instantiated generic shape
  such as `Wrap[Empty]`) have type size 0 with alignment 1.
  Legal as an element/payload of `Vec`/`Array`/`Span`/`Set`/`Map`
  (key and value)/`Queue`/`Arena`/`Pool`, a shape field, and a
  generic fn/method/shape type argument — one rule, with no
  per-container exception. The old asymmetry (`Arena[Empty]`
  worked, other containers rejected by name in admission) is closed by
  this decision. Dropping a zero-size value is a no-op.
- **Hash/Equal.** `@derive(Hash, Equal)` on a zero-size type:
  one fixed constant hash, equality always `true`, without
  reading element memory — on par with `Unit` (point 15). So
  `Set[Empty]` holds at most one element (a second insert an
  ordinary duplicate, its argument dropped exactly once) and
  `Map[Empty, V]` exactly one key (insert replaces the value,
  the old value returns as must-use `Maybe[V]`, remove then insert
  again like any other key); a zero-size field in another shape's derive
  contributes that constant/`true`. A manual
  `Hash`/`Equal` implementation still wins over derive as usual.
- **Unique address is not a promise.** A program must not depend
  on zero-size elements having different addresses; there is no address
  operation or byte capacity on the surface. Borrowing a zero-size
  element (`scan`/`get`/index) is subject to the ordinary borrow rules:
  mutating the owner while the borrow is live stays `CAT0202`.
- **Initial representation.** An internal 1-byte-stride dummy slot,
  one source of truth for every container
  (backend `direct_slot_stride`, frontend mirror
  `storedSlotStrideBytes` for inline Array/Pool layout).
  Honest cost: 1 byte/element + the container buffer allocation;
  growth/OOM exactly as a 1-byte element (`push`/`insert` abort
  by name, `try_push` returns the element exactly once).
  The dummy byte is never read/written as a value
  (value load/store accesses 0 bytes, hash/equality does not
  touch the slot, drop is a no-op; growth may copy the slot
  bitwise but its contents are not interpreted). The dummy stride
  is not language layout and not ABI.
- **Named future work: the advanced count-only/no-allocation
  zero-size representation.** Affirmed in the design decision of
  2026-12-25: "do not forget to record it, because at some
  point the more advanced no-allocation version will be
  implemented". A Rust-ZST-style count-only no-allocation
  representation replaces the dummy slot at some later
  point — not now, and it must not change the Cat program
  semantics above (the dummy is not a permanent type size/
  layout/ABI, unique address stays not a promise).
  Its proof obligations before the dummy may be replaced: borrow
  provenance of zero-size elements stays bound to the owner (owner
  mutation under a live `scan`/`get` stays rejected), drop
  exactly once (a no-op with no double-drop/leak on every
  exit path), OOM/`try_push` behaviour decided
  explicitly because without allocation a growth failure can
  disappear from the program's view, `scan`/`remove`/insertion order
  and Set/Map duplicates exact as under the dummy representation,
  and sanitizers (ASan/UBSan/LSan) clean on the same
  zero-size fixtures in debug+release.
- **Bounds stand.** `foreign c` is not opened to zero-size:
  its signature is rejected by name at the declaration (`CAT0115`)
  like other aggregates, because the internal dummy is not a C layout
  (an empty C struct is a non-portable GNU extension).
  Zero-size closure captures stay staged by name (the old
  closure bound, point 10). The charter: borrow Rust's mechanism
  (count-only as the target) and Zig `void`/zero-bit's boldness in
  making zero-size a first-class citizen,
  reject their surface cost — with no address/stride concept the
  user must learn (Simple), semantics proven first
  in every container (Safe), a 1-byte dummy with no special branch
  per operation for now (Fast).

Status: this slice is accepted by the compiler under the existing
label `G2-PRD-22-COLLECTION-ELEMENTS` **[diterima compiler]**
(no new label). Evidence: native fixture
`revise_zero_size_containers.cat` exact debug+release,
`Vec`/`Queue[Empty]` `try_push` + `push`/`Set`/`Map` insert-abort
OOM fault injection, the pinned `foreign c` and
owner-mutation-during-scan rejections, changelog
`2026-12-25-zero-size-containers.md`.

## Open conflicts

The points below are recorded as conflicts or open decisions as they stand.
This document does not resolve them, does not invent replacement semantics, and
does not read them as ratification; their resolution is a ratified design decision.
The surface inventory tracking them:
[`docs/compiler/frontend-syntax-inventory.md`](../../docs/compiler/frontend-syntax-inventory.md).

1. **[conflict] `span()` two ways.** Point 4 decides
   `x.span(a, b)`/`x.try_span(a, b)` as the one way to make a `Span`,
   but the old no-argument `span()` form over the whole collection still exists
   and lowers. Two ways for the same thing conflict with
   Simple; deleting `span()` is its own slice if one absolute way is decided later.
   Related: the silent out-of-range `span(a, b)` trap is an
   implementation choice not separately ratified.
2. **[conflict] Double `with` spelling on generic `implements`.**
   `implements Box[T] with Show with T: Show` is a 2026-12-19 implementation
   pin awaiting design ratification; point 2's semantics are
   decided, not its example spelling. If the spelling changes, the fixtures and
   this document follow.
3. **[conflict] Assignment through a `get_mut` result.** Recorded as the
   `a.get_mut(x).value = ...` divergence default-rejects vs legacy-works.
   Current state: the Arena/Pool form `pool.get_mut(id).value = ...` works on the
   default backend and is pinned by a native fixture, while a store through a shared
   ref stays rejected. Direct assignment to an
   `arena.get_mut(id) = value` result (including a scalar payload and the
   compound form) is also rejected `CAT0112` in `check` and `build`, tutoring
   today's legal forms: bind the carrier first (`val cell = arena.get_mut(id)`
   then `cell = value` replaces the whole payload in the owner slot for
   scalar or owned payloads -- `Maybe`/choice/`Map`/`String`/shape,
   the old payload dropped exactly once; a `Map` payload is also mutated via
   `cell.insert(key, value)`, which replaces the value and returns
   the old one), field/index store through `get_mut(...)`, and a direct
   `pick` over `try_get(...)`/`try_get_mut(...)` (the `Ok` payload is a
   borrow carrier, including a choice payload). Pattern binding over a borrowed
   payload and a `Map.get` (`Maybe[ref V]`) binding are read-only without a
   `var`/`ref mut` spelling; their diagnostics tutor the owner forms above,
   not a declaration that cannot be written. `Map`/`Set` have no
   `get_mut` (new surface, ratified design decision postponed). A general assignment-through-`get_mut`-result rule
   outside those forms is not yet stated normatively in PRD section 22, so
   this document does not generalise it.
4. **[conflict] `@inline` vs the closed annotation list.** PRD section 22
   point 7 names `@inline`, but the implemented closed list
   (`@constructor`/`@test`/`@deprecated`/`@derive(Show, Default)`)
   rejects it as an unknown annotation. Until ratified,
   `@inline` is not part of the language surface and has no semantics in
   this document.
5. **[conflict] `Char` arithmetic.** Point 12 sets `Char` as a
   Unicode scalar and rejects numeric indexing over text, but does not
   decide `Char` arithmetic (add/subtract, scalar difference, and
   so on). Still open; no operation is invented here.
6. **[resolved 2026-12-24] The `Set`/`Map` hash/equality contract.** Formerly an
   open conflict: point 5 freed element types without setting a
   hash/equality contract, iteration order, or collision policy.
   The ratified design decision of 2026-12-24 (point 15) closes it: the builtin
   `Hash` + `Equal` contracts, deterministic insertion order, identity always
   decided by `Equal` (the hash only picks a bucket, so a collision and a
   bad manual `Hash` implementation are logic bugs, never
   memory-unsafe). `Set`/`Map`/`Queue` storage/literals/methods were accepted
   natively at the 2026-12-24 integration gate and their five labels rose to
   [diterima compiler]; the remaining `Unit` position conflict was closed by the
   ratified design decision of 2026-12-24 (`Unit` builtin `Hash`+`Equal`,
   point 11 finished).
7. **[conflict] The `of` surface form.** Generic `of` excepted by ratified design decision
   2026-12-20: it may be used with adjustment to the current design, but
   the adjusted form is a still-open design decision. It is not pinned rejected
   and its form is not invented here; the MIR render `Result of T, E`
   is an internal representation, not surface.
8. **[conflict] Byte surface and `Char` iteration.** Decided:
   `scan byte over text`, the `Str` byte-range view, and the absence of byte-position
   methods on text (point 12). Not yet decided: a scalar iteration surface
   producing `Char`, and whether a separate explicit byte view
   is still needed beside the `Str` byte range. An unknown method
   on `Span`/`Str` is a generic error tutoring `span`/`try_span`
   from the owner, scan, and range view.
9. **[conflict] The raw/foreign type catalogue.** Catalogue names such as `Addr`,
   `RawPtr`, `RawMut`, and `OwnedCStr` appear in the inventory/PRD section 15
   without normative semantics in PRD section 22; the only raw type a
   `foreign c` signature names today is `raw CStr`: the
   `as_c_str()` borrowed-parameter direction ->
   `Result[raw CStr, CStrError]` was decided 2026-12-26 and is
   native confined to raw/foreign, while `raw CStr` return and
   `OwnedCStr` stay rejected by name (foreign-result ownership/nullability
   not yet decided). `Fn`/`Tuple`/`Self` were already
   sealed behind their written forms (`fn(A) -> R`, `(A, B)`, contract/
   `implements` context) on 2026-12-21 and are not type names a
   user can write.
10. **[conflict] Live builtins not yet ratified in writing.**
    `starts_with`/`ends_with`/`contains`/`is_empty` on text and
    `print`/`println` live and are tested in today's dispatch slice, but
    the PRD has no method inventory ratifying their names and
    semantics; their implementation audit is in
    [`docs/compiler/builtin-methods.md`](../../docs/compiler/builtin-methods.md),
    which is explicitly not ratification evidence. Other registered methods
    without a ratified contract (e.g. `Vec.truncate`/`clear`/`reserve`)
    stay staged and rejected by name. This document raises no builtin
    into normative semantics.
11. **[resolved 2026-12-24] `Unit` in `Set`/`Map`/`Queue`.** Formerly an
    open conflict: the 2026-12-24 decision text (point 15; the PRD's final
    section) stated `Set` `Unit` elements rejected by name and `Unit`
    in `Map`/`Queue` staged, while the compiler ran
    `Queue[Unit]`/`Map[K, Unit]` values natively and rejected
    `Set[Unit]`/`Map[Unit, V]` keys only through the
    `Hash`/`Equal` gate. The author closed it 2026-12-24 with option (c):
    `Unit` gets builtin `Hash`+`Equal` — one fixed constant
    hash for every `Unit` value, equality always `true`, without
    reading zero-size element memory. So `Set[Unit]` is legal (at
    most one element; a second insert an ordinary duplicate), `Map[Unit, V]` is
    legal (exactly one key; insert replaces the value, the old value returns as
    must-use `Maybe[V]`; remove then insert again like any other key),
    `@derive(Hash, Equal)` on a shape with a `Unit` field is legal (that field
    contributes the constant hash and `true` equality), a generic bound
    `with T: Hash`/`T: Equal` instantiated at `Unit` is legal, and
    `Queue[Unit]`/`Map[K, Unit]` values stay native as they are.
    `Float` stays not a key. Evidence: fixture
    `revise_smq_unit_hash_equal.cat` exact debug+release beside
    `revise_smq_unit_elements.cat`, changelog
    `2026-12-24-unit-hash-equal.md`.
12. **[resolved 2026-12-25] Non-`Unit` zero-size elements in
    collections.** Formerly a staged bound: `Arena[Empty]` (and
    `Anchor`/`Maybe[Empty]`) worked natively, while
    `Vec`/`Array`/`Span`/`Set`/`Map`/`Queue`/`Pool[Empty]` were
    rejected by name in admission because zero-size element layout
    was not yet ratified (changelog
    `2026-12-24-queue-zero-size-element-staged.md`, options
    (a)/(b)/(c) for the maintainer). The author closed it 2026-12-25
    choosing the refined option (a) — "keep the dummy for now,
    prove the semantics, the no-allocation optimization follows":
    zero-size types size 0/alignment 1 legal in every
    container and generics, `@derive(Hash, Equal)` fixed constant/
    `true` on par with `Unit`, an internal 1-byte dummy slot with
    one stride source (not layout/ABI, unique address not a
    promise), the count-only no-allocation optimization to follow without
    changing semantics, `foreign c` stays closed (point 16).
    Evidence: fixture `revise_zero_size_containers.cat` exact
    debug+release + OOM fault injection, changelog
    `2026-12-25-zero-size-containers.md`.
