# Integrasi62 residual: field-container exact counts, helper loop/scan skip, closure capture parameter, shadowing disjoint view — 2026-12-30

Lane residual on integrasi61 (`1f98eba6`). The
integrasi61 residual list named four conservative
families: the exact element count tracking root
bindings only (a field container dropped or
reassigned after an emptying extraction stayed
conservative), a `skip` inside a helper loop/scan
store and a scan over a parameter or a counted
place, a closure capturing a parameter beside the
store, and two double-diagnostic shapes (a bound
`try_span` view assigned through in a helper, a
shadowing closure/bind/rebind view in a helper).
Probing the basis binary confirmed every
false-reject; the dangerous neighbours stayed
rejected. No syntax, appendix, or ledger change.

## Exact counts and guards per place

A binding now tracks proven exact element counts
per place (root, field container, nested place,
every-element and literal-index steps), proven
from literals, `Array[T, N]` types, shape/tuple
literals, `default()`/`new()`, `clone()`/whole
`span()`, wrapper payloads, and branch agreement,
and updated by counted stores/extractions at that
place. A mutation ends the counts at and under
its place; a disjoint sibling field's count
survives. The stored-element guard likewise names
its container place inside the ultimate root, so
assigning a disjoint field (`shelf.other`) beside
a guarded `shelf.bags` is exact, an emptying
extraction from one field erases exactly that
field's guard (a sibling field's guard for the
same carrier survives the root's scope drop), and
a harmless bound insert/replace in a field
container assigns over its result exactly.

## Helper loop/scan skip and counted scans

The helper-store proof now collects `skip` and
fallthrough states and re-enters the loop/scan
body with them (a fixpoint over proof states,
including local exact counts): a skip or
fallthrough before the store stores on a later
pass or never returns, and a skip after the store
rejects on re-entry. A scan over a known count
unrolls per element with the literal item/index
value deciding plain conditions, so skipping an
early element stores on a later one and skipping
the last element is an exit that must already
have stored. The count may come from a literal, a
range, an `Array[T, N]` parameter or place, or a
local/field place whose exact count the walk
proved from counted operations in the body; a
side expression ends the counts it could mutate.
An if-expression without an else block falls
through unchanged on the false path instead of
failing the proof.

## Closure capture parameter beside the store

A side closure beside the store may capture a
parameter place: the capture alone is not the
danger, the target scan still decides a capture
of the target, and a call-site alias of the
captured parameter with the target keeps the
ordinary borrow conflict. A closure parameter
still never registers as a side closure, and a
closure calling a captured `fn` parameter stays
rejected.

## Shadowing disjoint view and one diagnostic

The helper-drop walk scopes shadowing: a closure
block, inner block, scan item, pick binding, try
name, or closure parameter that rebinds a view
name to a disjoint place no longer inherits the
outer derived view, and a rebind to a disjoint
view clears the derived mark; a shadowing derived
view stays rejected. A body that provably drops
no element derived from a guarded `ref mut` input
records that input as proven non-dropping, so the
argument borrow and the MIR gate treat it as
destroying nothing, exactly as a growth store's
receiver. A bound `try_span` view assigned
through in a helper now reports exactly one
`CAT0202` (the helper-drop report covers the
provenance-parameter restatement at the same
call).

## Fixtures

One legal native fixture
(`revise_i62_residual_native.cat`, 39 stdout
lines, exact debug and `--release`) covering the
field-container, loop/scan skip, counted scan,
closure-capture-parameter, and shadowing disjoint
forms, registered in the frontend, native direct,
and mir-check harnesses. Nine bad fixtures, each
exactly one `CAT0202`: a field container still
holding the guarded element, consuming the
keeping place, dropping a root whose other field
still guards, a second field insert's guarded old
element, a scan skip on the last element, a scan
over a `Vec` parameter, a closure calling a
captured `fn` parameter, a bound `try_span` view
assigned through, and a shadowing derived view.
No fixture was deleted.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2046
  counted cases` rc=0 (2036 basis + 1 legal +
  9 bad i62).
- Native direct suite full rc=0, including the
  i62 fixture exact debug and `--release`
  (39 stdout lines).
- Mir-check suite rc=0, including the i62
  fixture.

## Honest residual

- A scan over a `ref Vec` parameter (or any place
  of unknown count) stays conservative: the body
  may run zero times, and the proof is body-local,
  so a nonempty call site does not prove it.
- A forwarded `try_span` wrapper, a bound wrapper
  from an if-tail, and a closure-block forwarded
  view assigned through in a helper still report
  two `CAT0202` (one in the helper body, one
  helper-drop at the call); only the direct bound
  form is exactly one.
- A closure capturing the stored value beside the
  store still reports two `CAT0202`, and a
  loop/scan skip after the store reports the
  body's `CAT0201` use of the possibly moved value
  beside the call-site `CAT0202`.
- Nested field assignment (`outer.shelf.bags =
  vec[]`) remains the staged `CAT0112` syntax
  rejection, untouched by this lane.
