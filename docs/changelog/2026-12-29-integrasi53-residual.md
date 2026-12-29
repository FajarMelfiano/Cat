# Integrasi53 residual: counter once-guards, kept bound-result stores, and spelled owned-field tuples — 2026-12-29

Lane residual on top of i52 (`3e7f3d85`, frontend
1868). Probes before the fix, against the i52
binary: a counter-guarded claim (`var i = 0; loop
i < 3 { if i == 0 { claim } i = i + 1 }`, the
`i < 1` form, and a one-iteration `loop i < 1`)
false-rejected CAT0202; a bound-result store whose
result a keeping place held (`olds.push(
bags.replace(...))`, `holder.old =
bags.replace(...)`, `val olds = vec[
bags.replace(...)]`) false-rejected CAT0202 where
the directly bound form was exact; and an
owned-field tuple spelled in a container, shape
field, or choice payload (`Vec[(fn() -> Int32,
Int32)]`, `Maybe[(Anchor[Int32], Int32)]`)
rejected staged CAT0113 while the inferred form
(`vec[(closure, 1)]`), the Array/Pool element, and
the Anchor payload already ran native exact. A
sequential second claim and a claim re-entered
through recursion compiled and panicked by the
take-once contract, and a claim held live across
the recursive call already rejected CAT0202.

## Roots

Counter guards: the once-guard proof only knew a
Bool flag. It now also proves a counter: one
`var i = <literal>` declaration outside every
loop/scan/closure, exactly one assignment in the
body and it is a fixed nonzero step (`i = i + 1`,
`i += 1`, `i = i - 1`, `i -= 1`), no other binding,
mutable borrow, or closure mention, and a
comparison (`i == 0`, `i < 1`, `i == 1`, an `and`
conjunct) that holds for at most one reachable
value `init + k * step`. The step sits inside the
guarded branch or as a direct statement after the
guard in the same block, with no skip that could
reach a back edge before it lands, so successive
guard evaluations see distinct counter values. The
same proof covers a counter guard-stop (`if i != 0
{ stop } claim; i = i + 1`, an `or` disjunct) and
a counter loop condition whose body runs at most
once (`loop i < 1 { claim; i = i + 1 }`). A reset,
a skip before the step, a nested loop inside the
guard, a two-value comparison, a conditional step,
and a step through a `ref mut` helper stay
CAT0202.

Kept bound-result stores: a `try_push` /
`Map.insert` / `replace` sibling store qualified
only when its result was directly bound, because
the guard must retarget to both the container and
the place the handed-back or replaced element
lands in. That place is now any keeping context:
a direct or aggregate-literal bind/assign
(`vec[...]`, a shape field, a wrapper
constructor), a place assign to a plain owned
local root, or a keeping store argument (`push` /
`alloc`, Map `insert` and `replace` values).
Consuming the handed-back element through a call
argument, popping it, or assigning over it before
the carrier's last call stays CAT0202, as do a
pick scrutinee, a return, and a `try_push` /
`try_alloc` / Set `insert` outer store that can
hand the argument back or drop it. A `val _ =`
result was already exact: the discard binding
drops at scope end, after the carrier's last use
in the probed forms.

Owned-field tuples: the spelled embedding
rejection was the only staged boundary left; the
container, shape, and choice drop glue already
dropped the tuple whole through the inferred,
Array/Pool, and Anchor forms. The CAT0113 gates
(spelled generic argument, shape field, choice
payload) are deleted, and a scan over a plain
closure or plain-closure tuple element now binds
`ref T` like the backend owned-drop test reads it,
instead of passing `check` and rejecting at
admission. Tuple fields themselves stay plain
values, `Anchor[T]`, or an owned `fn` closure; a
tuple key still has no Hash/Equal (CAT0109).

## Fixtures

Ten check-fail fixtures, each exactly one
`error[CAT0202]` (counter reset/skip/nested-loop/
two-values, loop counter skip/two, unbound replace
argument, push-replace pop, field-assign replace
over, tuple scan mutate) and one native legal
fixture (seven counter forms, spelled tuples in
Vec/Maybe/Result/Map/Queue/Arena/shape/choice/
generic, and the three kept bound-result stores;
exact debug and release). The two staged tuple
embedding fixtures are deleted with their gates.
No syntax, appendix, or ledger change.

Gate: frontend 1877 counted cases with both the SDK clang++ and the Ubuntu clang 18.1.3 build against the LLVM 23.1.3 SDK, the native direct suite, the MIR suite, and the ctest subset (mir-analysis, syntax-form-inventory, frontend-inventory-audit, diagnostic-quality, property-fuzz-gate).

Residual, honest: a sequential second claim after
the first result's last use and a claim re-entered
through recursion still compile and panic by the
take-once contract, unchanged and pinned by the
native panic fixtures; a claim held live across
either already rejects CAT0202. A bound-result
store kept by a pick scrutinee, a return, a
branch value, or a proven helper/method store
argument stays conservative CAT0202.
