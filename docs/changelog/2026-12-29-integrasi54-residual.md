# Integrasi54 residual: branch-tail bound-result stores — 2026-12-29

Lane residual on top of i53 (`afbae481`, frontend
1882 counted cases) plus the i54 docs-English ledger slice.
Probes before the fix, against the i53-behaviour
binary: a bound-result store whose result an
`if`/`pick` branch tail value handed to a keeping
place false-rejected CAT0202 in every keeping
context — a direct bind (`val old = if c {
bags.replace(0, Bag { fs: vec[m] }) } else {
... }`), an assign, a place assign
(`holder.old = if c { ... }`), a keeping `push`
argument, a pick-expression branch, and an
aggregate nested in a branch (`vec[bags.replace(
...)]`) — where the direct and aggregate forms
were exact since integrasi53.

## Root

`collectBoundStoreCalls` walked only the aggregate
grammar (the call itself, a shape/tuple/array
literal, a one-payload wrapper), so a store under
a branch was never registered in
`boundStoreTargets` and `markStoredSiblingTransfer`
kept the ordinary move conflict. The walk now
also descends into the tail value of an `if` or
`pick` branch: the handed-back element moves
straight from the branch tail into the keeping
place, exactly as the direct form does, and no
statement after the tail can consume it first.
The condition, the pick scrutinee, and non-tail
branch statements stay outside the grammar: a
store there drops or hides the handed-back
element before the carrier's last use and keeps
CAT0202. Registration and application share the
one walk, so bind, assign, place assign, and
keeping-store-argument contexts all gain the
branch form together, and the guard retargets to
the container and the keeping place exactly as
before.

## Fixtures

One native legal fixture (branch-tail bind,
assign, place assign, push argument,
pick-expression branch, nested aggregate,
`try_push` and Map `insert` branch tails, a
nested branch, and a carrier call in the other
branch; exact debug and release) and six
check-fail fixtures, each exactly one
`error[CAT0202]` (popping or assigning over the
handed-back element, popping the container, a
non-tail branch store, a condition store, and a
keeping place that drops inside a loop before
the carrier's last call). No syntax, appendix,
or ledger change.

Gate: product build rc=0 with clang++ 18.1.3
(restored after a VM-reset toolchain drift) +
LLVM SDK 23.1.3, and rc=0 with the SDK clang++;
frontend suite full 1889 counted cases rc=0 with
both binaries (1882 basis + 1 legal + 6 bad);
native direct suite full rc=0 (SDK binary),
including the i54 legal fixture exact debug and
`--release`; MIR suite rc=0; ctest subset 5/5
(mir-analysis, syntax-form-inventory,
frontend-inventory-audit, diagnostic-quality,
property-fuzz-gate, the 922-case deterministic
fuzz gate); full doc tests rc=0 including the
PRD doc-test step (83 feature-status tests,
appendix 198 = 127N/6C/63R/2?).

Residual, honest: a bound-result store kept by a
pick scrutinee, a return, or a proven
helper/method store argument stays conservative
CAT0202 (an owned-payload pick from a temporary
is CAT0201 by design, so the scrutinee form is
only reachable with a plain payload); closure
sibling stores stay conservative CAT0202; a
sequential second claim and a claim re-entered
through recursion still compile and panic by the
take-once contract, unchanged.
