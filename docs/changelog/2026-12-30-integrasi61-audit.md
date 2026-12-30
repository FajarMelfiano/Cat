# Integrasi61 audit: closure block-body and try_span helper views drop exact — 2026-12-30

Lane audit/perf on integrasi60 (`3cd0c5a6`,
frontend 2008). Adversarial neighbours of the
integrasi58–60 families (discard bindings,
generic helper drops, derived and
wrapped/computed helper views, direct maker
helper stores, bound extraction, helper
branch/compute stores) across loop/scan/closure
capture/generic/`share` module/method
dispatch/try/pick nesting/aggregate forms, with
`check` vs `build` vs `mir-check` parity, found
one false-accept family, fixed with fixtures.
No syntax, appendix, or ledger change.

## False accept: block-body closure and try_span views

Against the integrasi60 binary, each of these
passed `check`, `mir-check`, and native `build`
while the carrier reads after the drop: a helper
overwriting the intermediate container's
element through a view a local closure's block
body hands back (`val mk = || -> { return
kept.span() }; var v = mk(); v[0] = value`,
plain, generic, parameterized, immediately
called, and branch-defined forms, a view bound
inside the block and returned, and a branch
return), through an alias copy of a
span-returning closure (`val mk2 = mk`), and
through a `try_span` wrapper picked and rebound
(`pick kept.try_span(0, 1) { Some(view) { var v
= view; v[0] = value } }`, plain and generic),
including a `try_span` wrapper returned by a
local closure. The expression-body closure form
and the direct `span()` form already conflicted
after integrasi60.

Root: the helper-drop walk judged a closure
only by its expression body or its block tail
expression, never by a `return` inside the
block or a view bound locally in the block and
handed back; an alias copy of a remembered view
closure was not remembered; and `try_span` was
missing from the derived-view method set, so
its picked payload never aliased the element
(the bound and forwarded `try_span` forms were
already rejected by another check).

Fix: the walk judges a closure by every return
path of its block body, tracking the block's
own derived bindings (view, wrapper, and view
closure, removed again on exit) and nested
branch/loop/scan/pick/try returns; a nested
closure's returns stay its own. An alias copy
of a view closure is remembered as one.
`try_span` joins `get_mut`/`try_get_mut`/`span`
as a derived view. View reads with the carrier
live and assigns after the carrier's last call
stay exact.

Neighbours re-probed and already exact on the
basis: discard of a tuple/shape/scan/pick-
wildcard/capture-closure maker, span and
wrapper parameters (plain and generic), a
helper- or method-returned span/slot, tuple and
Array storage of a view (rejected by the type
rules), scan forwarding of an element, a bound
extraction followed by a helper overwrite, a
try-statement Arena `try_get_mut` payload
assign, and `if`/`pick` bind-then-tail spans.
Direct temporary span index assigns are
rejected by the mutable-storage rule.

## Fixtures

One native legal fixture (closure block-body,
closure-alias, and picked `try_span` view reads
with the carrier live; assigns through each
after the carrier's last call; exact debug and
release, 11 stdout lines) and eleven check-fail
fixtures, each exactly one `error[CAT0202]`
under `check`, `mir-check`, and native `build`
(closure block return plain/generic/
parameterized/immediate/branch-defined, block
bind-and-return, branch return, closure alias,
`try_span` pick plain/generic, closure-returned
`try_span`). All eleven passed `check` on the
basis binary.

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`),
basis integrasi60 binary vs this lane's, both
clang-18-built, min/median of 6 interleaved
builds in each order and 9 runs: hello `build
--release` 31.4/49.7 ms basis -> 30.6/33.5 ms
after; depth200 `check` 195.7/247.0 ->
195.0/225.9 ms, `build --release`
2043.6/2178.2 -> 2112.1/2208.8 ms, Map `build
--release` 69.2/70.5 -> 68.1/69.5 ms, Queue
`build --release` 43.4/44.3 -> 42.5/44.1 ms —
within run-to-run variance under parallel-lane
load, no compile regression separable from
load and no speedup claimed. Release binaries
identical in size basis and after: hello
6,104 B, depth200 17,744 B, Map 8,440 B, Queue
7,416 B, with identical stdout (`42`,
`9999900000`, `19999900000` + `0`; depth200
aborts on its overflow panic in both). Runtime
release: hello 1.03/1.15 -> 1.00/1.07 ms, Map
100k insert+get 8.05/9.05 -> 8.41/8.71 ms,
Queue 200k push+drain 1.99/2.06 -> 2.01/2.04
ms. Runtime codegen is untouched; the change
is a frontend proof correction only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2020
  counted cases` rc=0 (2008 basis + 1 legal +
  11 bad i61); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i61 fixture exact debug and `--release` (11
  stdout lines).
- `mir-check` suite rc=0 including the i61
  fixture (definite=0); parity: all eleven bad
  fixtures fail with the same single CAT0202
  under `check`, `mir-check`, and native
  `build`, where all eleven passed `check` on
  the basis.

## Honest residual

- `try_span` forms another check already
  rejected (bound, forwarded, `if`-tail, field
  pop through the picked view) and a forwarded
  closure block-body view now also take the
  helper-drop report, two `CAT0202` in total;
  the eleven pinned forms above report exactly
  one. Same shape as the integrasi60 residual.
- A closure block body that binds a derived
  view under a name shadowing an outer alias
  and returns a disjoint view stays
  conservative `CAT0202` (the walk is
  name-based, not flow-based), unchanged in
  kind from integrasi59/60.
- Assigning over a bound `insert` result and
  the other integrasi60 conservative families
  are unchanged; this lane only closed the
  false-accept family above.

## Union note (integrasi61 residual + audit)

In the union the eleven bad fixtures above
passed `check`: not a compiler conflict. Their
replace chain (`bags = [false]`,
`bags2 = [true]`,
`old = bags2.replace(0, bags.replace(0, Bag {
fs: vec[m] }))`) leaves the guarded maker `m`
in `bags[0]`; the inner replace hands back the
known-harmless `false` element, which is what
lands in `bags2[0]`, so the helper overwrite
of `bags2` drops the harmless element and
`f()` after it is exact. The residual lane's
harmless bound result proves exactly that (the
same proof that repurposed the i53–i60
neighbours); on the audit lane alone the guard
still cloned onto `bags2`, so the fixtures
reported `CAT0202` there. Probes in the union:
the original chain is exact for direct,
expression-closure, block-closure, and
`try_span` helper forms alike, overwriting
`bags` instead rejects exactly once, and the
original program builds and prints `true` /
`true`.

The eleven fixtures are therefore repurposed
the same way as the older neighbours: `m`
starts in `bags[0]`, the inner replace hands
the guarded element back and it lands in
`bags2[0]`, so the helper overwrite drops `m`
while `f()` is read after it. Each again
reports exactly one `CAT0202`; no compiler
code changed in the union fix.

Union gate: rebuild rc=0 (no work, no code
change); frontend full
`[frontend/pass] 2036 counted cases` rc=0
(2008 basis + 16 residual + 12 audit);
native direct full rc=0; `mir-check` suite
rc=0; parity: all eleven repurposed fixtures
exactly one `CAT0202` under `check`,
`mir-check`, and native `build`; `run_all`
full rc=0 (`All C@ test suites passed
successfully!`, coverage-fuzz skipped loudly,
`CLAW_FUZZ_EXE` unset).
