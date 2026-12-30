# Integrasi62 audit: other-element helper stores drop exact — 2026-12-30

Lane audit/perf on integrasi61 (`1f98eba6`,
frontend 2036). Adversarial neighbours of the
integrasi61 families (closure block-body and
`try_span` helper views, emptied-container exact
count, exactly-once helper loop/scan, harmless
bound result) across alias/forward/generic/
method/branch/pick/loop/scan/cross-module
`share` forms, with `check` vs `build` vs
`mir-check` parity, found one false-accept
family, fixed with fixtures. No syntax,
appendix, or ledger change.

## False accept: another element stored beside the value

Against the integrasi61 binary, each of these
passed `check` and `mir-check` (and native
`build` where probed) while the carrier reads
after the drop: a proven helper that also
stores another element beside the guarded
value. A bound `replace`/`insert` of the other
element hands back an old element that may be
the guarded one — already stored in the
container, or the value just stored and
replaced back out (`holder = kept.replace(0,
bag); return kept.replace(0, empty)`, plain,
forwarded, exactly-once loop/scan, and method
forms, and the same-key Map `insert` form even
into a proven-empty Map) — and assigning over
that returned old element dropped it. Keeping
the other store's old element in a parameter
place instead (`holder = kept.replace(0,
empty)` before the value store) dropped it the
same way on assign over the holder. A growth
store of another element after the value store
(`kept.push(bag); kept.push(empty)`) broke the
exact count the other way: the count claimed
one element, a pop took the other element, and
reassigning the container dropped the guarded
one; a growth store beside a proven extraction
claimed the extraction emptied the container
the same way.

Root: the helper-store proof admitted
other-element stores beside the value store,
but its summary described only the value
store — the handed-back classification, the
parameter-place keeping place, and the exact
count effect all ignored the other store, so
no guard cloned onto its old element and the
count update applied the value store's own
effect alone (including the proven-empty
harmless verdict).

Fix: an other-element store into a parameter
place marks the proof's count unproven (the
caller clears the exact count and never marks
the bound result harmless), and a bound
`insert`/`replace` of the other element
classifies its result as a handed-back old
element, returned or bound-then-returned,
directly or through a forwarding helper, so
the guard clones onto the keeping place
exactly as the value store's own old element
does. Keeping that old element in a parameter
place beside the value's own handed-back
result stays conservative (the summary carries
one keeping place; cloning to the wrong one
would be worse). A bound store into a
body-local container and a `try_push` of
another element hand back no guarded element
and stay exact, as do keeping the old element
intact with the carrier live and assigning
over it after its last call.

Neighbours re-probed and already exact on the
basis: closure block-body views nested,
loop/scan/pick-returned, aliased in chains and
branches, forwarded plain and generic, and
stored in a shape/vec (rejected by the type
rules); `try_span` views in loop/scan, forwarded
plain and generic, aliased, and branch-tailed;
exactly-once stores over empty/reversed literal
scans, conditional and skip bodies, and nested
loops; exact-count branch/scan/loop/helper
growth before an extraction; harmless-index
assign/span/helper mutation; bound-result
forwarding plain, branch, and through a
container; generic, branch, different-container,
and cross-module `share` other-element stores
(already conservative, exactly one `CAT0202`).

## Fixtures

One native legal fixture (other-element
replace/insert old elements kept intact with
the carrier live and assigned over after its
last call, a push-other container read and
popped with the carrier live, a local-container
bound store and a `try_push` of another element
assigned over with the carrier live; exact
debug and release, 18 stdout lines) and ten
check-fail fixtures, each exactly one
`error[CAT0202]` under `check`, `mir-check`,
and native `build` (replace/insert other after,
replace/insert other before into a holder,
push-other count, extraction push-other count,
forward/loop/scan/method replace other). All
ten passed `check` on the basis binary.

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`),
basis integrasi61 binary vs this lane's, both
clang-18-built, min/median of 5 interleaved
builds in each order and 9 runs, under heavy
parallel-lane load: hello `build --release`
37.6/67.6 ms basis -> 39.3/74.6 ms after;
depth200 `check` 461.1/620.2 -> 437.8/507.8
ms, `build --release` 5600.7/11091.6 ->
7797.5/11583.0 ms, Map `build --release`
223.8/298.0 -> 278.7/312.5 ms, Queue `build
--release` 122.5/183.2 -> 121.2/186.0 ms —
within run-to-run variance under load, no
compile regression separable from load and no
speedup claimed. Release binaries identical
in size basis and after: hello 6,104 B,
depth200 17,744 B, Map 8,440 B, Queue 7,416
B, with identical stdout (`42`, `9999900000`,
`19999900000` + `0`). Runtime release: hello
1.29/1.32 -> 1.24/1.34 ms, Map 100k
insert+get 8.47/9.70 -> 7.98/8.60 ms, Queue
200k push+drain 2.07/2.24 -> 2.07/2.15 ms.
Runtime codegen is untouched; the change is a
frontend proof correction only.

## Gate

- Product build rc=0 with clang++ 18.1.3 +
  LLVM SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2047
  counted cases` rc=0 (2036 basis + 1 legal +
  10 bad i62); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0
  (`run_llvm_direct_tests.py`, including the
  i62 fixture exact debug and `--release`, 18
  stdout lines; the ctest wrapper timed out at
  its 600 s budget under parallel-lane load
  with no failure reported, the direct script
  then passed).
- `mir-check` suite rc=0 including the i62
  fixture (definite=0); parity: all ten bad
  fixtures fail with the same single CAT0202
  under `check`, `mir-check`, and native
  `build`, where all ten passed `check` on the
  basis.

## Honest residual

- Keeping an other-element bound store's old
  element in a parameter place beside the
  value's own handed-back result stays
  conservative `CAT0202` (one keeping place in
  the proof summary), as do the generic,
  branch, different-container, and cross-module
  `share` other-element forms that were already
  conservative on the basis.
- The exact count is cleared, not recomputed,
  when another element is stored beside the
  value: a later extraction from that container
  keeps its guard even when the other store's
  effect was countable.
