# Integrasi54 audit: branch bound-store neighbours exact, perf controls — 2026-12-29

Lane audit/perf on integrasi53 (`afbae481`) plus
the i54 docs-English ledger and branch-tail
bound-result residual slices. Adversarial
neighbours of the branch-tail form (probes checked
against the i54 binary, runtime-verified where a
form could abort), plus measured depth/binary/
runtime controls. No syntax, appendix entry, or
status change; no compiler code change in this
slice.

## Neighbour probes (no hole)

Legal, exact at runtime: a bound-result store in
both branches into the same container (two
siblings, two carriers read after), a carrier
call in the storing branch before the tail store,
and a `Some(...)` wrapper around the branch-tail
store. Each keeps the guard on the container and
the keeping place, and the handed-back element
reads exact after the carrier.

Rejected, exactly one `CAT0202` each: consuming
the handed-back element through a helper call
before the carrier's last call, and assigning
over the container element (`bags[0] = ...`)
after the branch store. The residual fixtures
cover the same boundary from the other sides
(pop/assign-over the keeping place, pop the
container, non-tail and condition stores, a
keeping place dropping inside a loop).

Owner reassign after a sibling store
(`text = "wxyz".to_string()` after the direct
integrasi53 store and after the branch-tail
store alike) is accepted in both forms and the
carrier reads the pre-assign buffer exact, also
with a 100-byte heap string under allocation
pressure; the no-store form rejects CAT0202.
This is pre-existing behaviour, identical in the
direct and branch forms, recorded here as an
observation, not a new claim: the probe shows no
observable stale read, and no proof beyond the
probe is claimed.

Residual forms re-confirmed conservative: a
bound-result store kept by a proven helper store
argument (`stash_old(bags.replace(...), ref mut
olds)`) still rejects CAT0202, a closure-literal
sibling store still rejects CAT0202, and a pick
scrutinee bound-result store rejects CAT0202
with CAT0201 (an owned choice payload cannot be
picked from a temporary), so the scrutinee form
is only reachable with a plain payload. A
call-result sibling store (`makers.push(
make_maker(ref text))`) already runs exact.

## Perf controls (measured, no codegen change)

Recreated controls matching the integrasi53
stdout (`9999900000`, `19999900000`), min/median
of 7 builds and 9 runs on a quiet machine (load
~1.5, against load 1–9 in integrasi53, so this
is a control, not a speedup claim): depth200
`check` 29.7/32.3 ms, `build` 78.1/83.6 ms,
`build --release` 79.8/81.7 ms, hello release
build 29.5/30.5 ms. Release binaries identical
in size to the integrasi53 controls: hello
6,192 B, depth200 6,104 B, Map 8,440 B, Queue
7,384 B. Runtime release: Map 100k insert+get
7.9/8.7 ms, Queue 200k push+drain 2.5/2.7 ms.
Runtime codegen is untouched; the residual
change is a frontend proof walk extension only.

## Gate

- Product build rc=0 with clang++ 18.1.3
  (restored after a VM-reset toolchain drift;
  `libzstd.a` restored from the local extracted
  package) + LLVM SDK 23.1.3, and rc=0 with the
  SDK clang++.
- Frontend suite full: `[frontend/pass] 1889
  counted cases` rc=0 with both binaries.
- Native direct suite full rc=0 (SDK binary),
  including the i54 branch bound-store fixture
  exact debug and `--release`.
- MIR suite rc=0; ctest subset 5/5 (mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate — the
  922-case deterministic fuzz gate at scale 1).
- Full doc tests rc=0 including the PRD doc-test
  step: summary sync, 83 feature-status tests,
  syntax appendix 198 (127N/6C/63R/2?), diagnostic
  codes, 22 PRD fences classified.

## Honest residual

- A bound-result store kept by a pick scrutinee
  (plain payload only; owned is CAT0201 by
  design), a return, or a proven helper/method
  store argument stays conservative `CAT0202`.
- Closure-literal sibling stores stay
  conservative `CAT0202`.
- A sequential second claim after the first
  result's last use and a claim re-entered
  through recursion still compile and panic by
  the take-once contract, unchanged.
