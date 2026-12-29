# Integrasi52 audit: aggregate-literal sibling stores exact, bounded-span void fallthrough fixed — 2026-12-29

Lane audit/perf on integrasi51 (`24dacd51`).
Adversarial claim/carrier/check-build neighbours
of the i47–i51 forms (about 80 probe files
checked against the basis binary, runtime-verified
where a claim could abort), plus measured
depth/binary/runtime controls. The uncommitted
aggregate-store slice left by the previous lane
was verified, completed, and extended; two of
its fixture forms were themselves invalid (a
tuple element in a `Vec`, staged `CAT0113`, and
`try_get_mut` after a sibling alloc, `CAT0202`
in the plain form too) and were replaced with
the exact neighbours. No syntax, appendix entry,
or status change.

## RED proven and root cause

False-reject: a guarded sibling nested in an
aggregate literal argument of a keeping store
(`arena.alloc(BagMap { fs: map { 1: m } })`,
`bags.push(Bag { fs: vec[m] })`, Map insert,
Vec replace/try_push of a shape wrapping it)
rejected `CAT0202` where the plain store and the
direct binding literal were exact. Root:
`markStoredSiblingTransfer` only retargeted a
plain ident argument; the aggregate grammar the
assign form already proved
(`collectGuardedElements`) was not shared with
the call-store form. The same gap sat in the
proven-helper store both ways: handing the
aggregate to the helper (`stash(Bag { fs:
vec[m] }, ref mut bags)`, a method store
`shelf.add(Bag { fs: vec[m] })`) and wrapping
inside it (`bags.push(Bag { fs: vec[m] })` in
the helper body) rejected where the plain helper
store was exact.

Check/build parity false-accept: a void helper
ending in a bounded-span store
(`var view = ints.span(0, ints.len());
view[0] = 9`, and the `replace` form) passed
`check` and `build`, then aborted at runtime
with the span bounds defect on the success path.
Root: the LIR defect block follows the entry
block, its predecessor edge is the bounds
check's fail edge inside that block, and the
builder's fallthrough rule read that edge as
the block's own exit, branching into the defect
instead of returning.

## Fix

The aggregate grammar is one shared collector:
every guarded element an aggregate literal moves
retargets its guard to the container for the
direct keeping store, the proven-helper store
(call-site aggregate and in-body wrapping, the
latter moving the value exactly once with no
other ident leaf, call, projection, capturing
closure, or unproven Map/Set keys), and the
method store, exactly as the assign form does.
A value shape outside the grammar keeps the
ordinary move conflict. The builder never
branches into a defect block on fallthrough; a
void body ending in a bounded span/replace
returns.

## Fixtures

Native exact debug and `--release`:
`revise_i52_aggregate_store_sibling_native`
(alloc of a Map/Vec/field shape, push, Map
insert, Vec replace/try_push of a shape, helper
take/wrap and method store, bounded-span and
replace stores at the end of void helpers;
35-line identical output). Bad `CAT0202`:
pop, whole-element assign over, Map remove,
Arena reset, and helper-take/helper-wrap/method
pop of the stored aggregate before the carrier's
last call.

## Negative probes (no hole)

Claim: generic-accessor wrappers
(Vec/Array/tuple/Outer/Maybe/Result), accessor
chain, plain Maybe/Result return, plain-accessor
Maybe, and method fn return, each claimed twice
with both handles live — all `CAT0202` at the
basis. (Sequential claims after the first
handle's last use still compile and panic by the
take-once contract, unchanged.) Carrier:
try_alloc/Set-insert/call-result stores, Map
literal duplicate or variable keys, clear/whole
assign/helper pop/scan pop/insert-duplicate/
assign over the stored aggregate — all
`CAT0202` (clear and Set-of-shape reject by
their own named codes). Conservative parity
unchanged: unbound replace/insert/try_push
results, consuming the handed-back element or
the replaced old element before the carrier's
last call, `try_get_mut` after a sibling alloc,
and index-receiver push reject in plain and
aggregate forms alike.

## Perf controls (measured, no change)

Interleaved basis/after under parallel-lane
contention (load 3–7), min/median of 7:
depth200 `check` 0.584/0.798 s basis ->
0.432/0.679 s after, `build` 2.881/3.300 ->
2.327/3.582 s, hello release build
0.167/0.199 -> 0.196/0.206 s — no compile
regression visible under contention. Binary:
hello release 6,104 B and depth200 release
17,744 B, identical both. Runtime release
min/median of 9, stdout verified: Map 100k
21.8/80.8 ms (contended; 9.1/9.7 ms in the
quieter first pass), Queue drain 200k
5.8/8.7 ms (2.4/4.2 ms quieter). Runtime
codegen is untouched except the fallthrough
branch target.

## Gate

- Product build rc=0 (clang++ 18.1.3 restored
  via apt, LLVM SDK 23.1.3).
- Frontend suite full: `[frontend/pass] 1855
  counted cases` rc=0 (1847 basis + 1 legal +
  7 bad i52).
- Native fixture exact debug and `--release`,
  identical 35-line output; basis binary rejects
  its aggregate forms `CAT0202` and aborts the
  bounded-span helper (exit 134).
- ctest subset rc=0: mir-analysis,
  syntax-form-inventory,
  frontend-inventory-audit, diagnostic-quality,
  property-fuzz-gate (5/5).

## Honest residual

- Unbound bound-result stores and consuming the
  handed-back/replaced element before the
  carrier's last call stay conservative
  `CAT0202`, plain and aggregate alike.
- `try_get_mut` of the slot holding a guarded
  sibling stays `CAT0202` (shared `try_get` is
  exact); slot identity is not statically
  distinguishable, as recorded in i51.
- Tuple elements embedded in a container stay
  staged `CAT0113`.
