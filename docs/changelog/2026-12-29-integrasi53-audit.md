# Integrasi53 audit: once-guard polarity, else, and conjunction neighbours exact — 2026-12-29

Lane audit/perf on integrasi52 (`3e7f3d85`, frontend
1868). Adversarial claim/carrier/check-build
neighbours of the i51–i52 forms (about 60 probe
files checked against the basis binary,
runtime-verified where a claim could abort), plus
measured depth/binary/runtime controls. No syntax,
appendix entry, or status change.

## RED proven and root cause

False-reject: the once-guard neighbours of the
integrasi52 Bool guard rejected `CAT0202` where
`if not done { claim; done = true }` was exact —
the else-branch form (`if done { } else { claim;
done = true }`, also in a scan and as an if
expression), the inverted flag (`var go = true;
if go { claim; go = false }`), a conjunction
carrying the flag (`if not done and ready`,
`if ready and not done`), a disjunction else
(`if done or ready { } else { claim; done =
true }`), `done != true` / `done != false` else,
the flag loop (`loop not done { claim; done =
true }`), and the inverted/disjunction guard-stop
(`if not go { stop }` with `go = false`,
`if done or ready { stop }`). Root: the candidate
grammar named only a then-branch `not done` /
`done == false` with a `done = true` assignment,
a `loop go` body, and an `if done { stop }` span,
and the statement checker only pushed the guard
context for a then-branch.

## Fix

One implication rule replaces the three grammars:
a condition implies flag values on a branch (an
ident, `not`, `==`/`!=` against a Bool literal, a
conjunction on the taken branch, a disjunction on
the untaken branch; a name implied both ways is
dropped). A branch, loop body, or guard-stop span
is a once-guard when the value its entry implies
is the flag's declared value and a direct
assignment flips it, under the same whole-function
proof as before (one `var` Bool declaration
outside every loop/scan/closure, exactly one
assignment, no other binding, no mutable borrow,
no closure mention, no skip before the assignment
lands). The forms that can claim again stay
unproven by construction: a disjunction
then-branch and a conjunction else-branch or
guard-stop imply nothing on the claiming branch,
and a reset flag fails the one-assignment proof.
The statement checker pushes the guard context
for an else-branch exactly as for a then-branch;
the if-expression checker already did.

## Fixtures

Native exact debug and `--release`:
`revise_i53_guard_legal_native` (else, inverted,
conjunction both orders, disjunction-else, `!=`
both forms, flag loop, inverted and disjunction
guard-stop; 16-line identical output). Bad
`CAT0202`, exactly one each: disjunction-then,
conjunction-else, inverted-reset, and conjunction
guard-stop guards.

## Negative probes (no hole)

Claim: extractor from Map/Array/tuple/Maybe/
Anchor/Arena/Queue-pop and a generic accessor,
each claimed in a loop — all `CAT0202` at the
basis. Scan proof: growth by insert-shaped
assign, whole assign, shrink-then-grow, Queue/Map
two-element scans, and a field grown by a method
— all `CAT0202`. Carrier: Queue push, Pool alloc,
Anchor, Array, nested Outer push, field assign,
Map nested insert, Maybe/Result, and Vec-literal
aggregate sibling stores run exact (`true true
0`); pop, reset, assign-over (Anchor/Array/field/
whole/Maybe/Map-insert-over), helper pop, and
scan pop of the stored aggregate — all `CAT0202`.
Check/build parity: a bounded-span store ending
an if/else/pick branch or a loop body, a replace
ending a branch, and div/index-assign/overflow
ending a branch all run exact on the success
path. Conservative parity unchanged: closure and
call-result sibling stores, tuple-embedded
aggregate (`CAT0113` family), and Set of a
fn-carrying shape reject in plain and aggregate
forms alike.

## Perf controls (measured, no codegen change)

Basis/after under parallel-lane contention
(load 1–9), min/median of 7 builds and 9 runs,
stdout verified (`9999900000`, `19999900000`):
depth200 `check` 115.8/183.9 ms basis ->
110.5/184.5 ms after, `build` 404.9/532.6 ->
424.6/473.8 ms, `build --release` 429.9/678.3 ->
313.1/494.0 ms, hello release build 192.9/295.9
-> 197.0/206.4 ms — no compile regression
visible under contention (the after binary is
SDK-clang-built, the basis binary clang-18-built,
so this is a control, not a speedup claim).
Binary identical both: hello release 6,192 B,
depth200 release 6,104 B, Map 8,440 B, Queue
7,384 B. Runtime release: Map 100k insert+get
16.6/79.1 ms basis -> 17.3/80.3 ms after, Queue
200k push+drain 4.1/5.4 -> 3.3/6.3 ms. Runtime
codegen is untouched; the change is a frontend
proof generalization only.

## Gate

- Product build rc=0 with clang++ 18.1.3
  (restored after a mid-run VM-reset toolchain
  drift) + LLVM SDK 23.1.3, and rc=0 with the
  SDK clang++; the clang-18 binary passes the
  i53 legal fixture and rejects each bad fixture
  with exactly one `CAT0202`.
- Frontend suite full: `[frontend/pass] 1873
  counted cases` rc=0 (1868 basis + 1 legal +
  4 bad i53).
- Native direct suite full rc=0, including the
  i53 legal fixture exact debug and `--release`;
  the basis binary rejects its else/inverted/
  conjunction forms `CAT0202`.
- ctest subset rc=0: mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate (5/5).

## Honest residual

- Counter guards (`if i == 0`) and a one-iteration
  loop condition (`loop i < 1`) stay conservative
  `CAT0202`, as recorded in integrasi52.
- A sequential second claim after the first
  result's last use still compiles and panics by
  the take-once contract, unchanged; two claims
  inside one guarded branch behave exactly as in
  the integrasi52 then-branch form.
- Closure/call-result sibling stores stay
  conservative `CAT0202`, plain and aggregate
  alike.
