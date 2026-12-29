# Integrasi56 audit: helper-arg and nested bound-result stores exact, alpha packaging source, perf controls — 2026-12-29

Lane audit/perf/docs on integrasi55 (`d44a9f2d`).
Two of the four conservative bound-result keeping
contexts left by integrasi54/55 are now exact —
the proven helper store argument and the store
nested in another keeping bound-result store —
while the pick scrutinee and return forms were
re-probed and stay conservative. The alpha
tarball packaging, previously assembled by hand
outside the repository, now has a source in the
repo that cannot ship a stale commit. No syntax,
appendix, or ledger change.

## Alpha packaging

Validated against the published
`claw-v0.3.0-alpha.2-x86_64-unknown-linux-gnu.tar.gz`
(SHA-256
`9f7ef725e9570b809f376c34ae007dd1df4ac0bebcb63b88163a0d6cf2d436d5`,
unchanged): its `README.md` says "Built from
commit `b84f9c791089461cf5e781238045e33a10247b60`"
(the alpha.1/integrasi46 commit) while its
`BUILD-INFO.txt` correctly names the alpha.2
source commit
`0056264627d918d325ca23aebca9a453c0afa7ef`
(integrasi52, #158), as do the release notes.
The tarball itself is not edited.

Root cause: no packaging source existed in the
repo — README, BUILD-INFO, and the bundled
examples were staged ad hoc, so the README kept
the previous alpha's commit.
`compiler/claw_scripts/packaging/` now holds the
`README.md.in` / `BUILD-INFO.txt.in` templates
(commit and package version are placeholders,
never literals), the bundled `examples/hello.cat`
and `examples/collections.cat` (output verified
exact against the README's expected output), and
`make_alpha_tarball.py`, which renders both files
from one commit value (`--commit`, defaulting to
`git rev-parse HEAD`), refuses a dirty tree, and
verifies the staged and archived copies each name
exactly that commit with no placeholder and no
other 40-hex commit before writing the tarball
and its `.sha256`. `--self-test` renders a
package around a dummy binary and checks the
guard rejects the alpha.2 failure shape (a README
naming a foreign commit): ok, both files name
`d44a9f2d26977364900023aa1fd273e5deb92ce9` in the
self-test run on this lane's basis.

## Bound-result neighbours

Against the integrasi55 binary, the helper-arg
form (`stash_old(bags.replace(0, Bag { fs:
vec[m] }), ref mut olds)`), the nested form
(`val old = bags.replace(1, bags.replace(0, Bag
{ fs: vec[m] }))`), the pick-scrutinee form, and
the return form each rejected CAT0202 (the
pick scrutinee also CAT0201: an owned choice
payload cannot be picked from a temporary, so
that form is only reachable with a plain payload
that carries no guard). No false accept was
found in the accepted neighbours: bind-then-pick
with the table removed, push-argument into an
inner-scope or parameter container with the
carrier escaping, and bind with the carrier
returned all stay rejected.

Root, helper-arg: `markHelperSiblingTransfer`
already proved the callee stores its argument
into a `ref mut` parameter place by a keeping
growth store and never drops, extracts, or
escapes it; it now returns that proven target
root, and the call site registers a bound-result
store nested in the argument against it exactly
as `olds.push(bags.replace(...))` registers its
receiver root, so the guard retargets to the
container and clones to the helper's target once
the call is checked. Forwarding, target-first
argument order, a method store (`shelf.add(...)`),
a Map-insert `Maybe` argument, an aggregate
argument, and a second sequential store after
the helper store all run exact. An unproven
helper (drops or conditionally stores the
element) registers nothing and keeps the move
conflict; popping or assigning over the helper's
target or the container, and the target dropping
in an inner scope before the carrier's last use,
stay exactly one CAT0202 each.

Root, nested: the inner store retargeted its
guard to the container while the outer value
argument was checked, after the outer receiver
exemption was decided, so the outer deferred
receiver borrow conflicted with that guard. When
the outer store is itself a keeping bound-result
store and its value argument collects an inner
bound-result store into the same container root,
the outer receiver node is now exempt from the
stored-element guards on that root — the outer
store keeps the inner handed-back element in the
container and hands its own old element to the
same keeping place the guard already clones to,
exactly as a sequential second store does.
Bind, push-argument, triple-nested, helper-kept,
and branch-tail forms run exact; a consuming
outer result, popping the container or the
handed-back element, and assigning over a
container element stay exactly one CAT0202 each.
A value shape outside the bound-store grammar
(a helper call result) collects no inner store
and keeps the conflict. One false accept was
found and closed inside this slice before it
landed: the outer store's argument registration
retargeted the inner store to the container and
applied its pending guard transfer there, so the
keeping place never took the guard and popping
it before the carrier's last use passed.
Registration is now outermost-wins — an inner
context neither retargets, applies, nor
unregisters a target it did not create — and the
pop-keeping-place forms reject exactly one
CAT0202 again, as the bad fixtures pin.

## Fixtures

One native legal fixture (helper direct,
forwarding, target-first, method, Map insert,
aggregate, second store; nested bind, push,
triple, helper, branch tail; exact debug and
release) and ten check-fail fixtures, each
exactly one `error[CAT0202]` (helper pop target,
pop container, dropping helper, conditional
helper, inner-scope target, assign over target
element, nested pop container, pop handed-back,
consuming nested result, assign over container
element).

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`), basis
integrasi55 binary vs this lane's, both
clang-18-built, min/median of 7 release builds
and 9 runs in each order (load ~2-6 from a
parallel lane, so this is a control, not a
speedup claim): hello release build 32.7/33.3
and 31.2/31.7 ms basis -> 33.3/34.5 and
30.1/31.0 ms after; depth200 `check` 198.4/199.8
and 201.5/210.3 -> 197.3/212.6 and 199.5/205.4
ms, `build` 733.4/745.7 and 768.4/861.6 ->
786.9/816.6 and 806.6/862.9 ms, `build
--release` 2074.8/2170.6 and 2061.0/2149.3 ->
2133.9/2175.7 and 2167.5/2208.3 ms — order and
load dominate, no compile regression separable
from variance. Release binaries identical in
size basis and after: hello 6,104 B, depth200
17,744 B, Map 8,440 B, Queue 7,416 B, with
identical stdout (`42`, `9999900000`,
`19999900000` + `0`; depth200 is a compile-time
control whose runtime overflows by design on
both). Runtime release: Map 100k insert+get
8.5/9.0 and 8.6/8.9 ms basis -> 8.9/9.3 and
8.8/9.6 ms after, Queue 200k push+drain 2.2/2.4
and 2.1/2.3 -> 2.2/2.3 and 2.1/2.2 ms. Runtime
codegen is untouched; the change is a frontend
proof extension only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3 (205 steps, plus an incremental
  rebuild for edits made while it ran).
- Frontend suite full: `[frontend/pass] 1912
  counted cases` rc=0 (1901 basis + 1 legal + 10
  bad i56); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i56 fixture exact debug and `--release`
  (55 stdout lines).
- ctest subset 5/5 (mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate).
- Packaging `--self-test` rc=0; a real packaging
  run on this dirty lane tree is refused as
  designed; the published alpha.2 tarball
  SHA-256 is unchanged.

## Honest residual

- A bound-result store kept by a pick scrutinee
  (plain payload only; owned is CAT0201 by
  design) or by a return stays conservative
  CAT0202: the handed-back element's guard makes
  the return an escape of the carrier's owner,
  even when the carrier's last use precedes the
  return.
- A helper store whose target is the bound
  store's own container (`stash_old(bags.replace(
  ...), ref mut bags)`) stays conservative
  CAT0202; the direct `bags.push(bags.replace(
  ...))` form is exact.
- Closure-literal sibling stores stay
  conservative CAT0202; a sequential second claim
  and a claim re-entered through recursion still
  compile and panic by the take-once contract,
  unchanged.
- The published alpha.2 tarball still carries the
  stale README commit; only future packages built
  from `compiler/claw_scripts/packaging/` are
  guarded. Correcting the published artifact or
  its release notes is the maintainer's call.
