# Integrasi57 audit: nested bound-result stores guard every intermediate container, two-argument helper stores exact — 2026-12-29

Lane audit/perf on integrasi56 (`2051759a`).
Adversarial neighbours of the integrasi56
helper-arg and nested bound-result stores found
one false-accept family and one false-reject:
a bound-result store nested in another keeping
bound-result store whose container differs from
the inner container left the intermediate
container unguarded, and a proven helper that
stores two arguments kept the move conflict.
Both are fixed with fixtures. No syntax,
appendix, or ledger change.

## False accept: intermediate container unguarded

Against the integrasi56 binary, each of these
passed `check` (and the legal form runs exact)
while the carrier reads after the mutation:
popping, assigning over, or assigning an element
of the outer container in
`val old = bags2.replace(0, bags.replace(0,
Bag { fs: vec[m] }))`, the same pop in the push,
helper, and branch-tail keeping contexts,
popping the middle or outer container of a
triple-nested store across three containers,
removing from a Map outer store, assigning an
element of an Array outer store, popping a
Queue `try_push` outer store, dropping the
outer result (`drop_bag(bags2.replace(...))`),
and the outer container dropping at the end of
an inner scope before the carrier's last call.
Thirteen check-fail fixtures pin the family;
all thirteen passed `check` on the basis.

Root: the inner store's guard retargeted to the
inner container and cloned to the outermost
keeping place, but the intermediate store keeps
the inner handed-back element in its own
container, and no guard ever landed there. The
same-container form was already covered by the
inner container's guard, which masked the gap
until the containers differed. The carrier may
borrow the handed-back element's environment,
so consuming any container on the nesting chain
before its last use must conflict, exactly as
consuming the keeping place does.

Fix, two parts. `applyBoundStoreTransfers` now
also clones the guard to the receiver root of
every intermediate bound-result store whose
value argument nests the transfer's store, so
pop/remove/assign/drop of any intermediate
container conflicts and an inner-scope drop is
caught at scope exit. And a consuming outer
bound-result store no longer registers a nested
bound-result store against its container: only
a keeping outer store (already registered
against its keeping place, outermost wins) or
a growth `push`/`alloc` keeps the nested
handed-back element, so the dropped-outer form
keeps the ordinary move conflict.

## False reject: two-argument helper store

`stash_two(bags.replace(0, Bag { fs: vec[m] }),
Bag { fs: vec[move || || true] }, ref mut olds)`
and the second-argument and both-stores forms
rejected CAT0202 on the basis, while the
one-argument helper store is exact since
integrasi56. Root: the helper proof classified
the other argument's `olds.push(b)` as an
unproven call and the target-mention scan
rejected the second mention of the target. A
keeping growth store drops nothing stored, so
the proof now admits another growth store in
the helper body while it mentions neither the
proven value nor a call that could reach the
container, and the target scan admits it as a
receiver mention whose argument does not mention
the target. Popping the helper target or the
bound store's container stays exactly one
CAT0202 each.

Neighbours re-probed and already exact on the
basis, now pinned in the legal fixture: helper
store to a field target, generic helper, and a
branch-tail helper argument; bound-result store
kept by Queue push, Arena/Pool alloc, Anchor,
Array literal, Maybe wrap, and place assign
(all run exact debug, and the fixture forms
exact in both modes); nested Map-insert outer
store kept intact. Neighbours that stay
conservative, unchanged: a bound-result store
kept by a pick scrutinee, a helper
whose target is the bound store's own container,
closure-literal sibling stores, moving the
keeping container or the handed-back element to
a new binding while the carrier is alive, a
helper store imported through `share` (no body
proof across the module boundary), and a
sequential second claim or claim re-entered
through recursion panicking by the take-once
contract.

## Fixtures

One native legal fixture (nested different-
container bind, push, helper, branch tail,
triple, Map insert, Array replace, Queue
try_push; helper-two first, second, and both
bound stores; generic field target with a
branch argument; exact debug and release) and
fifteen check-fail fixtures, each exactly one
`error[CAT0202]` (the thirteen false-accept
forms above, plus helper-two pop target and
pop container).

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`), basis
integrasi56 binary vs this lane's, both
clang-18-built, min/median of 10 interleaved
builds in each order and 18 runs (parallel-lane
load, so this is a control, not a speedup
claim): hello `build --release` 202.9/218.3 ms
basis -> 201.2/275.3 ms after; depth200
`check` 193.2/209.4 -> 199.7/205.4 ms, `build`
719.4/886.1 -> 727.7/807.6 ms, `build
--release` 2136.4/2599.2 -> 2140.2/2885.7 ms,
Map `build --release` 409.0/590.6 ->
393.7/519.8 ms, Queue `build --release`
184.0/352.9 -> 117.7/374.6 ms — minima match
and medians move with load and order, no
compile regression separable from variance.
Release binaries identical in size basis and
after: hello 6,104 B, depth200 17,744 B, Map
8,440 B, Queue 7,416 B, with identical stdout
(`42`, `9999900000`, `19999900000` + `0`).
Runtime release: hello 1.06/1.26 -> 1.06/1.34
ms, Map 100k insert+get 8.40/8.70 -> 8.26/8.98
ms, Queue 200k push+drain 2.04/2.23 ->
2.03/2.20 ms. Runtime codegen is untouched; the
change is a frontend proof extension only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3 (202 steps; the toolchain drift
  after the VM reset was restored first).
- Frontend suite full: `[frontend/pass] 1935
  counted cases` rc=0 (1919 basis + 1 legal +
  15 bad i57); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i57 fixture exact debug and `--release`
  (47 stdout lines).
- MIR check suite rc=0 (`mir-check tests
  passed`).
- ctest subset 5/5 (mir-analysis,
  syntax-form-inventory, frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate).

## Honest residual

- Moving a keeping container or handed-back
  element to a new binding while the carrier is
  alive (`var olds2 = olds` after the helper
  store, `var old2 = old` after the bind) stays
  conservative CAT0202; the guard does not yet
  transfer on a plain move of the keeping place.
- A helper that stores two arguments by
  forwarding each through another proven helper
  stays conservative; only direct growth stores
  in the helper body compose.
- The pick-scrutinee, helper-target-is-
  container, closure-literal, and imported
  `share` helper forms above stay conservative
  CAT0202, unchanged from integrasi56. (The
  return keeping context this lane probed as
  conservative is closed exact by the integrasi57
  residual lane in the same union; only the
  `Maybe` return forms in that lane's changelog
  stay conservative.)
