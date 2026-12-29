# Integrasi60 audit: wrapped or computed helper views drop exact — 2026-12-30

Lane audit/perf on integrasi59 (`70569d04`,
frontend 1983, PR #165). Adversarial neighbours
of the integrasi59 derived-view helper drop
(Queue/Set/Pool/Anchor forms, nested fields,
generic and `share` forms, closure captures) and
of the `Maybe` bound-result / helper-store forms
(discard, assign-over, pop/remove intermediate,
branch/pick/loop/scan) found one false-accept
family, fixed with fixtures. No syntax,
appendix, or ledger change.

## False accept: wrapped or computed derived view

Against the integrasi59 binary, each of these
passed `check`, `mir-check`, and native `build` while the
carrier reads after the drop: a helper
overwriting the intermediate container's
element through a view that arrives wrapped or
computed instead of directly derived — a span
produced by an `if` expression tail
(`var v = if kept.len() > 0 { kept.span() }
else { kept.span() }; v[0] = value`, plain and
generic) or a `pick` expression tail, a bound
`get_mut` result kept for a later `pick`
(`val ms = kept.get_mut(ref key); pick ms {
Some(slot) { slot = value } }`, plain, generic,
and alias-copy forms), a bound Arena/Pool
`try_get_mut` result picked the same way, an
`if`-expression `get_mut` scrutinee, a span
returned by a local closure
(`val mk = || kept.span(); var v = mk();
v[0] = value`), and a `get_mut` wrapper
forwarded, bound or direct, to a dropping
helper. The direct derived forms already
conflicted after integrasi59.

Root: the helper-drop walk aliased only a
binding whose value is directly a
`get_mut`/`try_get_mut`/`span` call on the
parameter place or a copy of such a view. A
`Maybe`/`Result` wrapper of the view, an
`if`/`pick` tail producing it, and a local
closure returning it are new bindings the walk
never aliased, and forwarding the wrapper was
not counted as handing the place over.

Fix: the walk's derived-view test is recursive
— an `if`/`pick` expression whose tail
produces a derived view (including a branch
handing its derived scrutinee's payload back
out), a `Some`/`Ok` wrap of one, and a call of
a local closure whose body returns one all
derive the same view. A binding holding a
`Maybe`/`Result` wrapper of a derived view is
tracked as a wrapper: its pick payload aliases
the element exactly as the direct slot does,
while rebinding the wrapper itself drops no
element and stays exact. Forwarding a derived
view or its wrapper to another callee counts
as handing the place over, judged by that
callee's body as before. Derived-view reads,
wrapper rebinding, and assigns after the
carrier's last call stay exact.

Neighbours re-probed and already exact on the
basis: Pool `get_mut` and Array span helper
assigns, Queue pop and Arena reset of the
intermediate, nested-field span, generic
`share` span/if-span assigns (no body proof
crosses the module boundary), helper-returned
span/slot, span forwarded to a dropping helper
(plain and generic), closure capture of a view
or wrapper, and Anchor whole-assign through a
helper. Queue and Set have no view method
(`span`/`get_mut` are unknown-method errors),
scan bindings over a span or `ref mut` place
cannot assign, and tuple/Vec/`Some` storage of
a span without an expected type is rejected by
the type rules; the annotated `Some(span)`
pick form already conflicted. On the `Maybe`
side: discard pop/remove, assign-over of a
bound pop/`try_push` result, pop of the
intermediate in branch/scan/loop/pick forms,
discard `try_push` in scan/loop/pick forms,
Queue pop and bound-insert replace-discard of
the intermediate, and a returning helper store
discarded, assigned over, or stored in a
branch all already conflict exactly; a helper
store returning a value assigned over at the
caller stays exact.

## Fixtures

One native legal fixture (wrapped/computed
view reads and wrapper rebinding with the
carrier live, `if`-span, bound `get_mut`, and
bound Arena `try_get_mut` assigns after the
carrier's last call; exact debug and release,
17 stdout lines) and twelve check-fail
fixtures, each exactly one `error[CAT0202]`
under both `check` and `mir-check` (`if`-span
plain/generic, `pick`-span, bound `get_mut`
plain/generic/alias, bound `try_get_mut`
Arena/Pool, `if`-`get_mut` scrutinee,
closure-returned span, wrapper forward bound
and direct). All twelve passed `check` on the
basis binary.

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`),
basis integrasi59 binary vs this lane's, both
clang-18-built, min/median of 6 interleaved
builds in each order and 9 runs (parallel-lane
load, so this is a control, not a speedup
claim): hello `build --release` 31.4/55.3 ms
basis -> 32.8/65.5 ms after; depth200 `check`
205.2/293.4 -> 269.2/294.0 ms, `build
--release` 2332.5/2853.7 -> 2742.5/3027.0 ms,
Map `build --release` 72.5/95.3 -> 74.2/121.9
ms, Queue `build --release` 49.0/62.7 ->
49.4/82.3 ms — minima match within variance,
medians track lane load, no compile regression
separable from load. Release binaries identical
in size basis and after: hello 6,104 B,
depth200 17,744 B, Map 8,440 B, Queue 7,416 B,
with identical stdout (`42`, `9999900000`,
`19999900000` + `0`; depth200 aborts on its
overflow panic in both). Runtime release:
hello 1.08/1.22 -> 1.06/1.19 ms, Map 100k
insert+get 8.39/8.87 -> 8.43/9.06 ms, Queue
200k push+drain 2.17/2.41 -> 2.14/2.43 ms.
Runtime codegen is untouched; the change is a
frontend proof correction only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3 (one clang frontend crash under
  parallel-lane memory pressure on the first
  attempt; the incremental rebuild at lower
  parallelism completed rc=0).
- Frontend suite full: `[frontend/pass] 1996
  counted cases` rc=0 (1983 basis + 1 legal +
  12 bad i60); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i60 fixture exact debug and `--release` (17
  stdout lines).
- `mir-check` suite rc=0 including the i60
  fixture (definite=0); parity: all twelve bad
  fixtures fail with the same single CAT0202
  under `check`, `mir-check`, and native
  `build`, where all twelve built and ran on
  the basis.

## Honest residual

- Assigning over a bound `insert` result
  (`var old = table.insert(1, Bag { fs: vec[m]
  }); old = None`) while the carrier lives
  stays conservative `CAT0202`, unchanged from
  the basis; the bound wrapper of a view
  rebinding above is exact, the owned
  handed-back element is not proven disjoint.
- A helper store in a branch or scan returning
  a value stays conservative `CAT0202`,
  unchanged; only the straight-line proven
  store of integrasi59 is exact.
- Consuming a `try_push` result through a
  pick wildcard or a scan discard reports two
  `CAT0202`, pre-existing and unchanged; the
  plain discard form reports exactly one.
- Forms already rejected inside the helper
  (a span forwarded direct or generic to a
  dropping helper, an annotated `Some(span)`
  pick assign, a closure-parameter span) now
  also take the helper-drop report, two
  `CAT0202` in total; the twelve pinned forms
  above report exactly one.
- A view rebound from the guarded place to a
  disjoint container and then assigned through
  stays conservative `CAT0202` (the walk is
  name-based, not flow-based), unchanged from
  integrasi59.
