# Integrasi58 audit: discard bindings are not keeping places, generic helper drops exact — 2026-12-29

Lane audit/perf on integrasi57 (`25e4c0f8`).
Adversarial neighbours of the integrasi57
return, carrier-assign, and nested
bound-result stores (loop, scan, closure,
generic, `share`, helper forms) found two
false-accept families, both fixed with
fixtures. No syntax, appendix, or ledger
change.

## False accept: discard binding kept the guard

Against the integrasi57 binary, each of these
passed `check` while the carrier reads after
the drop: discarding a second store's
handed-back element from the intermediate
container (`val _ = bags2.replace(0, ...)`
after `val old = bags2.replace(0,
bags.replace(0, Bag { fs: vec[m] }))`), the
Map-insert and Array-replace intermediate
forms, the middle container of a triple-nested
store, and the push-kept, branch-wrap,
carrier-assign, and return keeping contexts;
and discarding a plain aggregate or the maker
itself (`val _ = Bag { fs: vec[m] }`,
`val _ = m`). Ten check-fail fixtures pin the
family; all ten passed `check` on the basis.

Root: a discard binding was registered as a
keeping place exactly like a named binding, so
the guard cloned to `_` and only scope exit
could conflict — but `_` drops its value at
the end of the statement, and the carrier's
last call sits before scope exit. The branch,
loop, and scan forms already conflicted at
their inner scope exit, which masked the
same-scope form. Popping the intermediate
container, dropping the handed-back element
through a helper argument, and dropping the
aggregate in an inner scope all already
conflicted.

Fix, two parts. A plain maker transfer no
longer retargets to a discard target, so the
guarded element keeps the ordinary move
conflict. And a second bound-result store
whose keeping target is a discard no longer
takes the receiver exemption or clones the
earlier guards there, so the receiver conflicts
with the frozen container's guard exactly as
popping it does. The first-store discard stays
exact (the maker stays in its container, only
the replaced element drops, as the integrasi52
Map-insert form pinned), and a discard after
the carrier's last call stays legal through the
ordinary liveness release.

## False accept: generic helper drop

A generic helper popping, assigning over, or
discard-overwriting the intermediate container
(`drain_g(ref mut bags2)`, `assign_g`,
`overwrite_g` with `kept: ref mut Vec[T]`)
passed `check` on the basis, as did the same
overwrite imported through `share`; the plain
helper forms and the generic forms on the
direct container and the carrier's outer
container already conflicted. Root: the
helper-drop walk judged a place by whether its
spelling holds an fn, and `Vec[T]` names none,
so the extracting call never counted as a drop;
an imported helper has no body to walk at all,
and the generic spelling evaded the argument
borrow conflict the plain spelling takes.

Fix: a generic parameter counts as fn-holding
in the helper-drop walk (the call site already
proved the actual place guarded), and an
imported helper handed a guarded place through
a generic parameter reports the same conflict
once. Generic growth into a frozen container
and a generic drain after the carrier's last
call stay exact in the legal fixture.

Neighbours re-probed and already exact on the
basis: return and nested stores in loops and
scans with the carrier escaped, closure-stored
stores popped before the carrier call, generic
identity wraps, helper-returned stores,
carrier assigns with loop/scan back-edge pops,
conditional rebinds, field/index carriers,
helper drains, Arena/Pool reset, Queue pop,
Map overwrite kept intact, argument-order
drains, helper stores in branch/loop/scan/
closure bodies, and `share` stash/give forms
(conservative). The discard forms in branch,
loop, and scan already conflicted and now
conflict at the store, still exactly one
CAT0202.

## Fixtures

One native legal fixture (discard after the
carrier's last call, first-store discard, plain
discard after the carrier, second store kept
intact, generic growth into a frozen container
and generic drain after the carrier; exact
debug and release, 19 stdout lines) and
fourteen check-fail fixtures, each exactly one
`error[CAT0202]` (the ten discard forms above,
generic drain/assign/overwrite of the
intermediate container, and the imported
generic overwrite workspace). All fourteen
passed `check` on the basis binary.

## Perf controls (measured, no codegen change)

Bench workloads (`docs/bench/workloads/`),
basis integrasi57 binary vs this lane's, both
clang-18-built, min/median of 10 interleaved
builds in each order and 18 runs (parallel-lane
load, so this is a control, not a speedup
claim): hello `build --release` 30.0/31.8 ms
basis -> 29.8/31.0 ms after; depth200 `check`
193.6/201.7 -> 193.8/206.2 ms, `build`
774.2/816.1 -> 795.0/824.0 ms, `build
--release` 2136.6/2184.2 -> 2189.5/2225.9 ms,
Map `build --release` 70.7/73.1 -> 70.1/74.6
ms, Queue `build --release` 45.1/46.1 ->
44.1/45.5 ms — minima match within variance,
no compile regression separable from load.
Release binaries identical in size basis and
after: hello 6,104 B, depth200 17,744 B, Map
8,440 B, Queue 7,416 B, with identical stdout
(`42`, `9999900000`, `19999900000` + `0`).
Runtime release: hello 1.12/1.20 -> 1.06/1.12
ms, Map 100k insert+get 8.03/8.84 -> 8.19/8.45
ms, Queue 200k push+drain 2.05/2.25 ->
2.07/2.13 ms. Runtime codegen is untouched;
the change is a frontend proof correction
only.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 1959
  counted cases` rc=0 (1944 basis + 1 legal +
  14 bad i58); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i58 fixture exact debug and `--release`
  (19 stdout lines).

## Honest residual

- Moving a keeping container or handed-back
  element to a new binding while the carrier is
  alive stays conservative CAT0202, unchanged
  from integrasi57.
- The pick-scrutinee, helper-target-is-
  container, closure-literal, imported `share`
  keeping-store, and `Maybe` return forms stay
  conservative, unchanged. An imported helper
  that grows a frozen container stays
  conservative too; only the generic drop forms
  above changed.
- A non-generic imported overwrite of a frozen
  container reports two CAT0202 (argument
  conflict plus helper-drop), pre-existing and
  unchanged; the generic form now reports
  exactly one.
