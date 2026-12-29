# Integrasi55 audit: second bound-result stores exact, perf controls — 2026-12-29

Lane audit/perf on integrasi54 (`b01aac0f`,
frontend 1889 counted cases). A second
bound-result store (`replace`/`Map.insert`)
into a container an earlier sibling store
already froze false-rejected CAT0202 in every
keeping context, where the first store was
exact since integrasi53 and its branch-tail
form since integrasi54: the deferred receiver
borrow conflicted with the guard the earlier
store left on the container, even though the
handed-back element lands in a keeping place
and the stored element stays in the container
under that guard, exactly as the first store
kept both places. Against the integrasi54
binary the new legal fixture rejects with
seven CAT0202 (one per second store) and
each bad fixture with two, except the
consuming-result form with one.

## Root

`markStoredSiblingTransfer` now also decides
the earlier guards before the stored value is
checked: for a bound-result `insert`/`replace`
whose result a keeping context holds
(`boundStoreTargets` only holds keeping
contexts, so a consuming result never reaches
it), every stored-element guard already on
the container root exempts exactly this
receiver node through
`siblingStoreGuardExemptions` — node-scoped,
so an argument that mutates the container
first, by value, index, or key, still
conflicts — and clones to the keeping place
through `pendingBoundStoreTransfers`, so
consuming the handed-back element before the
earlier carrier's last use conflicts whether
or not it is the frozen element (the index
or key is not tracked). The plain-value form
qualifies the same way: the handed-back
element is kept and the stored element stays
under the guard already there. `try_push`
hands the incoming element back and drops
nothing stored, so growth exemption already
covers it and no earlier guard clones to its
result; a `try_push` after a sibling store
already ran exact on the basis binary.
`acquireBorrowToken` honours the node-scoped
exemption in both its ref-mut conflict and
its extracting-receiver conflict; every other
extracting receiver still conflicts.

Neighbour probes, runtime-verified in debug
where a form could abort: a third sequential
store, `Array.replace`, a second Map insert
at the same key, a nested `holder.bags`
receiver, a place-assign keeping place,
pushing the handed-back element back into
the same container, `Some(...)` and `vec[...]`
keeping wrappers, a `ref mut` parameter
container, and a generic instantiation all
run exact. Rejected, exactly one CAT0202
each: the keeping place dropping in an inner
scope or a loop, consuming the handed-back
element whole or assigning over its field,
an index or Map-key argument that mutates
the container first, assigning over a
container element after the second store,
popping the first keeping place, a nested
bound store whose handed-back element a
helper drops, and popping a second container
the handed-back element was stored into.

## Fixtures

One native legal fixture (sequential second
store at another index and at the same index,
an `if` branch tail, a two-store aggregate, a
keeping `push` argument, a plain stored value,
and a second Map insert; exact debug and
release) and five check-fail fixtures, each
exactly one `error[CAT0202]` (popping or
assigning over the handed-back element,
popping the container, a consuming result,
and an argument that mutates the container
first). No syntax, appendix, or ledger change.

## Perf controls (measured, no codegen change)

Recreated controls matching the integrasi54
sizes and stdout (`hello`, `200`,
`9999900000`, `19999900000`), basis and after
binaries both clang-18-built, min/median of
7 builds and 9 runs in each order on a quiet
machine (load ~1): depth200 `check`
25.1/26.4 and 26.8/32.3 ms basis ->
26.2/28.0 and 25.5/26.8 ms after, `build`
63.8/65.8 and 64.1/64.6 -> 64.7/66.7 and
62.1/71.4 ms, `build --release` 65.9/66.4
and 67.6/68.6 -> 65.8/68.3 and 65.0/66.6 ms,
hello release build 30.8/31.3 and 31.1/31.4
-> 32.4/36.3 and 30.5/30.9 ms — no compile
regression visible; order and variance
dominate. Release binaries identical in size
to the integrasi54 controls and to the basis:
hello 6,192 B, depth200 6,104 B, Map
8,440 B, Queue 7,384 B. Runtime release:
Map 100k insert+get 8.4/8.5 and 8.1/8.7 ms
basis -> 8.5/8.8 and 8.3/8.6 ms after,
Queue 200k push+drain 2.1/2.2 ms both.
Runtime codegen is untouched; the change is
a frontend proof extension only.

## Gate

- Product build rc=0 with clang++ 18.1.3
  (restored offline from the apt cache after
  a VM-reset toolchain drift) + LLVM SDK
  23.1.3, 196 steps under parallel-lane
  contention.
- Frontend suite full: `[frontend/pass] 1895
  counted cases` rc=0 (1889 basis + 1 legal +
  5 bad i55); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native subset exact debug and `--release`:
  the i55 fixture (37 stdout lines) plus the
  i54 branch bound-store and both i53 legal
  fixtures. The full native direct suite and
  an SDK-clang build were not run in this
  lane.
- ctest subset 5/5 (mir-analysis,
  syntax-form-inventory,
  frontend-inventory-audit,
  diagnostic-quality, property-fuzz-gate).

## Honest residual

- A second bound-result store kept by a
  proven helper store argument stays
  conservative CAT0202 (two diagnostics, as
  on the basis), as do the pick-scrutinee and
  return keeping contexts from integrasi54.
- A bound-result store nested directly in
  another bound-result store's value argument
  (`bags.replace(1, bags.replace(0, ...))`)
  stays conservative CAT0202: the inner store
  retargets its guard to the container after
  the outer receiver exemption was decided.
- Closure-literal sibling stores stay
  conservative CAT0202; a sequential second
  claim and a claim re-entered through
  recursion still compile and panic by the
  take-once contract, unchanged.
