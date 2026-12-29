# Integrasi60 residual: direct maker helper store, bound extraction, helper branch and bound-result stores — 2026-12-30

Lane residual on integrasi59 (`70569d04`). The
integrasi59 residual list named five conservative
families: a direct maker handed to a helper while
the carrier is alive, a bound extraction kept
intact, a helper branch store or a compute call,
f-string, or `println` beside the store, a helper
returning its own bound-result store, and a
consuming `try_push` through a helper argument
reporting two `CAT0202`. Probing the basis binary
confirmed every false-reject and the double
diagnostic. No syntax, appendix, or ledger change.

## Helper proof: path-sensitive must-store

The helper-store proof is now a path-sensitive
body walk (its own module,
`ownership_borrow_helper_store_proof.cpp`): every
return and fallthrough path stores the value
parameter into one `ref mut` parameter place
exactly once — directly, in both branches of an
`if`/`pick` statement or expression, through a
forwarding helper, or as a bound-result store
whose handed-back element the body returns
intact, binds and returns, or assigns into a
parameter holder place. A return before the store
on any path, a store on one branch only, a second
store of the value, a discarded bound result, or
a loop/scan store still fails the proof. The
extraction form proves every return path extracts
from one `ref mut` parameter place and hands the
element back intact, directly, in branches,
through a forwarding helper, or into a holder
place.

Beside the store, the side-expression grammar now
admits a plain-`fn` call whose arguments are side
expressions (`return compute()`,
`compute(kept.len() as Int32)`), an f-string of
side parts, and `println`/`print` of a side
argument, on top of the integrasi59 harmless
grammar. A closure-variable call, a method call
other than a header read, and any borrow argument
(`compute_mut(ref mut kept)`) stay conservative:
the callee could reach the container through a
capture or an alias. The proven target is still
mentioned only as a header read's receiver in
every side expression, and never as an assign
target.

## Direct maker, bound extraction, bound-result helper

A carrier argument stored by a proven helper
(`stash_maker(m, ref mut makers)`, plain, generic,
returning, method, forwarding, either argument
order, branch and compute forms) now takes the
stored-sibling path the aggregate-wrapped form
already took: the guard retargets to the helper's
target instead of the carrier token conflicting
with the move. The ownership proof stamps the
must-store into the MIR call, so the MIR gate
treats the argument move as a stored-element move
into the target place; the may-store store-effect
summary alone stamps nothing, so a conditional or
dropping helper still rejects exactly once.

A bound extraction kept intact
(`val gone = table.remove(ref key)`, `bags.pop()`,
queue pop, assign, holder, push/helper argument,
branch tail, and the extraction-helper forms)
clones the container's stored-element guards onto
the keeping place and exempts that extraction's
receiver mutation from exactly those guards, in
the frontend and at the MIR gate. The container
keeps its guard too — which element the
extraction took is not tracked — so discarding or
consuming the extraction, or dropping the keeping
place before the carrier's last call, still
rejects exactly one `CAT0202`.

A helper returning its own bound-result store
(`return kept.try_push(bag)`,
`return table.insert(1, bag)`, replace, generic,
method, forwarding, branch, bind-inside, and
holder-place forms) is decided by the caller
context exactly as the direct store: a kept or
returned `try_push` result is exact, a discarded
or consumed one rejects exactly once; an
`insert`/`replace` result may be discarded or
consumed on the first store, and a second store
into a frozen container keeps the old element
only while its result is kept. A consuming
`insert`/`replace` directly is exact the same
way, and a consuming `try_push` through a helper
argument (`drop_maybe(makers.try_push(m))`) now
reports exactly one `CAT0202` instead of two; a
consuming `try_push` after the carrier's last
call is exact. The handed-back result of a proven
helper no longer borrows the target place itself,
exactly as a direct pop/insert result does not
borrow its receiver, so a second keeping store
and a growth store after a keeping extraction
stay exact.

## Fixtures

One native legal fixture (every family above;
exact debug and release, 107 stdout lines,
mir-check definite=0) and eleven check-fail
fixtures, each exactly one `error[CAT0202]`
enforced by a new exact-one harness form:
dropping or conditionally storing the direct
maker, consuming or discarding the extraction,
storing on one branch only, returning before the
store, mutating through a compute call,
discarding or consuming the helper `try_push`
result, discarding a second insert's old element,
and consuming a `try_push` through a helper
argument. The integrasi59 bound-insert-remove
fixture now pins the discard form, since the
kept form is exact. Older bad fixtures whose
bound pop/remove or consuming unguarded old
element became exact were repurposed to the
discard form or to consuming the guarded old
element, each still exactly one `CAT0202`; no
fixture was deleted.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 1995
  counted cases` rc=0 (1983 basis + 1 legal +
  11 bad i60); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i60 fixture exact debug and `--release`
  (107 stdout lines).
- Mir-check suite rc=0, including the i60
  fixture (definite=0).

## Honest residual

- Dropping or reassigning the container after a
  bound extraction into an outer keeping place
  stays conservative `CAT0202`: the container
  keeps its guard because which element the
  extraction took is not tracked.
- A helper store inside a loop or scan, a
  closure-variable or method compute call beside
  the store, and a maker literal handed to a
  helper stay conservative; only the proven
  grammar above is exact.
- A bound extraction kept in an inner scope and
  consumed there before the carrier's last call
  reports two `CAT0202` (the pick payload drop
  and the scope drop), and a pick-scrutinee
  extraction reports `CAT0201` beside `CAT0202`;
  both pre-existing shapes, unchanged.
