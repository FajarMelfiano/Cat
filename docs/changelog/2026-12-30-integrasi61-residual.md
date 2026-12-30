# Integrasi61 residual: emptied-container drop, exactly-once helper loop/scan, maker literal, harmless bound result — 2026-12-30

Lane residual on integrasi60 (`3cd0c5a6`). The
integrasi60 residual list named four conservative
families: dropping or reassigning a container
after a bound extraction into an outer keeping
place, a helper store inside a loop or scan, a
closure-variable or method compute call beside
the store, a maker literal handed to a helper,
assigning over a bound insert result, a helper
store returning from a scan, and two
double-diagnostic shapes (an inner-scope
extraction pick reporting two `CAT0202`, a
pick-scrutinee extraction reporting `CAT0201`
beside `CAT0202`, a discarded `try_push` in a
scan reporting twice). Probing the basis binary
confirmed every false-reject and double
diagnostic. No syntax, appendix, or ledger
change.

## Exact element count and the emptied container

A root binding now tracks a proven exact element
count beside the at-most-one proof: literal and
`default()`/`new()` construction, a counted
`push`/`alloc` (+1), `pop`/`remove`/`swap_remove`
(-1), `clear`/`reset` (0), an `insert` into a
proven-empty container (1), a proven helper
store or extraction (the same counted effects),
and branch merges that keep the count only when
every path agrees. An uncounted length change
ends the proof; a field container is not tracked.

When a bound extraction provably empties its
container (count 1 to 0), the stored-element
guard transfers to the keeping place alone: the
empty container may drop at a scope exit or be
reassigned while the carrier lives, directly,
through an extraction helper, from a Map or
Queue, in a branch tail, or into a holder place.
Without the count proof the container keeps its
guard, because the extraction may have taken
another element; consuming the keeping place
before the carrier's last call still rejects
exactly one `CAT0202`.

The same count proves a bound result's old
element harmless: an `insert` into a proven-empty
Map hands back `None`, and a `replace` at a
literal index whose element is known harmless
hands back that element, directly or through a
proven helper. No guard clones onto such a
result, so assigning over it, discarding it, or
consuming it is exact. A `try_push` result is
never proven harmless (it may hand the guarded
element itself back), and a second insert's
guarded old element still rejects exactly once.

## Exactly-once helper loop/scan, side compute

The helper-store proof now admits a store inside
an exactly-once loop or scan: an unconditional
`loop` whose body stores and then `stop`s or
returns on every path, and a `scan` over a
provably nonempty literal (array/vec/set/map
literal, nonempty string, literal range) whose
body does the same, with an exactly-one literal
also proving a falling-through body. The
returning forms (`loop { return kept.try_push(bag) }`,
the scan form) prove the same way. A conditional
loop, a scan over a parameter or another place, a
`skip`, and a body path that would iterate again
stay conservative.

Beside the store, the side-expression grammar now
admits a local closure-variable call (a closure
literal defined in the body capturing only body
locals, never a parameter place, the value, or
the bound result, with a side body; registrations
are block-scoped) and a user-method compute call
whose receiver is a side place and whose
arguments are side with no borrow. A closure
parameter is never registered (the caller's
closure could capture the container), a method
receiver naming the proven target is decided by
the target scan, and a method on a holder that
aliases the target at the call site still rejects
exactly once.

## Maker literal keeping store

A move-capture maker literal handed straight to a
proven keeping store (`stash_maker(move ||
make_show(ref text), ref mut makers)`,
`makers.push(move || ...)`, a kept
`try_push`/`insert` result) now takes the bound
maker's exact path: its capture owners move into
the container with the environment, so the
provenance self-alias is decided. A conditional
helper, a discarded or consumed `try_push`
result, and dropping the maker container before a
derived carrier's last call still reject exactly
one `CAT0202`. A borrow-capture literal still
never stores (`CAT0114`).

## One diagnostic per danger

- An inner-scope bound extraction consumed by a
  pick reports the payload drop alone: a binding
  whose value already moved out drops nothing at
  the scope exit, and one carrier's scope-guard
  drop is reported once per module.
- A temporary owned-payload pick scrutinee
  (`pick bags.pop()`, a wildcard `try_push` pick
  in a scan) reports exactly one `CAT0201` tutor
  diagnostic; binding the choice first, as the
  tutor says, keeps the `CAT0202` conflict.
- A discarded `try_push` result in a scan no
  longer clones its guard onto the `_` binding:
  the move conflict decides it exactly once.
- Two provenance aliases of one carrier at one
  call report one `Cannot change` diagnostic.

## Fixtures

One native legal fixture (every family above;
exact debug and release, 61 stdout lines,
mir-check definite=0) and fifteen check-fail
fixtures: thirteen exactly one `error[CAT0202]`
and two exactly one `error[CAT0201]`, enforced by
exact-one harness forms. Older bad fixtures whose
sole danger was a proven-harmless replaced old
element (the i53/i54/i55/i56/i57/i58/i59/i60
nested-discard and span/get-mut neighbours) were
repurposed so the replaced old element is the
guarded one, each still exactly one `CAT0202`;
the insert pick-scrutinee fixture now pins the
single `CAT0201`. No fixture was deleted.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 2024
  counted cases` rc=0 (2008 basis + 1 legal +
  15 bad i61).
- Native direct suite full rc=0, including the
  i61 fixture exact debug and `--release`
  (61 stdout lines).
- Mir-check suite rc=0, including the i61
  fixture (definite=0).

## Honest residual

- The exact element count tracks root bindings
  only: a field container (`shelf.bags`) dropped
  or reassigned after an emptying extraction
  stays conservative, as does a scan over a
  parameter or a place whose count is proven
  nonempty but not a literal.
- A `skip` inside a helper loop/scan store, a
  closure capturing a parameter place beside the
  store, and a borrow-capture maker literal stay
  conservative; only the proven grammar above is
  exact.
