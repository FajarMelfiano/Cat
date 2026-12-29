# Integrasi56 residual: one-branch bound-result stores keeping the sibling in the result — 2026-12-29

Lane residual on top of i55 (`d44a9f2d`, frontend
1901 counted cases). Probes before the fix,
against the i55 binary: a bound-result store in
only one branch whose other branch keeps the
guarded sibling in the handed-back value itself
(`val old = if c { bags.replace(0, Bag { fs:
vec[m] }) } else { Bag { fs: vec[m] } }`)
false-rejected CAT0202 in every keeping context —
a direct bind, an assign, a place assign, a
keeping `push` argument, a pick-expression
branch, an aggregate nested in a branch, and an
aggregate wrapping the branch (one CAT0202 each),
a nested branch (two), and `try_push`/`insert`
branch tails against `Some(m)`/`Some(Bag { fs:
vec[m] })` (two each in the probe ordering where
the carrier also reads after the pick; that last
read is genuinely unsafe on the literal path and
still rejects, now with exactly one CAT0202).
Only the every-branch-store form was exact. A
pure branch-literal wrap of the sibling with no
store (`if c { Bag { fs: vec[m] } } else { Bag {
fs: vec[m] } }`) false-rejected the same way.

Assigning the owner again after a branch store
(the b11 probe, `text = "wxyz".to_string()` after
the branch-tail store, both paths, debug and
release) is accepted and the carrier reads the
pre-assign buffer exact: this is the ownership
contract integrasi55 recorded, not a stale read —
the move closure captures the owner buffer into
its environment, the owner slot is moved-from
until the reassign reinitializes it, and the
reassign drops only the new value at scope end.
The legal fixture now pins the reassign after the
one-branch store with the sibling kept in the
result, on both paths, plus the same form inside
a loop with the owner reassigned each iteration.

## Root

Three keeping grammars stopped at a branch merge.
`markPlainMakerTransfer` (bind/assign targets)
treated an `if`/`pick` value as an unproven wrap,
so the sibling a branch literal keeps never
retargeted its guard to the target binding.
`collectGuardedElements` (place assign, keeping
store argument, proven helper store) likewise
left the grammar at a branch, and the place
assign's old-value harmless proof could not
decompose a branch value. All three now descend
into branch tail values, exactly as
`collectBoundStoreCalls` already did for the
store registration: the tail value moves straight
into the keeping place, and no statement after
the tail can consume it first. A bound-result
store call inside the grammar is a leaf — the
store mechanism retargets the element it stores
to its container and the keeping place, and
collecting its argument in the wrap grammar
would exempt a move that mechanism may still
reject (a consuming result, an unknown
container). The place-assign harmless proof
requires every branch tail to prove the old
place harmless, with a store tail proving it by
its result type's shape, the same decomposition
the literal tail spells out. The condition, the
pick scrutinee, and non-tail branch statements
stay outside every grammar: a sibling kept by a
non-tail local or consumed by an else-branch
call drops or hides before the carrier's last
use and keeps CAT0202.

## Fixtures

One native legal fixture (one-branch store with
the sibling kept in the result across bind,
assign, place assign, push argument, pick
branch, nested aggregate, `try_push` and Map
`insert` branch tails, a nested branch, the
both-branch-store control, the else-branch
store, an aggregate wrapping the branch, a pure
branch literal, owner reassign after the branch
store, and a loop with owner reassign; both
paths, exact debug and release) and six
check-fail fixtures, each exactly one
`error[CAT0202]` (popping or assigning over the
handed-back element, popping the container, a
consuming else branch, a non-tail literal, and
popping the keeping container). No syntax,
appendix, or ledger change.

Gate: product build rc=0 with clang++ 18.1.3 +
LLVM SDK 23.1.3; frontend suite full 1908 counted
cases rc=0 (1901 basis + 1 legal + 6 bad); native
direct suite full rc=0, including the i56 legal
fixture exact debug and `--release`; MIR golden
suite rc=0. The mir-check suite's param-root
`tracked-borrows=8` expectation already fails
identically on the i55 binary (it reports 9), so
that drift predates this lane and is not claimed
here.

Residual, honest: a bound-result store kept by a
pick scrutinee, a return, or a proven
helper/method store argument stays conservative
CAT0202; closure sibling stores stay
conservative CAT0202; a second bound-result
store whose sibling and carrier are locals of
the same function (rather than parameters) still
rejects CAT0202, in the direct form as much as
the branch form — that is the integrasi55
second-store boundary, unchanged here; a
sequential second claim and a claim re-entered
through recursion still compile and panic by the
take-once contract, unchanged.
