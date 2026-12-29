# Integrasi55 residual: owner reassign after a sibling store, loop bound-result stores — 2026-12-29

Lane residual on top of i54 (`b01aac0f`, frontend
1889 counted cases). The i54 audit observation --
assigning the owner again after a sibling store
(`text = "wxyz".to_string()` after the direct and
branch-tail stores) is accepted and the carrier
reads the pre-assign buffer -- is the ownership
contract, not a stale read: the move closure
captures the owner buffer into its environment
(the IR stores the buffer header in the maker
environment and the maker drop frees it), the
owner slot is moved-from (using it before the
reassign is CAT0201, a second capture without a
reassign is CAT0201, a helper `ref mut` reset is
CAT0201), and the reassign reinitializes the
slot, dropping only the new value at scope end.
Probes confirmed the neighbours: a conditional
capture with a reassign after the join drops
exactly once on both paths (200-iteration loop,
exact), reassign twice and recapture after a
reassign are exact, and popping or assigning
over the container or the handed-back element,
or a second replace over the stored sibling,
before the carrier's last call stays exactly one
CAT0202.

## Root

The false reject was the iteration-local form: a
bound-result store (`bags.replace(...)` kept by a
bind, assign, push argument, or aggregate, a
branch-tail replace, a Map `insert`) inside a
loop, a flag/counter once-guard, or a scan body,
with the owner reassigned after the store,
rejected CAT0202 in the MIR borrow gate while
the sequential-block and plain `push` forms were
exact. Two MIR provenance gaps composed: a fresh
container literal/default whose element type
spells no `fn(` (`vec[Bag { ... }]`,
`Map[Int32, Bag].default()`) recorded no
provenance, so its define snapshot was unknown
and unioned the previous iteration's element
roots through the back edge (same binding keys);
and the bound-result store's own receiver
mutation then conflicted with the carrier
borrowing the element that very instruction
stores. The literal/default provenance record is
no longer gated on the type spelling (an
aggregate element temp chains its provenance, a
borrow element into a plain container still
copies out and records static), and the conflict
scan exempts the receiver mutation of a
bound-result store whose stored value carries
the guarded element -- a later store over the
same receiver carries a different value and
keeps the conflict, as do pop and assign-over.
The frontend guard retargeting to the container
and the handed-back result is unchanged and
remains the authority for consuming either
before the carrier's last use.

## Fixtures

One native legal fixture (loop replace bind,
branch-tail replace, Map insert, assign, keeping
push argument, aggregate bind, flag and counter
once-guards, scan body, and containers kept
outside the loop, each with the owner reassigned
after the store; exact debug and release) and
five check-fail fixtures, each exactly one
`error[CAT0202]` (popping the container, assigning
over the handed-back element, a second replace
over the stored sibling, popping the handed-back
element's field, and assigning over the container
element, all inside the loop after the owner
reassign). No syntax, appendix, or ledger change.

Gate: product build rc=0 with clang++ 18.1.3 +
LLVM SDK 23.1.3, and rc=0 with the SDK clang++;
frontend suite full 1895 counted cases rc=0 with
both binaries (1889 basis + 1 legal + 5 bad);
native direct suite full rc=0 (SDK binary),
including the i55 legal fixture exact debug and
`--release`; MIR suite rc=0.

Residual, honest: a bound-result store kept by a
pick scrutinee, a return, or a proven
helper/method store argument stays conservative
CAT0202; closure sibling stores stay
conservative CAT0202; a carrier assigned inside
a branch whose maker is stored into an outside
container still rejects CAT0202 (the escape
check does not follow the conditional store);
a sequential second claim and a claim re-entered
through recursion still compile and panic by the
take-once contract, unchanged.
