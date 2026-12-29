# Integrasi57 residual: return bound-result stores and branch carrier assigns kept by an outer container — 2026-12-29

Lane residual on top of integrasi56 (`2051759a`,
frontend 1919 counted cases). Two conservative
bound-result keeping contexts left by
integrasi53-56 are now exact. Probes before the
fix, against the integrasi56 binary: a
bound-result store in a return value (`return
bags.replace(0, Bag { fs: vec[m] })` with the
carrier's last call before the return)
false-rejected CAT0202 in every return grammar —
direct, one-branch and nested branch, pick arm,
aggregate and Vec/Some wrap, early return in a
branch with the carrier called on the other path,
second store, and implicit tail (one CAT0202
each) — while the pure literal return and the
parameter-container return were already exact. A
carrier assigned in a branch whose maker a
keeping store in the same branch lands in an
outer container (`carrier = m()` then
`olds.push(Bag { fs: vec[m] })`, the bound-store,
pick-arm, nested-branch, one-branch, outer-var
wrap, helper-stash, loop, captured-text, and
place-assign forms) false-rejected the same way
(one CAT0202 per branch), while the no-branch
form and the bind form were already exact. The
legal fixture's forms drew 27 CAT0202 on the
basis binary.

## Root

Return: the keeping-context registration that
bind/assign/place-assign/push-argument/helper
contexts already performed never ran for a return
value, and the return escape scan collected the
store's receiver container as a carrier the
returned value holds, so the container's envguard
read as the handed-back element escaping its
owner. A return value now registers its
bound-result stores against a sentinel target no
binding can name: the guard retargets to the
container exactly as a keeping bind retargets
it, the pending keeping-place clone is discarded
with the return (the handed-back element is the
caller's, and the carrier's last use in this
frame precedes the return), and the escape scan
skips exactly those stores' receivers — the
container stays in this frame, only the
handed-back element and the stored argument
move. A carrier that also travels in the
returned value (`return Pair { carrier: f, old:
bags.replace(...) }`), a carrier stashed into a
parameter container before the return store, and
popping the keeping container before the
carrier's last call still reject, now with
exactly one CAT0202 each. The implicit tail and
the closure-body tail register the same way.

Carrier assign: the scope check at the assign
reported the depth-only escape before the
keeping store later in the branch could retarget
the guard to the outer container. That check now
defers a depth-only escape recorded at a plain
ident assign and resolves it when the owner's
frame exits: exact when every surviving guard
then roots at a binding no deeper than the
carrier (the outer keeping place, a parameter,
or a static), when the guard is gone (the
carrier was rebound or released inside the
branch), or when the carrier is never used after
the block before a kill; a guard rooted in an
intermediate frame re-defers to that frame's
exit. Inside a loop only the
retargeted-to-outer-container form is exact —
the textual used-after proof cannot see the next
iteration reading the carrier. A frame escape
(parameter place, return) is never deferred, and
one dangerous carrier escape is one CAT0202
however many branches or sites prove it: the
exitScope stored-element guard for the same
carrier no longer re-reports a deferred escape.
An inner-scope container, a maker never kept, a
popped or assigned-over outer element, and
returning the carrier each stay exactly one
CAT0202.

## Fixtures

One native legal fixture (return direct, branch,
pick arm, nested aggregate, Vec/Some wrap, early
return, second store, implicit tail; carrier
assign branch push, bound store, pick arm, one
branch, nested branch, outer-var wrap, helper
stash, loop, rebind inside, captured text, place
assign; both paths, 92 stdout lines exact debug
and release) and eight check-fail fixtures, each
exactly one `error[CAT0202]` (carrier in the
returned pair, consuming return branch calling
the carrier after, popping the return container,
inner-scope container, dropped maker, popping
or assigning over the outer element, returning
the carrier). No syntax, appendix, or ledger
change.

Gate: product build rc=0 with clang++ 18.1.3 +
LLVM SDK 23.1.3; frontend suite full 1928 counted
cases rc=0 (1919 basis + 1 legal + 8 bad); native
direct suite full rc=0, including the i57 legal
fixture exact debug and `--release`; mir-check
suite rc=0, and the i57 fixture mir-checks with
definite=0.

Residual, honest: a bound-result store kept by a
pick scrutinee stays rejected — an owned choice
payload cannot be picked from a temporary
(CAT0201 by design), and the plain-payload forms
carry no guard to keep, so there is no legal
form to admit there. A return whose handed-back
value is a `Maybe` (`return table.insert(...)`,
`return makers.try_push(m)`) stays conservative
CAT0202: the handed-back payload's closure
provenance cannot yet be proven to the return
summary, and a direct `try_push(m)` after the
carrier's last call rejects the same way in a
bound context. A helper store whose body returns
a value (`fn stash(...) -> Int32`) is not a
proven keeping store; the Unit form is exact.
Closure-literal sibling stores and a sequential
second claim / recursion re-entry (take-once
panic) are unchanged.

Union gate (both lanes, coordinator): product
build clang++ 18.1.3 + LLVM SDK 23.1.3,
`run_all_tests.sh` rc0 — frontend 1944 counted,
property fuzz 922/922, robustness 52, mir-check
passed — and ctest 18/18.
