# Integrasi49 residual/audit: Arena/Pool carrier stores exact, carrier pop/replace of a guarded sibling CAT0202 — 2026-12-28

Lane residual/perf/audit on integrasi48 (`f1f1d889`,
frontend 1818): adversarial claim/self-store/dispatch
probes, depth/Map-remove/compile/binary measurement,
and false-reject hunting. Two proven defects in one
family were closed exact; no syntax, appendix entry,
or status change. A brief for independent hard
testing on public material only was prepared
separately for the coordinator.

## RED proven and root cause

False-reject: every storing builtin with an fn-deep
argument through an Arena/Pool slot carrier rejected
`CAT0202` at the basis — `g.push(closure)`,
`g.replace(0, closure)`, `g.insert(2, closure)`,
pushing a guarded sibling, and deriving `g.span()` /
`g.get(...)` where `g` is the `try_get_mut` payload
holding a `Vec[fn]`/`Map[Int32, fn]` — while the Map
`get_mut` form and the plain-`Int32` Arena form were
exact. This was the recorded i48 residual (push
sibling into a Vec inside an Arena/Pool slot). Root:
the Arena/Pool payload's guard clone is tagged with
the payload binding's key at the container root with
no element step and `ref mut` kind, so it is not a
strict ancestor of the place path and the candidate
dedup by root+path dropped it from the candidate
set; the receiver/derived place clone therefore
conflicted with the carrier's own borrow family. The
Map carrier's place path sits one element step
deeper than its shared-kind guard, which is why only
the Arena/Pool form rejected.

False-accept found beside it: popping or replacing a
guarded sibling through the same Map slot carrier
that stored it passed `check` and build at the
basis, dropped the sibling's environment, and the
carrier's later call read stale state (`false`
instead of `true`), while the direct container
pop/replace stayed `CAT0202`. Root: the Map
`get_mut` payload token is shared-kind (writability
proven separately), so the extracting receiver
borrow never kind-conflicted with the stored-element
guard.

## Fix

Candidate acquisition now nests the place clone
under the source carrier binding's own borrow family
(guard clones tagged with that binding at or above
the place path, stored-element guards excluded),
for the direct receiver and for carriers derived
through the root ident (`g.get(...)`, `g.span()`);
the single-token reborrow path suspends the same
family keys. Only a carrier binding (view/carrier
type) has a family to suspend — an owned root
(`go(ref mut h)` over a holder whose stored closure
borrows its sibling) keeps conflicting with its
guard, which the frontend suite's dispatch-workspace
case pins. Extracting builtin receivers
(`pop`/`remove`/`replace`/`reset`) now conflict
with a stored-element guard on the receiver
whatever kind the carrier encoding gave the token;
the guard a bound-result store itself retargeted
(`replace(1, m)` keeping the sibling, old element
bound) stays exempt.

## Fixtures

Native exact debug and `--release`:
`revise_i49_carrier_store_native` (Arena/Pool push,
Arena replace, Arena Map insert+get, Arena span,
guarded sibling push through Arena and Pool; output
`true/0` twice, `false/true/0/true/0`, `true/0`,
`true/true/0` twice). Bad `CAT0202`: arena mutation
while the carrier is live, arena reset after a
guarded sibling push before the carrier's last call,
and carrier pop/replace of the guarded sibling in
Map and Arena forms.

## Negative probes (no hole)

Claim: accessor through if/tuple/Vec/nested closure,
contract and generic-contract dispatch, Hash/Equal
dispatch during Map insert/get, Show in f-string,
manual/derive/generic Default — second live claim
`CAT0202`, single-call pairs exact. Self-store:
Vec push/assign/replace, Map insert, Arena alloc,
Queue push, field and Maybe field assign, generic
stash — grow before the last call `CAT0202`,
call-then-grow exact; closure-parameter stash stays
conservatively `CAT0202` in both forms. Assign
sibling into a slot from a new-key insert or a
harmless alloc beside an unknown slot remains the
recorded conservative false-reject; it was not
changed in this lane.

## Perf measurement (basis binary, contended VM)

Load about 1.7 during measurement; medians of 3
(compile) and 7 (runtime), stdout verified.
Compile: hello check 0.008s, build --release
0.041s, exe 6,104 B; depth50/100/200 check
0.075/0.098/0.339s, build --release
0.274/0.954/3.228s, exe 9,200/12,064/17,744 B;
repr200 check 0.079s, build --release 0.196s, exe
6,104 B. Runtime release: Map insert+get 100k
7.0ms (exe 8,440 B); remove front/mid/even/back
100k 9.7/9.3/7.7/9.2ms (exe about 9.0–9.1 KB);
mixed churn 29.3ms (exe 10,088 B). No regression
against the i48 dense-hole numbers beyond machine
contention; binary sizes unchanged.

## Gate

- Product build rc=0 (clang 23.1.8 driver, LLVM SDK
  23.1.3; local clang 18 gate not run in this lane).
- Frontend suite full: `[frontend/pass] 1824 counted
  cases` rc=0 (1818 basis + 1 legal + 5 bad i49).
  The first run caught a real regression from an
  early form of the family scan (owned-root guard
  suspension letting the dispatch-workspace
  self-store pass); the scan is now carrier-only
  and the suite is green.
- Native fixture exact debug and `--release`,
  identical 16-line output.
- Robustness 52 cases rc=0; property fuzz gate 922
  cases rc=0.

## Honest residual

- Assign sibling into a new-key insert slot or a
  harmless alloc slot beside an unknown slot stays
  a conservative false-reject (carrier place does
  not name the key/id slot).
- Annotated tuple-closure payloads outside
  Anchor/Array/Pool stay `CAT0113` staged while the
  inferred form runs; generic methods stay
  `CAT0002`. Both are surface decisions for the
  author, not decided in this lane.
- Closure-parameter stash of a guarded sibling
  stays conservatively `CAT0202` in its legal form.
