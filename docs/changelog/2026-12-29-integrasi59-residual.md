# Integrasi59 residual: Maybe bound-result store in a return value, helper store returning a value — 2026-12-29

Lane residual on integrasi58 (`328289ea`).
The integrasi57 residual list named two
conservative families: a `Maybe` bound-result
store in a return value
(`return table.insert(1, Bag { fs: vec[m] })`,
`return makers.try_push(m)`) and a proven
helper store whose body returns a value
(`fn stash(...) -> Int32`). Probing the basis
binary confirmed both false-reject with exactly
one `CAT0202`, and found one neighbouring
false-accept, fixed here too. No syntax,
appendix, or ledger change.

## False reject: return Maybe store

On the basis, `return table.insert(...)`
(existing and new key, branch, pick arm,
aggregate, `Some`/Vec wrap, early return,
second store, implicit tail, parameter
container, direct maker) and
`return makers.try_push(m)` (Vec and Queue,
branch, tail) rejected `CAT0202`, where the
bound forms were exact; `return q.try_push(Bag
{ fs: vec[m] })` was already exact. The
extraction returns beside them
(`return bags.pop()`, `return
table.remove(ref key)`, `return makers.pop()`)
rejected the same way.

Three roots. Sema view-source resolution gave
`pop`/`remove`/`replace` results the receiver's
provenance and `try_push` the argument's, but
`Map.insert` was missing, so its `Maybe[old]`
result read as an unproven escape; `insert` now
joins the receiver-provenance group, limited to
a `Map` receiver (`Set.insert` returns `Bool`).
Return-escape checking collected the extraction
receiver container as a carrier the return value
brings along, where only the extracted element
travels and the container stays in the frame;
a builtin `pop` (Vec/Queue) or `remove` (Map)
receiver is no longer collected, while its
arguments still are, so a carrier travelling in
the same return value or stashed into a
parameter container before the store still
escapes with exactly one `CAT0202`. And a
direct maker stored after the carrier's last
call (`println(f()); val kept =
makers.try_push(m)`, assign, push/helper
argument, discard, plain `push`/`insert`/
`replace`, helper and generic helper) had no
live guard left to retarget, so no keeping-store
exemption was recorded and the plain-`fn`
provenance pair check rejected the store the
carrier-alive form proves exact; a proven
keeping store now records the exemption for a
maker with no live borrow, and the pair check
takes the entry itself as the proof.

## False reject: helper store returning a value

On the basis, a proven helper store returning
`7`, a tail `7`, `kept.len() as Int32`,
`Some(kept.len() as Int32)`, `"kept".to_string()`,
another `Bag`, a bind or assign of a header
read, two stored arguments, a generic, a
forwarding return or bind, a method store, and
a bound-result argument all rejected `CAT0202`
where the `Unit` form was exact. Root: the
helper proof's mention walk treated a literal
as mentioning the stored value, and its
statement loop admitted almost no call in a
return, bind, or assign beside the store.

Fix: a literal mentions no binding, and the
proof reads a harmless-expression grammar
beside the store — literals, other bindings,
projections, arithmetic/casts, aggregate and
wrapper literals of harmless parts, a
capture-free closure, a header read
(`len`/`is_empty`/`capacity`) of a place other
than the value, and `to_string` on a text
literal — in return, bind, assign, tail, and
statement positions, with the proven target
admitted only as a header read's receiver,
nested in a cast/`Some`/binary included. A
return before the store (bare, harmless, or
header read), an early return, a pop or
assign-over of the target, and returning the
container still fail the proof: the value drops
on that path or the element can drop before the
carrier's last use. A binding shadowing a
parameter also fails the proof, so a mention is
never ambiguous.

## False accept: discard try_push

Beside the integrasi58 discard audit:
`val _ = q.try_push(Bag { fs: vec[m] })` and
`val _ = makers.try_push(m)` passed `check` on
the basis while the carrier is called after.
Unlike `insert`/`replace`, which always store
the incoming element and hand the old one to
the discard, `try_push` may hand the incoming
element itself back, and the discard drops it
at the end of the statement. A discard-bound
`try_push` of a guarded element now keeps the
ordinary move conflict, exactly one `CAT0202`
(direct, aggregate, and branch-tail forms
pinned); a discard after the carrier's last
call stays exact.

## Fixtures

One native legal fixture (return insert and
try_push in every context above, extraction
returns, direct-maker stores after the
carrier's last call, and the returning-helper
forms; exact debug and release, 147 stdout
lines, mir-check definite=0) and ten check-fail
fixtures, each exactly one `error[CAT0202]`:
return insert beside the carrier and after
stashing it, bound insert then remove before
the carrier's last call, discard try_push
(Bag, maker, branch tail), and a returning
helper that pops the container, returns before
storing, returns a popped element to a discard,
or assigns over the container. The seven
dangerous forms already rejected on the basis;
the three discard try_push forms passed
`check` on the basis.

## Gate

- Product build rc=0 with clang++ 18.1.3 + LLVM
  SDK 23.1.3.
- Frontend suite full: `[frontend/pass] 1970
  counted cases` rc=0 (1959 basis + 1 legal +
  10 bad i59); each bad fixture exactly one
  CAT0202, the legal fixture clean.
- Native direct suite full rc=0, including the
  i59 fixture exact debug and `--release`
  (147 stdout lines).
- Mir-check suite rc=0, including the i59
  fixture (definite=0, LIR gate pass).

## Honest residual

- A direct maker handed to a helper while the
  carrier is still alive
  (`stash_maker(m, ref mut makers); println(f())`,
  plain, generic, and returning forms) stays
  `CAT0201` (moved while borrowed), unchanged
  from the basis; the tuple-parameter and
  aggregate-wrapped forms are exact.
- A bound extraction kept intact beside a live
  carrier (`val gone = table.remove(ref key)`
  after a bound insert, carrier called after)
  stays conservative `CAT0202`; the return
  extraction is exact, the guard transfer to a
  bound extraction is not proven.
- A helper whose body stores in a branch, or
  returns an arbitrary call (`return compute()`),
  an f-string, or a `println` statement beside
  the store stays conservative `CAT0202`; only
  the harmless grammar above is proven.
- A helper returning the bound-result store
  itself (`return kept.try_push(bag)`,
  `return table.insert(1, bag)`) stays
  conservative `CAT0202`: the caller's discard
  or bound-result guard transfer is not proven
  for the helper form.
- Consuming a `try_push` result through a
  helper argument while the carrier lives
  (`drop_maybe(makers.try_push(m))`) reports two
  `CAT0202`, pre-existing and unchanged; the
  discard form now reports exactly one.
