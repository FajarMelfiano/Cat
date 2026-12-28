# collections

`Vec` (`push`/`try_push`/`pop`), fixed-size `Array`, `Span`
as a borrowed window (`span`/`try_span`), `replace` for
owned elements, and `Pool[T, N]` with `Id[T]` handles
(`alloc`/`get`/`get_mut`/`try_alloc`/`try_get`/`reset`).
Adapted from the native fixtures `revise_vec_push_pop.cat`,
`revise_span_range.cat`, `revise_replace_owned.cat`, and
`revise_pool_native.cat`. `Set`/`Map`/`Queue` are still staged.

Compile+run from the repository root:
`claw build src/examples/collections/main.cat /tmp/collections && /tmp/collections`

Expected output (kept exact by the `public-examples-default` ctest):

```text
0
true
5
15
5
stored
99
3
60
out of range
a
z
bb
2
101
200
101
full
0
stale
```
