# borrowing

`ref` (read) and `ref mut` (write, through to the owner) borrows,
including field borrows. There is no lifetime syntax written by the
user; the compiler checks that a borrow does not live longer than
its owner, and error messages never discuss lifetimes.
Adapted from the native fixtures `revise_ref_scalar_borrow.cat` and
`revise_ref_mut_scalar_write_through.cat`.

Compile+run from the repository root:
`claw build src/examples/borrowing/main.cat /tmp/borrowing && /tmp/borrowing`

Expected output (kept exact by the `public-examples-default` ctest):

```text
41
41
41
42
43
5
11
12
```
