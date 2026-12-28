# ownership

`String` ownership: one owner, moved when passed/returned,
`clone()` for an independent copy, `Str` as a borrowed view.
Adapted from the native fixture `revise_string_owner.cat`.

Compile+run from the repository root:
`claw build src/examples/ownership/main.cat /tmp/ownership && /tmp/ownership`

Expected output (kept exact by the `public-examples-default` ctest):

```text
static literal
static literal
static literal
static literal
owned return
owned return
é
```
