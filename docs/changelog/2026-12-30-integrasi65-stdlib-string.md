# Integrasi65 stdlib: bundled Cat stdlib resolution, `std.string` StringBuilder + chars — 2026-12-30

Lane stdlib on integrasi64 (`6527721c`), the first 0.4
standard-library slice: the standard library starts being
written in Cat itself (ratified design decision
2026-12-23), not as hidden C++. Two parts: the compiler
mechanism that lets user code import a bundled stdlib
module, and the first module, `std.string`, with a string
builder and Char iteration. The public stdlib names are
provisional until the author ratifies the 0.4 surface; the
semantics below are what this slice is tested against.

## Probe: what existed before

- `stdlib/` was staged markers only — no `.cat` file, no
  prelude. The `std`/`core`/`sys` import roots bound
  opaque external items with no file behind them, so
  `import std.string.{ StringBuilder }` passed `check`
  with only an unused-import warning and could never run.
- `String` has `len`/`is_empty`/`capacity`/`as_str`/
  `clone`/`as_c_str` and no append/push/reserve surface;
  `String.from` is staged for every non-`Str` source, so
  there is no ratified way to finish a `Vec[UInt8]` byte
  buffer into a `String`. `Vec[UInt8]`/`Vec[Char]` exist
  and lower natively; `Vec.reserve`/`clear`/`truncate`
  are staged by name.
- Text iteration is `scan byte over text` (UTF-8 bytes);
  there is no Char scan surface. `Char.from(UInt32) ->
  Maybe[Char]` exists. A generic method cannot declare
  its own type parameters, so an `append_show` method on
  the builder is not spellable today; a generic free
  function with a `T: Show` bound is.

## Bundled stdlib resolution (compiler)

`std` and `core` are reserved roots owned by the bundled
stdlib tree: `import std.string.{ StringBuilder }`
resolves to `<stdlib>/std/string.cat`, loaded as an
ordinary module unit whose `share` surface is the export
contract, in single-file mode and inside a project alike.
The tree is found beside the compiler executable
(`stdlib/` next to `claw` or one level above it, which
covers the release tarball, a `bin/` install, and a dev
build directory in the repo); `CLAW_STDLIB_DIR` overrides
the location for packaging and tests. The working
directory and the project tree are deliberately not
searched, and a project folder named `std/` does not
shadow the bundled library (`import work.std...` still
names the workspace explicitly). A missing stdlib module
or item is a diagnostic naming the searched locations /
the actual shared surface, never an opaque binding that
fails later. The `sys` root and claw.toml dependency
roots keep their opaque staged bindings. The alpha
tarball now ships the `stdlib/` tree beside `claw`, and
the build fingerprint already hashes every loaded unit's
source, so a stdlib change invalidates cached objects
exactly like a project source change.

## `std.string` (Cat)

`StringBuilder` accumulates owned chunks (`Vec[String]`)
because Cat has no mutable byte-buffer surface yet (see
probe): appends copy the appended text exactly once into
a chunk, small pieces coalesce into the last chunk while
it is below a 64-byte threshold (bounded recopy, chunk
count about total/threshold for small appends), and a
large append becomes its own chunk that later appends
never recopy. `append_str(Str)`, `append_char(Char)`,
`append_string(String)` (moved in, no copy for a large
string), and the free function `append_show[T](ref mut
builder, ref T) with T: Show` (exactly `value.show()`)
cover the append surface; `len()` is UTF-8 bytes,
`is_empty()`, `reserve(extra_bytes)` grows the chunk
index for about that many more appended bytes (real
allocation, retained after placeholder pops; exact
capacity is not a program contract, as with
`Vec.capacity()`), `clear()` drops the text and keeps
the capacity, and consuming `finish()` joins pairwise —
each byte copied once per join level,
ceil(log2(chunk_count)) levels, instead of once per
append as a naive fold would. All chunks are
`Str`/`String`/`Char`/`Show` renderings, so the result
is UTF-8 by construction and no scalar is ever split.

`chars(text: Str) -> Vec[Char]` is the stdlib spelling
of Char iteration while no Char scan surface exists: a
strict UTF-8 decoder (overlong forms, surrogates, and
values above U+10FFFF are not scalars) over
`scan byte`. A `Str` is UTF-8 by construction, so
invalid input cannot arise from safe Cat today; the
decoder still defines it — one U+FFFD per invalid byte,
resynchronizing at the next byte — instead of silently
dropping text. There is no lazy iterator surface in Cat
yet, so the result is an owned `Vec[Char]`.

## Evidence

`revise_std_string_builder_native.cat` (single-file
import; Str/Char/owned/Show appends, coalescing over
1000 small appends, large-append integrity, reserve,
clear/reuse, empty finish, `chars` over 1–4-byte scalars
and a builder round-trip) and
`revise_std_string_workspace/` (project import beside a
workspace module) exact debug+release in the native
runner; frontend negatives `revise_bad_std_missing_module`,
`revise_bad_std_missing_item`, `revise_bad_std_root_alone`.
Gate numbers are recorded in the lane report; the syntax
appendix gains one group 1 N entry (199 entries
129N/6C/62R/2?) and the G2 ledger gains
`G2-STDLIB-STRING` (510 IDs, 102/284/124).

## Residual / author decisions

- Public names (`std.string`, `StringBuilder`,
  `append_str`/`append_char`/`append_string`/
  `append_show`, `reserve`, `finish`, `chars`) and the
  `std` vs `alloc/string` layering are provisional.
- A byte-buffer builder with O(n) finish needs a ratified
  `String.from` byte source (UTF-8 validation and failure
  shape undecided) or a mutable `String` append surface;
  neither is invented here.
- `append_show` is a free function only because generic
  methods are not supported yet; whether it becomes a
  method later is a surface decision.
- No `as_str` view on a builder (chunks are not
  contiguous), no lazy Char iterator, no prelude: every
  stdlib item is imported explicitly.
