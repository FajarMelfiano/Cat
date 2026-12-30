# i66 file I/O: confined byte buffers and `std.fs` (2026-12-30)

Lane on basis `a7882804` (integrasi65 head). The i65 probe
recorded that binary file I/O had no honest spelling: a
`Vec[UInt8]`/`Span[UInt8]` foreign parameter was rejected by
name `CAT0115`, so `read` had no mutable destination the
compiler confines and binary write was unspellable. This
slice implements decision option A from that probe record —
a mutable byte-buffer foreign parameter symmetric to
`as_c_str()` — and builds the first Cat-written file wrapper
on it. Public names are provisional until the author
ratifies the 0.4 stdlib surface, exactly as `std.string`
names are; the semantics below are the tested contract.

## Confined byte buffers

- `raw Bytes` (read-only) and `raw MutBytes` (mutable) are
  borrowed pointer+length pairs, produced only by
  `as_bytes()` / `as_mut_bytes()` and confined to a matching
  `foreign c` parameter inside `raw { }`, the same fence as
  the `raw CStr` borrow from `as_c_str()`. One Cat argument
  expands to the two C arguments (pointer, length), so the
  length travelling to C is the owner's real length: there
  is no separate count parameter to lie about, and a partial
  write resumes from an owner sub-span with no copy.
- Producers: `as_bytes()` on `Vec[UInt8]`, `Span[UInt8]`,
  `Array[UInt8, N]`, `Str` and `String` (text bytes include
  an interior NUL; the explicit length replaces the CStr
  terminator scan, so no O(n) scan and no `Result`);
  `as_mut_bytes()` only on owned mutable `Vec[UInt8]` /
  `Array[UInt8, N]`. A `Span` is a read-only view and text
  carries a UTF-8 invariant, so neither lends mutable bytes;
  other element types have no proven byte layout. Each
  rejection names the producer that exists.
- The borrow is bound to its owner: while it is live the
  owner cannot mutate, move or drop (`CAT0202`/`CAT0201`);
  `raw MutBytes` is the exclusive borrow, so a second
  mutable borrow and reading the owner through a method or
  span conflict the same way. An empty buffer lends a valid
  one-byte dummy address with length 0, never a null,
  dangling or one-past pointer.
- Anti-laundering: the value cannot be stored in a field,
  element, tuple or static, returned, captured by a closure,
  passed to Cat or generic code, printed, interpolated,
  compared, indexed, borrowed again, or cast — `b as USize`
  is rejected, so the pointer cannot be laundered into a
  safe integer the way a hand-declared `USize` foreign
  signature can inside `raw { }` (that remains the raw
  contract's responsibility, recorded in the i65 probe).
  A read-only borrow never upgrades to `raw MutBytes` and a
  mutable borrow does not downgrade to `raw Bytes`; produce
  the form the signature declares. A raw borrow return and
  a bare (non-`raw`) spelling are rejected by name
  `CAT0115` with tutors.
- Naming note for the author: `Bytes` was a deleted legacy
  type name; this slice reuses it for the confined borrow
  (the i65 probe's suggested spelling). If the author
  prefers a name with no legacy history, the rename is
  mechanical before ratification.

## `std.fs`

`stdlib/std/fs.cat`, imported as
`import std.fs.{ File, IoError, remove_file }`:

- `File` is an opaque move-only handle (private `fd` field,
  consuming `close(self)`, double-close unspellable) with
  `create` / `append` / `open_read`.
- `write_bytes(ref Span[UInt8])` writes every byte, resuming
  after a partial write (the unwritten suffix is copied once
  because a `Span` has no sub-span form; the whole-write
  path copies nothing). `write_text(ref Str)` writes the
  UTF-8 bytes including an interior NUL and resumes over a
  byte-range sub-view with no copy.
- `read_chunk(ref mut Vec[UInt8])` is one read syscall into
  pre-sized owned bytes; `read_bytes()` reads to EOF in
  8192-byte chunks, binary-exact; `read_text()` validates
  strict UTF-8 (overlong, surrogate, above U+10FFFF and
  truncated sequences are `invalid_utf8`, never a broken
  `String`) and decodes scalar by scalar.
- `size()` is `lseek` size with the position restored;
  `remove_file(path)` unlinks. Errors discriminate through
  the must-use `Result[T, IoError]` choice (`bad_path`,
  `open_failed`, `read_failed`, `write_failed`,
  `close_failed`, `remove_failed`, `invalid_utf8`).
- No pointer is laundered through `USize` anywhere in the
  module; paths cross as `raw CStr`, buffers as the confined
  pair. Linux flag values are spelled in the module (only
  GNU/Linux x86_64 is proven); `open` is declared with a
  fixed third `mode` argument, ABI-correct on x86_64 SysV.

## Still open, not decided here

- **errno**: no honest value yet. `__errno_location` cannot
  be declared (foreign names start with a lowercase letter
  and there is no linkage alias), and its return would need
  a confined raw pointer form. Inventing a builtin errno
  accessor or a linkage-alias spelling is a material
  surface decision for the author, so every failure still
  collapses to its named `IoError` case: not-found and
  permission-denied are both `open_failed`, and an
  interrupted syscall surfaces as a failure instead of being
  retried. Options are recorded in the i65 probe changelog.
- **Close-on-drop**: still no builtin `Drop` contract; a
  forgotten `close` leaks the descriptor until process
  exit. The consuming `close(self)` plus must-use `Result`
  is the guard.
- **Arguments/environment, returned C strings, `stat`
  metadata, stdin/stdout/stderr handles**: unchanged from
  the i65 probe record; each needs its own author decision.
- Owner index reads (`data[0]`) while a `raw MutBytes` is
  live follow the existing Cat index-read borrow treatment
  (shared, sequential, owner mutation still `CAT0202`);
  method/span reads of the owner conflict as exclusive.

## Evidence

- Native `foreign-c-bytes-native`: binary 0..=255 twice,
  sub-span tail, empty buffer, interior-NUL text bytes,
  Array write/read, EOF read — exact stdout debug and
  release (`write=512`, `read=521`, `sum=20043382`).
- Native `std-fs-fileio-native`: `write=512`, `size=519`,
  `len=519 sum=19861158`, chunked read + EOF,
  `invalid_utf8` on the binary file, multibyte text
  round-trip (`text-len=11`), named open/remove failures —
  exact debug and release; probe files remove themselves.
- Whole-program sanitizer relink of both fixtures
  (`claw llvm` → `claw-runtime-ir
  --whole-program-sanitizer` → SDK clang
  `-fsanitize=address,undefined,leak`, leak detection on):
  exact stdout, exit 0, no report.
- Frontend: 24 new `foreign_c/i66_*` confinement negatives
  (return, bare spelling, annotation, store, return value,
  cast-to-`USize`, Cat/generic argument, closure capture,
  print, f-string, both mismatch directions, owner
  mutate/move, second mutable borrow, owner read, wrong
  element, Span/text mutable producers, outside `raw`,
  compare, index); the legacy-type loop drops `Bytes` (now
  the confined spelling, rejected bare by name).
- Gates on this lane: frontend runner 2124 counted cases
  pass; native direct runner passes (2096 recorded
  commands). Built with the LLVM SDK 23.1.3 clang (the CI
  clang 18 is absent from this VM after toolchain drift);
  the `libzstd.a` path in the local build directory points
  at the restored copy under `~/workspace/tools`.
