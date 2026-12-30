# i65 file I/O probe: what the proven `foreign c` boundary can build (2026-12-30)

Probe lane on basis `6527721c` (integrasi64), ahead of the 0.4
stdlib written in Cat itself. Question: with the foreign
boundary proven today — scalar parameters/returns
(`Int32`/`Int64`/`UInt32`/`UInt64`/`USize`/`Float32`/`Float64`)
plus a borrowed `raw CStr` parameter from `as_c_str()`, calls
only inside `raw { }`, `[link] libraries` for non-libc linking —
how much of file I/O can a safe Cat wrapper honestly build,
keeping raw pointers inside the wrapper? No public API is
ratified or invented here; the wrapper below is probe code.

## Proven reachable today

Fixture `compiler/claw_tests/codegen/native/fixtures/revise_i65_fileio_probe.cat`,
registered as the native `i65-fileio-probe` case, exact stdout
in debug and release, and exact again under the whole-program
sanitizer relink (`claw llvm` -> `claw-runtime-ir
--whole-program-sanitizer` -> SDK clang
`-fsanitize=address,undefined,leak`, leak detection on):

- An `Int32` fd held in a move-only `shape` is a workable
  opaque handle: shapes move even with plain fields (copying
  the handle is `CAT0201` use-of-moved), a consuming
  `close(self)` makes double-close unspellable, and in a
  workspace module a non-`share` `fd` field is private to the
  defining module (`CAT0110`), so the raw fd does not escape
  the wrapper. `FILE*` is not reachable (a `raw CStr` return
  is rejected by name `CAT0115`, fixture
  `revise_foreign_c_cstr_rejected.cat`), and is not needed:
  the fd is the handle.
- Text write is honest: `open(path, 577, 420)` /
  `write(fd, t, len)` / `close(fd)` with the path and payload
  borrowed through `as_c_str()`. Create/truncate, append
  (`1089`), `lseek` size, and `unlink` all cross as scalars.
  Interior-NUL text is a named `bad_text` failure, never
  truncation. One measured cost: a partial write cannot
  resume from a pointer offset (no `raw CStr` arithmetic, a
  sub-view is `NotTerminated`), so the probe copies the
  unwritten suffix into a fresh `String` and retries.
- Errors discriminate through an ordinary
  `Result[T, ProbeIoError]` choice (`open_failed`,
  `bad_text`, `write_failed`, `read_failed`, `invalid_utf8`,
  `close_failed`, `remove_failed`), must-use as usual.
- stdin/stdout/stderr are fds 0/1/2: `write(1, ...)` and
  `read(0, ...)` and `isatty` all cross as scalars (probed
  outside the fixture, since the gate runner owns stdin).

## Blockers, each with a reproducer

1. **No byte buffer crosses.** `Vec[UInt8]`, `Span[UInt8]`, and
   `ref mut UInt8` foreign parameters are rejected by name
   `CAT0115` (fixtures
   `foreign_c/revise_i65_fileio_vec_buffer.cat`,
   `revise_i65_fileio_span_buffer.cat`). Consequences: binary
   write is unspellable, and `read` has no mutable destination
   the compiler confines. The probe's text read fills an owned
   `String` of spaces through the read-only `raw CStr` borrow
   and validates UTF-8 (state carried across 64-byte chunk
   boundaries; truncated, surrogate, and overlong sequences
   are named `invalid_utf8` failures) before exposing text.
   That works mechanically — including a multibyte character
   split across chunks — but it writes through a const borrow
   and transiently breaks the `String` UTF-8 invariant inside
   the wrapper (an unvalidated binary read demonstrably puts
   NUL and `0xFF` bytes into a `String` that then prints them
   raw). It is a probe workaround, not a stdlib foundation.
   `String.from(Span[UInt8])` is likewise staged (`CAT0113`),
   so even owned bytes have no ratified path into text yet.
2. **No errno value.** Every failure collapses to `-1`.
   `__errno_location` cannot be declared (foreign names must
   start with a lowercase letter, `CAT0111`, and there is no
   linkage-name alias), `strerror`/`getenv` return `raw CStr`
   (rejected by name), and the libc `syscall()` wrapper returns
   `-1` with errno set, the same wall. `perror` prints the
   message to stderr as a side effect but yields no value for
   a `Result`. So `open_failed` cannot yet distinguish
   not-found from permission-denied from too-many-open-files.
3. **No close-on-drop.** There is no builtin `Drop` contract
   (`CAT0109` unknown contract; fixture
   `foreign_c/revise_i65_fileio_drop_contract.cat`), and a
   user-declared contract named `Drop` is never called
   automatically (probed: scope exit runs no user code). A
   forgotten explicit `close` leaks the fd until process exit
   — probed by opening without closing until the process hit
   its fd limit (4093 opens succeeded under `ulimit -n 4096`,
   then every open failed). The consuming `close(self)` plus
   must-use `Result` is the only guard today.
4. **No program arguments or environment surface.**
   `fn main(args: Vec[String])` is `CAT0111` (fixture
   `foreign_c/revise_i65_fileio_main_args.cat`); `getenv`
   returns `raw CStr`, rejected by name. There is no foreign
   global access either (`environ`, `stdout`).
5. **Pointer laundering through `USize` is possible and must
   stay a raw-only responsibility.** Because foreign
   declarations are trusted inside `raw { }`, declaring
   `getenv(...) -> USize`, `malloc(USize) -> USize`,
   `read(fd, USize, USize)`, `free(USize)` compiles and runs:
   a binary file copy and an environment print both work that
   way (probed). Nothing checks confinement, nullability, or
   freeing. This is the existing raw contract working as
   designed, but it means the stdlib must not be built on
   laundered pointers if the wrapper is to stay safe by
   construction; the typed buffer/handle forms below are what
   keep the compiler able to confine the boundary the way it
   confines `as_c_str()`.

Also measured: `stat`/`fstat` need a struct buffer (same
blocker as 1), so metadata beyond `lseek` size is out of
reach; flag/mode constants are Linux numbers spelled in the
wrapper (only GNU/Linux x86_64 is proven, so this is honest
today and a portability decision later); `open` is variadic
in C and is declared with a fixed third `mode` argument,
which is ABI-correct on x86_64 SysV and should be stated
wherever the stdlib declares it.

## Decision options for the author (none taken here)

A. **Mutable byte-buffer foreign parameter**, symmetric to
   `as_c_str()`: a borrowed `raw Bytes`/`raw MutBytes` (name
   undecided) produced from `Vec[UInt8]`/`Span[UInt8]` by a
   must-use `Result`- or borrow-shaped API, confined to the
   foreign argument inside `raw { }`, owner unmutated in
   scope, length travelling with it so the wrapper cannot lie
   about the count. This single addition unblocks binary
   read/write, `stat` buffers, and honest partial-write
   resume. Fast/Safe/Simple: one confined form mirroring the
   proven `as_c_str` shape.
B. **errno access**: either a linkage alias spelling for
   foreign declarations (so `__errno_location` can be named,
   returning a confined raw pointer type — needs the raw
   catalogue decision), or a narrow builtin/wrapper contract
   that reads errno immediately after a failing call inside
   the same `raw` region. The second keeps pointers out of
   the surface entirely.
C. **Close-on-drop**: ratify a builtin `Drop` contract
   (compiler-called exactly once, in reverse declaration
   order, no resurrection, panic rules decided), or explicitly
   decide that resource shapes rely on consuming `close` plus
   must-use `Result` and accept the leak-on-forget semantics
   as documented behaviour. The probe shows the leak is real
   and reachable, so silence is the one option that is not
   honest.
D. **Arguments/environment**: extend `main` with an optional
   parameter form, or provide stdlib accessors once a
   returned-C-string ownership rule exists (the same decision
   that unblocks `getenv`/`strerror` text). Until then both
   stay unreachable from safe code, which the 0.4 lexer/parser
   prerequisites may already need (reading a source file named
   on the command line).
E. **Returned C string ownership** (pre-existing open item,
   restated because file I/O touches it): borrowed-with-owner,
   owned-copy, or confined-to-raw forms for `getenv` and
   friends, with nullability decided.

Recommended order if the author wants the smallest honest
0.4 slice: A first (it is the only blocker that makes binary
I/O and honest read possible at all), then B and C as the
error and lifetime contracts, D/E when the self-hosting
lexer needs argv.

## Evidence

- Native fixture exact debug+release (manual builds on basis
  `6527721c`; registered in `run_llvm_direct_tests.py`
  ADMITTED as `i65-fileio-probe`):
  `write=10 close=ok append=12 close=ok size=22`, read-back
  `hello cat` / `second line` / `len=22`, `nul=bad_text`,
  two `open_failed`, `remove=ok`,
  `remove-again=remove_failed`; the probe file removes itself,
  leaving the run directory clean.
- Whole-program sanitizer relink of the same fixture: exact
  stdout, exit 0, no ASan/LSan report.
- UTF-8 validator probed against external files: binary with
  interior NUL and `0xFF` -> `invalid_utf8`; `café 😀` ->
  length 11; a 2-byte character split at the 64-byte chunk
  boundary -> length 75; truncated sequence, surrogate
  (`ED A0 80`), and overlong (`C0 80`) -> `invalid_utf8`.
- Workspace probe (outside the fixture): `share shape` with a
  private `fd` field, `create`/`write_text`/consuming `close`
  as `share fn` methods, exact in debug and release; reading
  `f.fd` from the importing module is `CAT0110`.
- Negative fixtures registered in `run_frontend_tests.sh`:
  `foreign_c/i65_fileio_vec_buffer`,
  `foreign_c/i65_fileio_span_buffer`,
  `foreign_c/i65_fileio_drop_contract`,
  `foreign_c/i65_fileio_main_args`.
- No G2 label moves: this is a probe record, not an accepted
  feature slice, and no stdlib API is ratified by it.
