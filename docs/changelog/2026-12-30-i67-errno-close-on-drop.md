# i67 confined errno, `IoError` codes/categories, EINTR retry; close-on-drop blocker (2026-12-30)

Lane on basis `711fb858` (i66 head). The i65 probe recorded
two file-I/O blockers and i66 closed the byte-buffer one,
leaving errno and close-on-drop open. This slice implements
the i65 probe's errno option B second form -- a narrow
builtin that reads errno immediately after a failing call
inside the same `raw` region, keeping pointers out of the
surface entirely -- and pins close-on-drop as a material
author decision with its reproducer, because no `Drop`
contract is ratified anywhere in the PRD. Public names
(`errno`, `IoErrorKind`, the `IoError` payloads) are
provisional until the author ratifies the 0.4 stdlib
surface, exactly as the `std.string`/`std.fs` names are;
the semantics below are the tested contract.

Probe first, on the i66 compiler: `__errno_location` cannot
be declared (`CAT0111`, foreign names start with a lowercase
letter), `errno()` was undefined (`CAT0102`),
`implements ProbeFile with Drop` is `CAT0109` unknown
contract, and opening without closing succeeded 4093 times
under `ulimit -n 4096` before every open failed -- the leak
is real and reachable today.

## Confined `errno()`

- `errno() -> Int32` is a builtin external contract, called
  only inside `raw { }`, intended immediately after the
  failing foreign call in the same block so no other foreign
  call can overwrite the code. Outside `raw` it is `CAT0115`
  with a tutor showing the capture form; a closure body is
  not a raw region even when the closure is created inside
  one.
- No pointer crosses the surface: admission pins the exact
  `Int32()` signature under the `errno` linkage name and
  the backend lowers the call to a `__errno_location` load
  declared in the backend only. There is no raw pointer
  return, no `USize` laundering spelling, and the name
  cannot be redeclared by a Cat function or a `foreign c`
  signature (duplicate declaration), nor used as a value.
  MIR/LIR track it as an external call with the
  unsafe-boundary safety tag, like every `foreign c` call.
- Reading errno after a *successful* call yields whatever
  stale value the thread holds; the contract is capture
  immediately after the call and consult the code only on
  the failure branch, which is how `std.fs` uses it.

## `std.fs` codes, categories, EINTR

- Every syscall failure variant now carries the captured OS
  code: `open_failed(code)`, `read_failed(code)`,
  `write_failed(code)`, `close_failed(code)`,
  `remove_failed(code)`. `IoError.code()` returns it as
  `Maybe[Int32]`; `bad_path` and `invalid_utf8` are not
  syscall failures and return `None`. A zero-progress or
  impossible-count write/read reports code 0, meaning the OS
  reported no error.
- `IoError.category()` returns the new `IoErrorKind`:
  ENOENT (2) `not_found`, EPERM (1)/EACCES (13)
  `permission_denied`, EINTR (4) `interrupted`, EEXIST (17)
  `already_exists`, EINVAL (22) and the two non-syscall
  failures `invalid_input`, everything else `other` with the
  exact code still available. Linux numbers, stated like
  the flag values: only GNU/Linux x86_64 is proven.
  Not-found and permission-denied no longer collapse into
  one `open_failed`.
- EINTR is retried, in a loop, by `open`/`read`/`write`
  (including partial-write resume)/`lseek`/`unlink`.
  `close` is the one exception: on Linux the descriptor is
  already released when `close` reports EINTR, so retrying
  could close a reused descriptor; the failure surfaces as
  `close_failed(4)`, category `interrupted`, distinct from
  every other close failure, and the handle is consumed
  either way.

## Close-on-drop: blocker, author decision needed

No builtin `Drop` contract exists and none is ratified in
the PRD (the builtin contract list is `Show`, `Default`,
`Send`, `Sync`, `Hash`, `Equal`); inventing one here would
be a material semantic decision taken without the author,
so this slice does not. The pinned evidence:

- `implements ProbeFile with Drop` is rejected `CAT0109`
  (fixture `foreign_c/revise_i65_fileio_drop_contract.cat`,
  already in the frontend runner), and a user-declared
  contract named `Drop` is ordinary and never called
  automatically at scope exit (i65 probe).
- Reproducer: a loop that creates a `File` and drops the
  handle without `close` succeeds 4093 times under
  `ulimit -n 4096`, then every open fails -- re-measured on
  the i66 compiler for this lane. The consuming
  `close(self)` plus must-use `Result` remains the only
  guard; forgetting it leaks the descriptor until process
  exit, recorded in `stdlib/std/fs.cat`, not hidden.

Options for the author, none taken here:

A. Ratify a builtin `Drop` contract: compiler-called
   exactly once per owned value, reverse declaration order,
   no resurrection, with panic/reentrancy rules, interaction
   with `close(self)` (a consumed handle must not drop),
   containers of droppable elements, `Arena`/`Pool`
   payloads, closure captures, and the borrow rules while a
   drop runs all decided. `File` then closes on scope exit
   and explicit `close` stays for reporting the failure.
B. Decide resource shapes rely on consuming `close` plus
   must-use `Result` and accept leak-on-forget as documented
   behaviour, possibly with a dead-code-style warning when a
   `File` handle is dropped unused -- a narrower diagnostic
   decision that still needs ratifying.
C. A scoped/borrowed handle form (open inside a scope
   combinator) instead of a general `Drop` contract; the
   surface form is itself undecided.

One adjacent gap closed on the way: a `share fn` inherent
method of a `share choice` was rejected by sema and never
exported, unlike a `share shape`'s methods, so `IoError`
could not offer `code()`/`category()` across the module
boundary at all. Sema and the workspace exporter now treat
share shape and share choice alike (fixture
`revise_cross_module_choice_methods` check-pass; the
non-shared choice method stays rejected `CAT0110`).

## Evidence

- Native `errno-native`: missing open and second unlink
  report `code=2` (ENOENT) captured in the same raw block —
  exact debug and release.
- Native `std-fs-errno-native`: `open_failed(2)`
  not-found from a real syscall, `open_failed(20)` other
  (ENOTDIR through a regular file), `bad_path` code none
  invalid-input, permission/interrupted/already-exists/
  invalid categories pinned by constructed codes 13/4/17/22
  (this gate runs as root, where a chmod-000 file still
  opens, so a real EACCES syscall is not reachable here),
  remove-again `remove_failed(2)` — exact debug and
  release. `std-fs-fileio-native` unchanged except the two
  failure lines now carry `(2)`.
- EINTR fault injection (`native-eintr-fault`, LD_PRELOAD
  interposer `fault_injection/eintr_syscalls.c`): 14 exact
  executions, debug+release — control, first two
  open/write/lseek/read/unlink calls failing EINTR and
  retried to the plain success output, and close failing
  EINTR reported as `close_failed(4)` category
  `interrupted` without retry. Registered in ctest and
  `run_all_tests.sh` beside the alloc-fault suite.
- Frontend: 6 new `foreign_c/i67_errno_*` negatives
  (outside raw `CAT0115`, arity `CAT0104`, Cat and foreign
  redefinition `CAT0105`, as-value `CAT0116`, closure body
  `CAT0115`) plus the share-choice-method workspace pass;
  frontend runner 2131 counted cases pass. Importing a
  `share fn errno` from another module is likewise
  `CAT0105` duplicate imported name (probed).
- Native direct runner passes (2108 recorded commands).
  Whole-program sanitizer relink of the errno, std.fs
  errno, std.fs fileio and EINTR fixtures (`claw llvm` →
  `claw-runtime-ir --whole-program-sanitizer` → SDK clang
  `-fsanitize=address,undefined,leak`, leak detection on):
  exact stdout, exit 0, no report, no leftover probe
  files.
- Docs: syntax appendix 200 entries (130N/6C/62R/2?, one
  new group 9 N entry for `errno()`, basis `711fb858`);
  doc tests pass. Built with the LLVM SDK 23.1.3 clang
  (the CI clang 18 is absent from this VM after toolchain
  drift, as on the i66 lane).
- Residual, honestly: close-on-drop above (author
  decision, options A/B/C); errno/category names and the
  Linux code mapping are provisional pending the 0.4
  surface ratification; a real EACCES/EPERM syscall
  category is unproven under root (mapping pinned by
  construction); `errno()` read after a successful call is
  a stale value by contract, consulted only on failure.
