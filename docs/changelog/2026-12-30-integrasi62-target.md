# Integrasi62 target: fingerprint record, no display folders, no-op cache hit — 2026-12-30

Lane target on integrasi61 (`1f98eba6`), stages 0-2 of the
staged `target/` plan. No syntax, appendix, ledger, or CLI
wording change: a cache hit prints the same `Completed`
summary as a full build.

## Stage 0: measured baseline (basis binary)

Cold (target/ removed) and no-op rebuild, debug/release,
same machine, before any code change. Each figure is the
median of three medians of 5 runs, basis and after runs
interleaved on the same script; the VM is shared, so
absolute times move, ratios are the evidence. The basis created 14
empty display directories (debug; 13 release):
`target/build/{cache/{source,dependency,metadata},
intermediate/{ast,hir,mir,lir},objects,diagnostics,
fingerprints,incremental}` and
`target/<profile>/{deps,examples,symbols}`.

| case | cold median | no-op median | target bytes |
| --- | ---: | ---: | ---: |
| hello debug | 81.2 ms | 91.3 ms | 33,023 |
| hello release | 85.8 ms | 87.1 ms | 10,849 |
| collections debug | 193.8 ms | 178.0 ms | 58,741 |
| collections release | 191.0 ms | 174.0 ms | 16,879 |
| multi-module debug | 100.7 ms | 104.8 ms | 32,711 |
| multi-module release | 90.9 ms | 89.4 ms | 10,393 |

No-op was a full rebuild: cold and no-op medians are the
same work within machine noise.

## Stage 1: fingerprint record, display folders deleted

New module `compiler/claw_driver/driver_fingerprint.{h,cpp}`.
The fingerprint is SHA-256 over length-prefixed fields:
contents (never mtimes) of every loaded source file and
`claw.toml`, compiler version and ELF build-id, profile
and its flag set, target triple/spec, `[link] libraries`
in order, and the output path. After a successful
structured build the record is published atomically
(O_EXCL staging + validate-and-exchange inside the pinned
folder, identity judged before the build) to
`target/build/fingerprints/<package>-<profile>.json`,
with the SHA-256 of the executable and its `.cat.o` and
the per-input hashes. A user file or symlink at the record
path is refused byte-identical, like build-info; a
truncated/corrupted prior record (generator prefix kept)
is replaced after the rebuild it forces.

Only directories the build fills are created now:
`target/<profile>/`, its `build-info/`, and
`target/build/fingerprints/`. The display folders above
are no longer created or guarded; pre-existing ones are
left as they are and `claw clean` scopes still remove
them (`--cache` still removes only the legacy
`target/build/cache/`; giving it fingerprint meaning is
stage 3, not this slice). Standalone single-file builds
write no fingerprint and are unchanged.

## Stage 2: no-op cache hit

A build is a hit only when the recomputed fingerprint
matches the record exactly (package, profile, compiler
version/build-id, triple, link libraries, output/object
paths, input list) and the executable and `.cat.o` still
exist as regular non-symlink files (an explicitly named
output symlink is judged by its target, as a rebuild
would) hashing to the recorded values. A hit skips
lowering, admission, backend, and link; the frontend still
runs, so diagnostics and debug warnings are exactly a
full build's, and no artifact (executable, object, record,
build-info) is rewritten. Anything else is a miss and
rebuilds in full under the existing artifact guards:
changed source/toml/link/profile, added/removed module,
deleted or tampered executable/object, corrupt or partial
record, symlinked implicit artifact (refused intact, as
before). Concurrent builds keep the existing identity
publish rule: one wins, the other succeeds or refuses by
name, never a corrupted artifact or record.

Measured after (same interleaved script): hello no-op
91.3 -> 17.8 ms debug (5.1x) and 87.1 -> 9.9 ms release
(8.8x), collections 178.0 -> 18.6 ms debug and
174.0 -> 18.5 ms release (about 9.5x), multi-module
104.8 -> 11.1 ms debug and 89.4 -> 9.9 ms release (about
9x). Cold builds are unchanged within noise. The
remaining no-op floor is process startup plus the
frontend, which stage 2 deliberately keeps.
Executable hashes are byte-identical to the baseline in
every case, run output exact debug and release, and no
empty directory remains under `target/` (target grows by
the ~0.8 KB record). The `Fresh`-versus-`Completed`
wording question stays open for the author; `Completed`
is unchanged.

## Tests and gate

New `fingerprint-cache` ctest (also in `run_all_tests.sh`):
the full invalidation matrix above, no-empty-dirs,
record hashes pinned against hashlib, hit inode/mtime/hash
stability, invalidation proven by fingerprint record and
new executable inode (never mtime alone),
touch-without-change hit, explicit output,
clean then build, concurrent builds (serialized by an
advisory flock on the package-root folder -- no lock file;
both succeed, the second a cache hit, no staging litter;
before the lock both judged the same prior identities and
their publishes could refuse both, measured 3 of 90 pairs
locally), warning repetition
on a hit, collections exact debug/release, standalone
unchanged. Build-UX suite, frontend 2036 counted cases,
mir-check, and public examples pass. Product build with
clang 18 and LLVM SDK 23.1.3.

Residuals: object cache (stage 3) and per-module
incremental (stage 4) are not claimed; `[link]` library
file contents and system CRT/libc are named in the
fingerprint only by library name, as planned; an orphaned
record remains if the package is renamed; a record over
the 16 MiB read bound would always miss and rebuild. The
build lock is advisory and structured-project only:
standalone builds, two projects writing one explicit
output, and a concurrent `claw clean` keep the named
publish refusal; a filesystem without flock builds
unlocked rather than refusing.
