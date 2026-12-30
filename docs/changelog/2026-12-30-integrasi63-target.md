# Integrasi63 target stage 3: whole-program object cache, link-only reuse, real `clean --cache` — 2026-12-30

Lane target on integrasi62 (`98ab4416`), stage 3 of the
staged `target/` plan. No syntax, appendix, ledger, or CLI
wording change: a link-only build prints the same
`Completed` summary as a full build (the `Fresh` question
stays with the author), and no per-module incremental
compilation is claimed.

## Object fingerprint and cache

The fingerprint record gains `object_fingerprint`: a
second SHA-256 over exactly the inputs that can change
the emitted whole-program `.cat.o` -- the loaded sources
in load order (package-relative path + content hash), the
entry module, compiler version and ELF build-id, profile
and its flag set, target triple/spec. It deliberately
excludes the link-only inputs: the `[link] libraries`
list, the output path/name, the package name, and the
remaining `claw.toml` fields, whose codegen-relevant
effects (entry and dependency resolution) are already
captured by which sources were loaded; the emitted object
bytes are independent of package name and checkout
location (measured). The object a structured build emits
is cached at
`target/build/objects/<object-fingerprint>.cat.o`,
populated atomically (O_EXCL staging + validate-and-
exchange inside the pinned folder chain) right after
emission, and also from the proven `.cat.o` on a no-op
hit when the entry is absent (first build after this
stage, or `objects/` deleted by hand). The `objects/`
folder is created only by a build that writes the entry
into it; no display folders return. Standalone
single-file builds keep no cache and are unchanged.
Release caches the merged program+runtime object; debug
caches the program object and still re-emits the separate
runtime object at link time, keeping the faithful layout.

## Link-only reuse

A build whose full fingerprint misses but whose object
fingerprint matches the prior record's, with the cached
bytes still hashing to the record's `object_sha256`,
reuses the proven cached bytes: lowering, admission, and
backend emission are skipped, while every artifact guard,
the `.cat.o` publish beside the executable, the LLD link
(through the held object fd), and the build-info/record
publish run exactly as a full build's. That covers a
`[link]` change, an output-name/path change, other
`claw.toml` edits, a deleted or tampered executable, and
a default `claw clean`. Any source change, added/removed
module, profile, compiler, or target change is a
different object fingerprint and a full codegen. The
frontend still runs, so diagnostics and warnings are
exactly a full build's.

The cache is advisory and never trusted beyond the hash
proof: a missing, corrupt, tampered, symlinked, or
unproven entry (including an old record without
`object_fingerprint`) redoes codegen; a proven
prior-artifact entry is then repaired atomically, while a
symlink, non-regular file, user file at the cache path,
or a symlinked `objects/` folder is bypassed
byte-identical and the build succeeds from full codegen.
Populate failure never fails a build. A record and cache
entry forged consistently together are trusted, the same
accidental-clobber boundary as the fingerprint record
itself, not a signature.

## `claw clean --cache` is real

`--cache` now removes `target/build/objects/`,
`target/build/fingerprints/`, and the legacy
`target/build/cache/`, keeping executables; each removed
path prints its real entry count under the existing
fd-pinned, identity-checked clean. Default `clean` keeps
the cache and records, so the next build relinks from
the cached object; `--all` is unchanged.

## Measured

Full codegen (`target/` removed) versus link-only
(`[link] libraries` changed, object cache hit) versus
no-op hit, same machine, interleaved rounds, median of
15. The VM is shared and timings are bimodal under other
lanes' builds, so ratios are the evidence and debug
ratios are honestly small: the debug link-only floor is
the frontend plus runtime-object re-emission plus LLD,
which stage 3 does not cache.

| case | full median | link-only median | no-op median |
| --- | ---: | ---: | ---: |
| hello debug | 65.2 ms | 62.3 ms (1.05x) | 10.8 ms |
| hello release | 38.8 ms | 22.2 ms (1.75x) | 11.3 ms |
| collections debug | 87.8 ms | 73.9 ms (1.19x) | 16.7 ms |
| collections release | 97.5 ms | 51.5 ms (1.89x) | 16.0 ms |

Executable and object hashes are byte-identical to the
full build in every case, run output exact debug and
release, and no empty directory remains under `target/`
(`objects/` is created only when filled).

## Tests and gate

TDD probe first: on the integrasi62 basis the stage-3
probe failed exactly on the missing record field, the
missing `objects/` entry, and `clean --cache` removing
only the legacy folder; after this slice it passes
whole, including the forged-consistent cache+record
marker proof that a link-input/output-name change copies
the cached bytes verbatim instead of re-emitting.
`fingerprint-cache` ctest extended with the stage-3
matrix (cache entry + record field, link-only and
output-name reuse, corrupt repair, symlink/user-file/
symlinked-`objects/` bypass intact, default clean keeps
cache, `clean --cache` real, source change moves the
entry, release entry distinct, no empty dirs) and
`run_cli_status_tests.sh` pins the exact `clean --cache`
scopes and counts. Gate: product build with clang 18.1.3
and LLVM SDK 23.1.3; frontend 2057 counted cases;
mir-check; native suite (sanitizer relink pinned to the
SDK clang, `CLAW_SANITIZER_CLANG`, after the VM-reset
drift left no qualifying system sanitizer clang -- the
same failure reproduces on the basis binary without the
pin); build-UX and CLI-status suites; ctest subset
mir-analysis, driver-fs, native-object-api,
fingerprint-cache, public-examples-default 5/5.

Residuals: per-module incremental (stage 4) is not
claimed and `incremental/` is not created; cache entries
accumulate per distinct object fingerprint with no
eviction (`clean --cache` is the bound); a cached object
over the 512 MiB read bound is treated as unproven and
redoes codegen; `[link]` library file contents and the
system CRT/libc are still named only by library name in
the full fingerprint (a link-only relink does read the
current library files); the non-POSIX populate form never
replaces an existing entry and is not live-proven
(Windows has no native backend today).
