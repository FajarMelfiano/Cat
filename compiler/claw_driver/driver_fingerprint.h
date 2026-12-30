#pragma once

// Build fingerprint + no-op cache record for structured
// (`claw.toml`) projects, integrasi62 target stages 1-2,
// the integrasi63 stage-3 whole-program object cache, and
// the integrasi64 stage-4 bounded multi-version index.
//
// The fingerprint is a SHA-256 over the *contents* (never
// mtimes) of every input that can change the output: each
// loaded source file, `claw.toml`, the compiler version and
// its ELF build-id, the profile and its flag set, the target
// triple/spec, the `[link] libraries` list in order, and the
// output path. After a successful build the record is
// published atomically to
// `target/build/fingerprints/<package>-<profile>.json`
// together with the SHA-256 of the executable and of its
// implicit `.cat.o`. A later build is a cache hit only when
// the recomputed fingerprint matches the record exactly and
// both artifacts still exist as regular non-symlink files
// (an explicitly named output symlink is judged by its
// regular-file target, exactly as a rebuild would treat it)
// whose hashes match the record; anything else -- changed
// input, corrupt or partial record, tampered/missing/
// symlinked artifact -- is a miss and the full backend+link
// runs again. The record is never trusted beyond that hash
// proof, and a file at the record path that is not a prior
// fingerprint record is a user file: refused, never
// replaced (the same implicit-path rule as build-info).
//
// Stage 3 adds a second, narrower fingerprint: the object
// fingerprint covers exactly the inputs that can change the
// emitted whole-program `.cat.o` -- the loaded sources in
// load order, the entry module, compiler version/build-id,
// profile flags, and target triple/spec -- and deliberately
// excludes the link-only inputs (the `[link] libraries`
// list, the output path/name, and the rest of `claw.toml`,
// whose codegen-relevant effects, entry and dependency
// resolution, are already captured by which sources were
// loaded). The emitted object is cached at
// `target/build/objects/<object-fingerprint>.cat.o`; a
// later build whose full fingerprint misses (only a
// link-input or output-name change, a deleted/tampered
// executable, a default `claw clean`) but whose object
// fingerprint matches the record's, with the cached bytes
// still hashing to the record's `object_sha256`, reuses
// the cached object and runs only the link. This is
// whole-program reuse, not per-module incremental
// compilation: any source change is a different object
// fingerprint and a full codegen. A cached object that is
// missing, corrupt, tampered, symlinked, or unproven by
// the record is never trusted; the build redoes codegen
// and repairs or bypasses the cache entry. The cache is
// advisory: failing to populate it never fails a build.
//
// Stage 4 bounds and generalizes that cache without
// claiming per-module incremental compilation (the backend
// emits one whole-program module; splitting it per module
// would change monomorphization, dead-code, and whole-
// program optimization semantics, so it is not staged
// here). `target/build/objects/index.json` proves up to
// 16 object versions by exact SHA-256, most recent first:
// reverting to an earlier source (A -> B -> A) reuses A's
// indexed object link-only even though the per-profile
// record names only B. Recency is index order, refreshed
// on populate and on a proven hit -- never mtime, which
// proves nothing. Entries past the cap, and proven prior-
// artifact entries no index entry or fingerprint record
// references, are evicted by the build that populates or
// reuses the cache (inside the project flock); an entry a
// record still references survives even past the cap, and
// a user file, symlink, or non-entry file in `objects/`
// is never deleted or replaced. A user-file or symlinked
// index is bypassed byte-identical: the record proof
// still works, the index is simply not maintained or
// trusted until it is removed. An index and entry forged
// consistently together are trusted, the same accidental-
// clobber boundary as the record itself, not a signature.
//
// Standalone single-file builds write no fingerprint, keep
// no object cache, and keep their previous behaviour
// exactly.

#include "claw_driver/workspace/workspace.h"

#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace claw::driver::fingerprint_detail {

struct FingerprintInput {
    // Package-relative generic path when the file lives under
    // the package root, absolute generic path otherwise.
    std::string path;
    std::string sha256;
};

struct ComputedFingerprint {
    std::string packageName;
    std::string profile; // "debug" | "release"
    std::string fingerprint; // 64 lowercase hex
    std::string compilerVersion;
    std::string compilerBuildId; // "" when unavailable
    std::string targetTriple;
    std::vector<std::string> linkLibraries;
    std::string objectFingerprint; // 64 lowercase hex
    std::filesystem::path recordPath;
    std::filesystem::path objectCachePath; // objects/<objfp>.cat.o
    std::filesystem::path objectCacheIndexPath; // objects/index.json
    std::filesystem::path outputPath; // absolute, as named
    std::filesystem::path objectPath; // outputPath + ".cat.o"
    std::vector<FingerprintInput> inputs; // sorted by path
};

// `target/build/fingerprints/<package>-<profile>.json` under
// the package root. The package name is sanitized exactly
// like the default executable stem.
std::filesystem::path fingerprintRecordPath(
    const claw::workspace::LoadedProject& project, bool release);

// Compute the fingerprint for one structured build. Returns
// std::nullopt for a standalone project or when an input
// that was loaded cannot be re-read for hashing (the build
// then simply has no cache: no hit, no record written).
std::optional<ComputedFingerprint> computeFingerprint(
    const claw::workspace::LoadedProject& project, bool release,
    const std::filesystem::path& absoluteOutput,
    std::string_view entryModule);

// True only on a proven hit (see header comment). Purely
// read-only: a miss creates nothing. Never throws on a
// corrupt record or artifact; that is exactly a miss.
bool isCacheHit(const ComputedFingerprint& computed,
                bool explicitOutput);

// One proven object-cache version in the stage-4 index:
// the object fingerprint naming the entry file and the
// exact SHA-256 its bytes must still hash to.
struct ObjectCacheIndexEntry {
    std::string objectFingerprint; // 64 lowercase hex
    std::string objectSha256;      // 64 lowercase hex
};

// Hard cap on indexed object versions (stage 4). Entries
// past it are evicted oldest-first; a record-referenced
// entry file survives past the cap (see header comment).
inline constexpr size_t kObjectCacheIndexMaxEntries = 16;

// Stage 3+4: the proven cached object bytes, when the prior
// record for this package/profile, or the stage-4 index,
// carries this build's object fingerprint and the file at
// the object-cache path
// is a regular non-symlink file under real (non-symlink)
// target/build/objects folders whose SHA-256 still equals
// the record's `object_sha256`. The returned bytes are the
// exact bytes that were hashed, so a swap between lookup
// and use cannot substitute a different object. Anything
// else -- no record or index proof, an old record without
// the field, a corrupt/tampered/symlinked cache entry or
// index -- is std::nullopt
// and the caller redoes codegen. Purely read-only; never
// throws on a corrupt record or cache entry. Objects over
// the read bound are treated as unproven (full codegen).
std::optional<std::string> provenCachedObject(
    const ComputedFingerprint& computed);

// SHA-256 of one regular non-symlink file, or std::nullopt.
// Used to decide whether a cache entry already holds the
// exact object a build just produced.
std::optional<std::string> hashRegularFile(
    const std::filesystem::path& path);

// The exact record bytes for a finished build, hashing the
// executable and object at their paths. Throws
// std::runtime_error when either cannot be hashed as a
// regular file (the build itself already succeeded; the
// caller reports it like a build-info publish failure).
std::string renderFingerprintRecord(
    const ComputedFingerprint& computed);

// Prior-record proof for the implicit record path: the
// exact generator prefix this module emits. A truncated or
// field-corrupted record keeps the prefix and stays
// replaceable after a rebuild; anything else is a user
// file. This is an accidental-clobber guard, not a
// signature (same boundary as build-info).
bool looksLikePriorFingerprintRecord(const std::string& content);

// Stage-4 index proof/render/parse. The prefix proof is
// the same accidental-clobber guard as the record's: a
// truncated or field-corrupted index keeps the prefix and
// stays replaceable; anything else is a user file and is
// bypassed. Parsing is strict (generator, hex-64 fields,
// no duplicate fingerprints, at most the cap); any
// deviation is std::nullopt, i.e. unproven, never partial
// trust. Rendering is the exact bytes this module emits,
// most recent entry first.
bool looksLikePriorObjectCacheIndex(const std::string& content);
std::optional<std::vector<ObjectCacheIndexEntry>>
parseObjectCacheIndex(const std::string& content);
std::string renderObjectCacheIndex(
    const std::vector<ObjectCacheIndexEntry>& entries);

// Object fingerprints any fingerprint record under this
// project's target/build/fingerprints/ still references
// (every package/profile record there, parsed strictly,
// regular non-symlink files under real folders only).
// Eviction must never delete those entry files: their
// record proof is what a later link-only build reuses.
// Read-only and best-effort: an unreadable or corrupt
// record simply protects nothing.
std::vector<std::string> recordReferencedObjectFingerprints(
    const ComputedFingerprint& computed);

std::string sha256Hex(std::string_view data);

} // namespace claw::driver::fingerprint_detail
