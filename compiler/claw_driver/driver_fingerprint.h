#pragma once

// Build fingerprint + no-op cache record for structured
// (`claw.toml`) projects, integrasi62 target stages 1-2,
// plus the integrasi63 stage-3 whole-program object cache.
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

// Stage 3: the proven cached object bytes, when the prior
// record for this package/profile carries this build's
// object fingerprint and the file at the object-cache path
// is a regular non-symlink file under real (non-symlink)
// target/build/objects folders whose SHA-256 still equals
// the record's `object_sha256`. The returned bytes are the
// exact bytes that were hashed, so a swap between lookup
// and use cannot substitute a different object. Anything
// else -- no record, an old record without the field, a
// corrupt/tampered/symlinked cache entry -- is std::nullopt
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

std::string sha256Hex(std::string_view data);

} // namespace claw::driver::fingerprint_detail
