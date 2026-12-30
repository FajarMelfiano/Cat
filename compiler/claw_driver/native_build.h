#pragma once

#include "claw_driver/driver_artifact.h"
#include "claw_driver/driver_fingerprint.h"
#include "claw_ir/mir/mir.h"
#include "claw_driver/workspace/workspace.h"

#include <filesystem>
#include <functional>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace claw::driver {

enum class NativeBuildProfile { Debug, Release };

// Suffix of a native executable for the target OS. Claw builds for
// the host target today, so the suffix follows the host platform:
// Windows PE binaries carry ".exe"; ELF (Linux) and Mach-O (macOS)
// executables have no extension. When cross-compilation lands this
// must come from the target triple, not the host. This is the one
// place that decides it. An explicit output path from the user is
// used exactly as given; no suffix is ever appended to it.
constexpr std::string_view nativeExecutableSuffix() {
#if defined(_WIN32)
    return ".exe";
#else
    return "";
#endif
}

enum class NativeBuildStage { Resolving, Checking, Ownership, Lowering, Emitting, Linking };

// Module name -> source path for coded diagnostics that are
// raised past the frontend (the MIR gate at `check`, admission
// at build). Only unambiguous module names map to a file; a
// duplicate module name keeps the entry-file fallback rather
// than pointing at a wrong file.
std::map<std::string, std::string> moduleSourcePaths(
    const claw::workspace::LoadedProject& project);

std::filesystem::path defaultNativeOutputPath(const claw::workspace::LoadedProject& project, NativeBuildProfile profile = NativeBuildProfile::Debug);

// explicitOutput is true when the user named the output path
// themselves (ratified design decision, 26 Dec 2026): replacing that exact regular
// file is their instruction, and a symlink there is followed to
// its regular-file target with the link preserved; only
// source/input/manifest collisions (any spelling, hardlinks
// included) and non-regular destinations are refused. A default
// output path, the implicit <output>.cat.o object, and implicit
// build-info/auxiliary paths are paths the user never named, so
// an existing file there that is not a proven prior Claw
// artifact (marker section, or legacy symtab evidence -- never a
// bare ELF header) is refused instead of silently overwritten.
struct NativeBuildResult {
    std::filesystem::path outputPath;
    // Build-info identities judged before any artifact was
    // written; writeStructuredAuxiliary requires exactly
    // those files (or their judged absence) at publish.
    std::vector<claw::driver::artifact_detail::BuildInfoIdentity>
        buildInfoIdentities;
    // Fingerprint record identity judged the same way, and
    // the computed fingerprint to record after the build
    // (structured projects only; nullopt for standalone).
    claw::driver::artifact_detail::BuildInfoIdentity
        fingerprintIdentity;
    std::optional<claw::driver::fingerprint_detail::
                      ComputedFingerprint>
        fingerprint;
    // True when the fingerprint + artifact hashes proved
    // the existing executable current and backend+link
    // were skipped; the binary was not rewritten.
    bool cacheHit = false;
    // True when the whole-program object cache proved the
    // cached `.cat.o` current for this build's codegen
    // inputs and only the link ran (integrasi63 stage 3,
    // integrasi64 stage 4 index proof for an earlier
    // version): lowering, admission, and backend emission
    // were skipped, the executable and its `.cat.o` were
    // rewritten by the link. Whole-program reuse only;
    // never a per-module incremental claim.
    bool objectCacheHit = false;
};

// Advisory lock serializing builds of one structured
// project. Two concurrent `claw build` processes of the
// same project each judge the same prior artifact
// identities at preflight; without serialization their
// validate-and-exchange publishes interleave and BOTH can
// be refused ("changed during the build" / "is not
// replaceable"), leaving staging litter behind -- measured
// 3 of 90 concurrent pairs before this lock. The lock is
// an flock on the package-root directory itself: no lock
// file is created, `claw clean` scopes are unchanged, and
// the kernel releases it when a holder dies. It is held
// across buildNativeExecutable + writeStructuredAuxiliary
// (fingerprint computation and every identity judgment
// happen inside it, so the second build then sees the
// first build's record and artifacts and is a cache hit),
// and released before the built program runs. It is
// advisory: a non-Claw process swapping artifacts
// mid-build is still refused by the publish validators
// exactly as before. On Windows the same lock is a named
// mutex derived from the canonical package-root path
// (project_lock_name.h): no lock file, kernel-released on
// holder death, but not live-proven until a real Windows
// runner exercises it. Standalone single-file builds take
// no lock; two different projects writing one explicit
// output path are not serialized either and keep the named
// publish refusal.
class ProjectBuildLock {
public:
    ProjectBuildLock() = default;
    ~ProjectBuildLock();
    ProjectBuildLock(const ProjectBuildLock&) = delete;
    ProjectBuildLock& operator=(const ProjectBuildLock&) = delete;
    ProjectBuildLock(ProjectBuildLock&& other) noexcept
        : fd_(other.fd_), handle_(other.handle_) {
        other.fd_ = -1;
        other.handle_ = nullptr;
    }
    ProjectBuildLock& operator=(ProjectBuildLock&& other) noexcept;
    // Release early (before running the built program);
    // the destructor releases whatever is still held.
    void release() noexcept;

private:
    friend ProjectBuildLock acquireProjectBuildLock(
        const claw::workspace::LoadedProject& project,
        const std::function<void()>& onWait);
    explicit ProjectBuildLock(int fd) : fd_(fd) {}
    explicit ProjectBuildLock(void* handle) : handle_(handle) {}
    int fd_ = -1;           // POSIX flock descriptor
    void* handle_ = nullptr; // Windows mutex HANDLE
};

// Blocks until this process holds the project's build
// lock; onWait runs once, only when another build already
// holds it, so the caller can say why it is waiting.
ProjectBuildLock acquireProjectBuildLock(
    const claw::workspace::LoadedProject& project,
    const std::function<void()>& onWait);

NativeBuildResult buildNativeExecutable(
    const claw::workspace::LoadedProject& project,
    std::string_view entryModule,
    const std::vector<claw::frontend::MirUnitView>& units,
    const std::filesystem::path& outputPath,
    bool explicitOutput,
    NativeBuildProfile profile,
    const std::function<void(NativeBuildStage)>& onStage);

// Structured-build auxiliary output beside the executable
// (build-info/) and under target/build/fingerprints/ (the
// fingerprint record): only directories this build fills
// are created. The stage-3 object cache under
// target/build/objects/ (with its stage-4 bounded index
// and eviction) is populated inside
// buildNativeExecutable, likewise only when this build
// writes the cached object into it. Implicit paths, guarded like the .cat.o --
// a symlink, non-folder, or user file there is refused,
// never followed or truncated. Called after a successful
// build (including a cache hit, whose record and build-info
// are re-published only when their bytes would change);
// buildNativeExecutable already guarded them before writing
// any artifact, and this re-judges at write time.
void writeStructuredAuxiliary(
    const claw::workspace::LoadedProject& project,
    const std::filesystem::path& builtPath, NativeBuildProfile profile,
    const std::string& projectName,
    const NativeBuildResult& buildResult);

} // namespace claw::driver
