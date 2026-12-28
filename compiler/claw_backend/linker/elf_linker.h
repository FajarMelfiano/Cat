#pragma once

#include <filesystem>
#include <optional>
#include <string>
#include <vector>

namespace claw::native::link {

// Links a Cat object (plus the separate IR runtime object in debug;
// release passes no runtime object because the whole-program .cat.o
// already contains the reachable runtime) into a PIE ELF executable
// with LLD in-process (lld::lldMain, Gnu flavor). No external
// clang/gcc/ld process is spawned and there is no fallback: on failure
// this throws std::runtime_error carrying the LLD diagnostics, and the
// staging output is removed by the caller. Linux x86_64 glibc only.
//
// `release` selects the release link profile (ratified 28 Dec 2026):
// LLD --gc-sections plus --strip-all, then .comment -- which LLD
// keeps even under --strip-all -- is removed in-process with the
// LLVM ObjCopy ELF API from the same SDK (never an external
// objcopy). The build-id note, .eh_frame/.eh_frame_hdr and the
// .claw.artifact identity section are kept. Debug (release=false)
// links unstripped: full .symtab and .comment stay.
void linkElfExecutable(const std::filesystem::path& catObject,
                       const std::optional<std::filesystem::path>& runtimeObject,
                       const std::filesystem::path& stagingOutput,
                       bool release = false,
                       const std::vector<std::string>& linkLibraries = {});

} // namespace claw::native::link
