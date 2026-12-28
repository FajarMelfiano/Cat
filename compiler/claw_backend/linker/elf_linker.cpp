#include "claw_backend/linker/elf_linker.h"

#include "claw_backend/linker/crt_discovery.h"
#include "claw_backend/linker/link_library_name.h"

#include "lld/Common/Driver.h"
#include "llvm/ObjCopy/CommonConfig.h"
#include "llvm/ObjCopy/ELF/ELFConfig.h"
#include "llvm/ObjCopy/ELF/ELFObjcopy.h"
#include "llvm/Object/Binary.h"
#include "llvm/Object/ELFObjectFile.h"
#include "llvm/Support/Error.h"
#include "llvm/Support/MemoryBuffer.h"
#include "llvm/Support/raw_ostream.h"

#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

LLD_HAS_DRIVER(elf)

namespace claw::native::link {
namespace {

// Release strip, second half: LLD --strip-all removes the symbol
// table but always keeps .comment (the CRT objects' GCC banner
// merged with LLD's own "Linker: LLD ..." string), and LLD has no
// flag to drop that one section. A linker script is not the way
// out either: measured 28 Dec 2026, a script holding only
// SECTIONS { /DISCARD/ : { *(.comment) } } switches LLD out of
// its default placement, orphan sections stop merging, PT_LOAD
// offsets break (ld.so assertion at startup) and the file grows.
// So the linked staging file is rewritten in-process with the
// LLVM ObjCopy ELF API from the same SDK (no external objcopy
// process, no fallback), removing exactly .comment. The rewrite
// is validated before it replaces the staging bytes: .comment
// and .symtab must be gone, the build-id note and .eh_frame the
// decision keeps must still be there. Any failure throws and the
// caller discards the staging output, leaving a prior executable
// byte-identical.
void removeCommentSection(const std::filesystem::path& stagingOutput) {
    const std::string path = stagingOutput.string();
    auto buffer = llvm::MemoryBuffer::getFile(path);
    if (!buffer) {
        throw std::runtime_error(
            "Cat release strip could not read the linked staging "
            "executable: " + buffer.getError().message());
    }
    auto binary = llvm::object::createBinary((*buffer)->getMemBufferRef());
    if (!binary) {
        throw std::runtime_error(
            "Cat release strip could not parse the linked staging "
            "executable: " +
            llvm::toString(binary.takeError()));
    }
    auto* elf = llvm::dyn_cast<llvm::object::ELFObjectFileBase>(binary->get());
    if (elf == nullptr) {
        throw std::runtime_error(
            "Cat release strip expected an ELF staging executable.");
    }
    llvm::objcopy::CommonConfig config;
    config.InputFilename = path;
    config.OutputFilename = path;
    if (llvm::Error error = config.ToRemove.addMatcher(
            llvm::objcopy::NameOrPattern::create(
                ".comment", llvm::objcopy::MatchStyle::Literal,
                [](llvm::Error error) { return error; }))) {
        throw std::runtime_error(
            "Cat release strip could not configure .comment removal: " +
            llvm::toString(std::move(error)));
    }
    const llvm::objcopy::ELFConfig elfConfig;
    std::string rewritten;
    llvm::raw_string_ostream out(rewritten);
    if (llvm::Error error = llvm::objcopy::elf::executeObjcopyOnBinary(
            config, elfConfig, *elf, out)) {
        throw std::runtime_error(
            "Cat release strip failed to remove .comment from the "
            "linked staging executable; no fallback to an external "
            "objcopy was attempted: " +
            llvm::toString(std::move(error)));
    }
    out.flush();

    // Validate the rewritten bytes before they replace the staging
    // file: the strip contract is checked, not assumed.
    auto rewrittenBuffer = llvm::MemoryBuffer::getMemBuffer(
        llvm::StringRef(rewritten), path, false);
    auto rewrittenBinary =
        llvm::object::createBinary(rewrittenBuffer->getMemBufferRef());
    if (!rewrittenBinary) {
        throw std::runtime_error(
            "Cat release strip produced an unparseable executable: " +
            llvm::toString(rewrittenBinary.takeError()));
    }
    const auto* rewrittenElf =
        llvm::dyn_cast<llvm::object::ELFObjectFileBase>(
            rewrittenBinary->get());
    if (rewrittenElf == nullptr) {
        throw std::runtime_error(
            "Cat release strip produced a non-ELF executable.");
    }
    bool hasBuildId = false;
    bool hasEhFrame = false;
    for (const llvm::object::SectionRef& section :
         rewrittenElf->sections()) {
        auto name = section.getName();
        if (!name) {
            throw std::runtime_error(
                "Cat release strip could not read a section name "
                "in the rewritten executable: " +
                llvm::toString(name.takeError()));
        }
        if (*name == ".comment" || *name == ".symtab") {
            throw std::runtime_error(
                "Cat release strip left section '" + name->str() +
                "' in the release executable.");
        }
        hasBuildId = hasBuildId || *name == ".note.gnu.build-id";
        hasEhFrame = hasEhFrame || *name == ".eh_frame";
    }
    if (!hasBuildId || !hasEhFrame) {
        throw std::runtime_error(
            "Cat release strip lost the build-id note or .eh_frame "
            "the release profile keeps.");
    }

    // Replace the staging bytes in place: same inode and mode (the
    // executable bit LLD set), still unpublished, so a failed
    // write leaves no artifact behind either.
    std::ofstream stream(stagingOutput,
                         std::ios::binary | std::ios::trunc);
    stream.write(rewritten.data(),
                 static_cast<std::streamsize>(rewritten.size()));
    stream.flush();
    if (!stream.good()) {
        throw std::runtime_error(
            "Cat release strip could not write the stripped staging "
            "executable.");
    }
}

} // namespace

void linkElfExecutable(const std::filesystem::path& catObject,
                       const std::optional<std::filesystem::path>& runtimeObject,
                       const std::filesystem::path& stagingOutput,
                       bool release,
                       const std::vector<std::string>& linkLibraries) {
    // Defense in depth: the claw.toml parser already validated
    // every name, but the linker never trusts its caller with
    // the link line. An invalid name is refused before LLD
    // runs, so no flag, path or metacharacter can be smuggled
    // through a library entry.
    for (const std::string& library : linkLibraries) {
        if (!isValidLinkLibraryName(library)) {
            throw std::runtime_error(
                "Refusing to link invalid library name '" + library +
                "' from [link] libraries: a library entry is a bare "
                "name like \"m\" or \"pthread\", never a flag "
                "(-l/-L/--...), a path, or a name with "
                "metacharacters.");
        }
    }
    const ElfCrtLayout crt = discoverElfCrtLayout();

    // Argument order mirrors the link line the clang driver produced for
    // this target (audited 12 Dec 2026), so startup, PIE, build-id,
    // eh-frame and library resolution keep their proven semantics while
    // Cat, not clang, owns the invocation.
    std::vector<std::string> args = {
        "ld.lld",
        // Full RELRO: -z relro alone leaves the GOT writable for
        // lazy PLT binding; -z now resolves every dynamic symbol at
        // startup and the whole RELRO segment (GOT included) is
        // mapped read-only. No reachable foreign symbol can depend
        // on lazy binding here: LLD already rejects an undefined
        // foreign symbol at link time (measured 25 Dec 2026), so
        // existence is proven against the linked libc before the
        // program ever runs. Cost measured the same day: +16 B on
        // hello/loop/Vec/string executables, startup/run CPU
        // unchanged within noise, BIND_NOW + FLAGS_1 NOW present.
        "-z", "relro",
        "-z", "now",
        "--hash-style=gnu",
        "--build-id",
        "--eh-frame-hdr",
        "-m", "elf_x86_64",
        "-pie",
        "--dynamic-linker", crt.dynamicLinker.string(),
        "-o", stagingOutput.string(),
        crt.scrt1.string(),
        crt.crti.string(),
        crt.crtbeginS.string(),
    };
    if (release) {
        // Release only, paired with LLVM function/data sections in
        // the whole-program object: sections nothing reaches (for
        // example an out-of-line copy the inliner made dead) are
        // dropped by the linker. Entry/init/fini and referenced
        // sections remain roots.
        args.push_back("--gc-sections");
        // Release strip (ratified 28 Dec 2026): --strip-all drops
        // .symtab/.strtab at link time; .comment, which LLD keeps
        // even under --strip-all, is removed right after the link
        // by removeCommentSection above. The build-id note,
        // .eh_frame/.eh_frame_hdr and the alloc .claw.artifact
        // identity section stay. Debug keeps its full symbol
        // table and .comment: neither flag is passed there.
        args.push_back("--strip-all");
    }
    for (const auto& dir : crt.libraryDirs) {
        args.push_back("-L" + dir.string());
    }
    args.push_back(catObject.string());
    if (runtimeObject.has_value()) {
        args.push_back(runtimeObject->string());
    }
    // `[link] libraries` in written order (duplicates already
    // removed by the config parser): after the program and
    // runtime objects so their undefined symbols resolve here,
    // before libc so a library may itself depend on libc.
    for (const std::string& library : linkLibraries) {
        args.push_back("-l" + library);
    }
    for (const char* arg : {"-lgcc", "--as-needed", "-lgcc_s", "--no-as-needed",
                            "-lc", "-lgcc", "--as-needed", "-lgcc_s",
                            "--no-as-needed"}) {
        args.emplace_back(arg);
    }
    args.push_back(crt.crtendS.string());
    args.push_back(crt.crtn.string());

    std::vector<const char*> argv;
    argv.reserve(args.size());
    for (const auto& arg : args) {
        argv.push_back(arg.c_str());
    }
    std::string stdoutText;
    std::string stderrText;
    llvm::raw_string_ostream stdoutStream(stdoutText);
    llvm::raw_string_ostream stderrStream(stderrText);
    const lld::DriverDef drivers[] = {{lld::Gnu, &lld::elf::link}};
    const lld::Result result = lld::lldMain(argv, stdoutStream, stderrStream, drivers);
    stdoutStream.flush();
    stderrStream.flush();

    if (result.retCode != 0) {
        std::string message = "Cat LLD link failed (lld::lldMain returned " +
                              std::to_string(result.retCode) +
                              "); no fallback to an external linker was attempted.";
        if (!stderrText.empty()) {
            message += "\n" + stderrText;
        }
        if (!stdoutText.empty()) {
            message += "\n" + stdoutText;
        }
        throw std::runtime_error(message);
    }
    // result.canRunAgain only says LLD state cannot be reused for a
    // second in-process link; it does not invalidate this link's
    // output. Cat links exactly once per build invocation, so the
    // successful output stands.
    if (release) {
        removeCommentSection(stagingOutput);
    }
}

} // namespace claw::native::link
