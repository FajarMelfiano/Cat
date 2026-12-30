#pragma once

// Pure naming for the Windows project build lock
// (docs/design/platform-expansion.md gate 5). POSIX locks the
// package-root directory itself with flock; Windows has no
// directory flock, so the lock there is a named mutex whose
// name is derived from the canonical package-root path. No
// lock file is created (clean scopes stay unchanged) and the
// kernel releases the mutex when a holder process dies,
// matching the flock lifetime. This header is platform-free
// so the naming rules are unit-tested on the proven Linux
// host; only the CreateMutexW/WaitForSingleObject call site
// in native_build.cpp is Windows-only and not live-proven
// until a real Windows runner exercises it.

#include <cstdint>
#include <string>
#include <string_view>

namespace claw::driver::lock_detail {

// Canonical-path spelling variants of one project folder must
// name the same mutex: Windows paths are case-insensitive and
// accept both separators, and a trailing separator does not
// change the folder. Normalization folds ASCII case (the
// drive letter and typical project paths; non-ASCII case
// folding is locale-dependent and deliberately not guessed),
// rewrites '/' to '\\', and strips trailing separators except
// a lone root separator.
inline std::wstring normalizeLockPath(std::wstring_view path) {
    std::wstring out;
    out.reserve(path.size());
    for (const wchar_t c : path) {
        if (c == L'/') {
            out.push_back(L'\\');
        } else if (c >= L'A' && c <= L'Z') {
            out.push_back(static_cast<wchar_t>(c - L'A' + L'a'));
        } else {
            out.push_back(c);
        }
    }
    while (out.size() > 1 && out.back() == L'\\') {
        out.pop_back();
    }
    return out;
}

// FNV-1a 64 over the normalized path's code units. The name
// only has to agree between Claw processes on one machine,
// never across operating systems, so hashing wchar_t values
// (UTF-16 units on Windows) is exact for its purpose.
inline std::uint64_t lockPathHash(std::wstring_view path) {
    const std::wstring normalized = normalizeLockPath(path);
    std::uint64_t hash = 14695981039346656037ull;
    for (const wchar_t c : normalized) {
        hash ^= static_cast<std::uint64_t>(
            static_cast<std::uint32_t>(c));
        hash *= 1099511628211ull;
    }
    return hash;
}

// Session-local named mutex: builds run in one user session,
// and the Local\ namespace needs no privilege. The fixed
// prefix keeps the name out of other applications' way; the
// 16-hex-digit hash keeps distinct projects distinct.
inline std::wstring projectLockMutexName(std::wstring_view path) {
    static constexpr wchar_t kHex[] = L"0123456789abcdef";
    const std::uint64_t hash = lockPathHash(path);
    std::wstring name = L"Local\\claw-build-";
    for (int shift = 60; shift >= 0; shift -= 4) {
        name.push_back(kHex[(hash >> shift) & 0xfu]);
    }
    return name;
}

} // namespace claw::driver::lock_detail
