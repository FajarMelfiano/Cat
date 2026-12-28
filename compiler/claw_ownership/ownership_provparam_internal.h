#pragma once

// Internal helpers shared by the provenance-parameter
// modules (ownership_provparam.cpp defines them;
// ownership_provparam_checks.cpp reads them), split out
// of ownership_provparam.cpp in the i49 modular lane.
#include "claw_ownership/ownership_internal.h"

#include <string>
#include <vector>

namespace claw::frontend {

namespace ownership_detail {


// A plain scalar owned input cannot be the owner a
// closure borrows in a way a change invalidates: the
// value is copied into the callee and no view bits point
// into the caller's slot. Everything else owned (String,
// Vec, shape, container, choice payload) may be changed,
// consumed, or dropped by the callee.
bool plainScalarType(const ResolvedType& type);

bool pathIsPrefix(const std::vector<std::string>& prefix,
                  const std::vector<std::string>& path);

bool pathsOverlap(const std::vector<std::string>& left,
                  const std::vector<std::string>& right);

std::string joinPath(const std::vector<std::string>& path);

// Match a declaration pattern against an actual type,
// binding generic parameters (the claim summary rule).
bool matchPattern(
    const ResolvedType& pattern, const ResolvedType& actual,
    std::unordered_map<std::string, ResolvedType>& bindings);

} // namespace ownership_detail

} // namespace claw::frontend
