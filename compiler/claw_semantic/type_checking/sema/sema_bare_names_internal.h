#pragma once

// Helper internal bare-name/bare-case, dipakai bersama file
// sema_bare_*.cpp (pecahan sema_bare_names.cpp): hint tutor,
// kandidat tipe konstruksi, dan binding unknown-leaf.
#include "claw_semantic/type_checking/sema/sema_internal.h"

#include <optional>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace claw::frontend {

struct BlockStmt;
struct ChoiceInfo;
struct Expr;
struct TypeNode;

namespace sema_detail {

std::string joinNames(const std::vector<std::string>& names);
std::string spelledChoiceType(const std::string& name,
                              const ChoiceInfo* info);
std::string exampleCase(const ChoiceInfo* info);
std::string choiceValueHint(const std::string& spelled,
                            const ChoiceInfo* info);
std::string builtinTypeHint(const std::string& name);
std::string spellTypeNode(const TypeNode& node);
Expr* bareBlockTailExpr(BlockStmt* block);

bool inferredTypeHasUnknownLeaf(const ResolvedType& type);
void mergeInferredType(ResolvedType& slot,
                       const ResolvedType& actual);
void extractTemplateBindings(const ResolvedType& original,
                             const ResolvedType& filled,
                             const ChoiceInfo* info,
                             ResolvedType& choiceType);
std::vector<ResolvedType> substitutedPayloadTemplates(
    const ChoiceInfo* info, const ResolvedType& choiceType,
    const std::string& variantName);
std::string foldedCaseName(const std::string& text);
bool inferredChoiceStoresBorrow(const ResolvedType& type);

ResolvedType peelRefType(ResolvedType type);
bool typeHasUnknownLeaf(const ResolvedType& type);
std::vector<std::string> unknownLeafNames(
    const ResolvedType& type);
std::optional<ResolvedType> mergeCandidateTypes(
    const ResolvedType& left, const ResolvedType& right);
std::vector<ResolvedType> distinctCandidateTypes(
    std::vector<ResolvedType> candidates);
std::vector<ResolvedType> intersectCandidateOptions(
    const std::vector<std::vector<ResolvedType>>& optionSets);
void extractUnknownBindings(
    const ResolvedType& pattern, const ResolvedType& filled,
    std::unordered_map<std::string, ResolvedType>& bindings);
ResolvedType applyUnknownBindings(
    ResolvedType type,
    const std::unordered_map<std::string, ResolvedType>&
        bindings);
bool typeContainsSubterm(const ResolvedType& type,
                         const ResolvedType& subterm);
std::string candidateListPhrase(
    const std::vector<ResolvedType>& candidates);
std::string bareConstructSpelling(Expr* expr);

bool bareArgOptionViable(const ResolvedType& option,
                         const ResolvedType& pattern);
std::string undeterminedExampleType(
    const SemanticAnalyzer& sema, const ResolvedType& candidate);

} // namespace sema_detail

} // namespace claw::frontend
