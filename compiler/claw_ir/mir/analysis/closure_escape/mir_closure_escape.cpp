#include "claw_ir/mir/analysis/closure_escape/mir_closure_escape.h"
#include "claw_ir/mir/analysis/closure_escape/mir_closure_escape_internal.h"

#include "claw_ir/mir/analysis/mir_cfg.h"

#include <algorithm>
#include <deque>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace claw::frontend::mir_analysis {

namespace closure_escape_detail {


// Binding identity, mirroring admission: the backend binding key
// when lowering stamped one, else the source/temp name (ordinary
// parameters and result temps are keyless and unique by name
// inside one function).
std::string identity(const std::string& bindingKey, const std::string& name) {
    return bindingKey.empty() ? name : bindingKey;
}


std::string valueIdentity(const MirValue& value) {
    return identity(value.bindingKey, value.text);
}


// Contract identity, mirroring sema's sameContract: the
// defining-module identity decides when both sides carry one,
// so an import alias (`Runner as Handler`) is the same contract
// at the bound and at the implementation, and a same-spelled
// contract from another module is a different one. The spelling
// is only the fallback for a side with no identity stamped.
bool sameContract(const std::string& leftName,
                  const std::string& leftIdentity,
                  const std::string& rightName,
                  const std::string& rightIdentity) {
    if (!leftIdentity.empty() && !rightIdentity.empty()) {
        return leftIdentity == rightIdentity;
    }
    return leftName == rightName;
}


bool isOutlinedClosure(const MirFunction& function) {
    return function.name.rfind("closure#", 0) == 0;
}


bool isIdentChar(char c) {
    return c == '_' || (c >= 'a' && c <= 'z') ||
        (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9');
}


// True when a type spelling mentions `name` as a whole,
// unqualified token (`ref mut T`, `Box[T]`; a module-qualified
// `src.lib::T` is a different type that shares the tail name).
bool mentionsToken(const std::string& type, const std::string& name) {
    size_t at = type.find(name);
    while (at != std::string::npos) {
        const bool leftOk = at == 0 || !isIdentChar(type[at - 1]);
        const bool qualified =
            at >= 2 && type[at - 1] == ':' && type[at - 2] == ':';
        const size_t after = at + name.size();
        const bool rightOk =
            after >= type.size() || !isIdentChar(type[after]);
        if (leftOk && !qualified && rightOk) {
            return true;
        }
        at = type.find(name, at + 1);
    }
    return false;
}


// Replace whole type-parameter tokens in a type spelling, the
// same substitution monomorphization applies to an
// instantiation (`T`, `ref T`, `Vec[T]`, `fn(T) -> T`); a token
// qualified with `::` is a module type and is left alone.
std::string substituteType(
    const std::string& text, const Substitution& subst) {
    if (subst.empty()) {
        return text;
    }
    std::string out;
    out.reserve(text.size());
    size_t i = 0;
    while (i < text.size()) {
        if (isIdentChar(text[i]) &&
            !(text[i] >= '0' && text[i] <= '9')) {
            size_t j = i;
            while (j < text.size() && isIdentChar(text[j])) {
                ++j;
            }
            const std::string token = text.substr(i, j - i);
            const bool qualified =
                i >= 2 && text[i - 1] == ':' && text[i - 2] == ':';
            const auto found = subst.find(token);
            if (!qualified && found != subst.end()) {
                out += found->second;
            } else {
                out += token;
            }
            i = j;
        } else {
            out += text[i++];
        }
    }
    return out;
}


std::string trim(const std::string& text) {
    const size_t first = text.find_first_not_of(" \t");
    if (first == std::string::npos) {
        return "";
    }
    const size_t last = text.find_last_not_of(" \t");
    return text.substr(first, last - first + 1);
}


std::string stripRefPrefix(std::string type) {
    type = trim(type);
    while (true) {
        if (type.rfind("ref mut ", 0) == 0) {
            type = trim(type.substr(8));
        } else if (type.rfind("ref ", 0) == 0) {
            type = trim(type.substr(4));
        } else {
            return type;
        }
    }
}


std::string tailSegment(const std::string& text) {
    const size_t pos = text.rfind('.');
    return pos == std::string::npos ? text : text.substr(pos + 1);
}


std::string baseTail(const std::string& base) {
    const size_t pos = base.rfind("::");
    return pos == std::string::npos ? base : base.substr(pos + 2);
}


std::optional<TypeHead> parseTypeHead(const std::string& type) {
    const std::string normalized = trim(type);
    const size_t bracket = normalized.find('[');
    if (bracket == std::string::npos) {
        if (normalized.find_first_of("(),") != std::string::npos) {
            return std::nullopt;
        }
        return TypeHead{normalized, {}};
    }
    if (normalized.empty() || normalized.back() != ']') {
        return std::nullopt;
    }
    TypeHead head;
    head.base = trim(normalized.substr(0, bracket));
    const std::string inner =
        normalized.substr(bracket + 1, normalized.size() - bracket - 2);
    int depth = 0;
    size_t start = 0;
    for (size_t i = 0; i < inner.size(); ++i) {
        const char c = inner[i];
        if (c == '[' || c == '(') {
            ++depth;
        } else if (c == ']' || c == ')') {
            --depth;
        } else if (c == ',' && depth == 0) {
            head.args.push_back(trim(inner.substr(start, i - start)));
            start = i + 1;
        }
    }
    if (depth != 0) {
        return std::nullopt;
    }
    head.args.push_back(trim(inner.substr(start)));
    return head;
}


// Unify a generic-impl `self` type pattern (`ref Pair[T, Int32]`)
// with the concrete receiver type, binding each type parameter,
// exactly as monomorphization does. False when the receiver is
// not an instantiation of the pattern.
bool unifySelfPattern(
    const std::string& pattern, const std::string& concrete,
    const std::set<std::string>& params, Substitution& subst) {
    const std::string patternType = stripRefPrefix(pattern);
    const std::string concreteType = stripRefPrefix(concrete);
    if (params.contains(patternType)) {
        const auto existing = subst.find(patternType);
        if (existing != subst.end()) {
            return existing->second == concreteType;
        }
        subst[patternType] = concreteType;
        return true;
    }
    const auto patternHead = parseTypeHead(patternType);
    const auto concreteHead = parseTypeHead(concreteType);
    if (!patternHead.has_value() || !concreteHead.has_value()) {
        return patternType == concreteType;
    }
    if (baseTail(patternHead->base) != baseTail(concreteHead->base)) {
        return false;
    }
    if (patternHead->base.find("::") != std::string::npos &&
        concreteHead->base.find("::") != std::string::npos &&
        patternHead->base != concreteHead->base) {
        return false;
    }
    if (patternHead->args.size() != concreteHead->args.size()) {
        return false;
    }
    for (size_t i = 0; i < patternHead->args.size(); ++i) {
        if (!unifySelfPattern(
                patternHead->args[i], concreteHead->args[i], params,
                subst)) {
            return false;
        }
    }
    return true;
}


// A capture type spelling that views borrowed storage: the
// environment copies the view bits, not the owner, so the
// closure may only live where the owner provably outlives
// it -- exactly the borrow-capture rule, except that local
// storage (a container, field, or payload in this frame) is
// fine because the frontend guard ends at that carrier's
// last use. Only a frame escape (return, a store through a
// parameter, forwarding to a storing parameter) dangles.
bool typeSpellingCarriesBorrow(const std::string& type) {
    const std::string stripped = stripRefPrefix(type);
    return type.rfind("ref ", 0) == 0 ||
        type.rfind("ref mut ", 0) == 0 ||
        mentionsToken(stripped, "Str") ||
        mentionsToken(stripped, "Span") ||
        stripped.find("ref ") != std::string::npos ||
        stripped.find("ref mut ") != std::string::npos ||
        stripped.find("[borrow]") != std::string::npos;
    // An owned `fn` capture is not itself a carrier: if the
    // captured closure views borrowed storage, its own
    // creation site carries the escape proof (and a caller
    // forwarding it into an escaping parameter is judged
    // there), so `wrap(f) { return move |x| f(x) }` stays
    // legal.
}


bool isLiteralBuiltinTag(const std::string& tag) {
    return tailSegment(tag) == "literal";
}


bool isStoringBuiltinTag(const std::string& tag) {
    const std::string tail = tailSegment(tag);
    return tail == "push" || tail == "try_push" ||
        tail == "alloc" || tail == "try_alloc" ||
        tail == "insert" || tail == "replace";
}

} // namespace closure_escape_detail

using namespace closure_escape_detail;


std::vector<MirFinding> checkMirClosureEscapes(
    const MirProgram& program, const MirSignatures& signatures) {
    EscapeAnalysis analysis;
    analysis.signatures = &signatures;
    for (const MirModule& module : program.modules) {
        for (const MirDecl& decl : module.decls) {
            if (const auto* fn = std::get_if<MirFunction>(&decl)) {
                const size_t index = analysis.functions.size();
                analysis.functions.push_back(FunctionRef{&module, fn});
                analysis.indexByFunction.emplace(fn, index);
            } else if (
                const auto* shape = std::get_if<MirShape>(&decl)) {
                EscapeAnalysis::TypeDecl typeDecl;
                typeDecl.typeParams = shape->typeParams;
                for (const MirShapeField& field : shape->fields) {
                    typeDecl.memberTypes.push_back(field.type);
                }
                analysis.addTypeDecl(shape->name,
                                     std::move(typeDecl));
            } else if (
                const auto* choice =
                    std::get_if<MirChoice>(&decl)) {
                EscapeAnalysis::TypeDecl typeDecl;
                typeDecl.typeParams = choice->typeParams;
                for (const MirChoiceCase& item : choice->cases) {
                    for (const std::string& payload :
                         item.payloadTypes) {
                        typeDecl.memberTypes.push_back(payload);
                    }
                }
                analysis.addTypeDecl(choice->name,
                                     std::move(typeDecl));
            }
        }
    }
    // The summary is only consulted for a borrow-capture or
    // carrier move-capture creation; a program without one
    // anywhere (the common case) pays no instance discovery
    // or fixpoint.
    bool anyBorrowCreation = false;
    for (const FunctionRef& ref : analysis.functions) {
        for (const MirBlock& block : ref.function->blocks) {
            for (const MirInst& inst : block.insts) {
                if (isBorrowCreation(inst) ||
                    mayBeCarrierCreation(
                        inst, ref.function->typeParams)) {
                    anyBorrowCreation = true;
                    break;
                }
            }
            if (anyBorrowCreation) {
                break;
            }
        }
        if (anyBorrowCreation) {
            break;
        }
    }
    if (!anyBorrowCreation) {
        return {};
    }
    analysis.discoverInstances();
    // A creation only inside an uninstantiated template or an
    // unreferenced outlined body is dropped by monomorphization
    // before admission, so it is not reported here either.
    bool reachableCreation = false;
    for (const Instance& instance : analysis.instances) {
        if (!instance.creationReachable) {
            continue;
        }
        const MirFunction& function =
            *analysis.functions[instance.function].function;
        for (const MirBlock& block : function.blocks) {
            for (const MirInst& inst : block.insts) {
                if (isBorrowCreation(inst) ||
                    isCarrierCreation(inst, instance.subst)) {
                    reachableCreation = true;
                    break;
                }
            }
            if (reachableCreation) {
                break;
            }
        }
        if (reachableCreation) {
            break;
        }
    }
    if (!reachableCreation) {
        return {};
    }
    analysis.computeParamEscapes();

    std::vector<MirFinding> findings;
    // One finding per creation site, however many instances of
    // its creator escape: the diagnostic names the creation,
    // and a second instantiation escaping the same creation is
    // the same user error at the same span.
    std::set<std::pair<size_t, std::pair<size_t, size_t>>> reported;
    for (size_t i = 0; i < analysis.instances.size(); ++i) {
        if (!analysis.instances[i].creationReachable) {
            // Summary-only possible implementation: its
            // parameter summary fed the candidate AND, but a
            // creation inside it escapes only if this
            // implementation is the selected one, which an
            // ambiguous/abstract dispatch does not prove.
            continue;
        }
        const size_t functionIndex = analysis.instances[i].function;
        const FunctionRef& ref = analysis.functions[functionIndex];
        const MirFunction& function = *ref.function;
        for (size_t b = 0; b < function.blocks.size(); ++b) {
            const MirBlock& block = function.blocks[b];
            for (size_t n = 0; n < block.insts.size(); ++n) {
                const MirInst& inst = block.insts[n];
                const bool borrowCreation =
                    isBorrowCreation(inst);
                const bool carrierCreation =
                    !borrowCreation &&
                    isCarrierCreation(
                        inst, analysis.instances[i].subst);
                if ((!borrowCreation && !carrierCreation) ||
                    reported.contains({functionIndex, {b, n}})) {
                    // Non-capturing closures own no environment
                    // and may escape freely; a `move` closure
                    // owns its captures unless a capture only
                    // views borrowed storage.
                    continue;
                }
                const auto* call = std::get_if<MirCallInst>(&inst);
                if (carrierCreation &&
                    carrierCreationProvenanceIsParam(
                        function, *call,
                        analysis.instances[i].subst)) {
                    // Implicit provenance from a parameter
                    // source: crossing the frame is legal,
                    // the caller guards the owner.
                    continue;
                }
                if (!analysis.derivedValueEscapes(
                    i, *call->result,
                    std::pair<size_t, size_t>{b, n}, nullptr,
                    carrierCreation)) {
                    continue;
                }
                reported.insert({functionIndex, {b, n}});
                MirFinding finding;
                finding.severity = MirFindingSeverity::Definite;
                finding.code = "borrow-closure-escape";
                finding.moduleName = ref.module->name;
                finding.sourcePath = ref.module->sourcePath;
                finding.functionName = function.name;
                finding.blockLabel = block.label;
                finding.span = call->span;
                if (finding.span.line == 0) {
                    finding.span = IrSpan{
                        function.spanLine, function.spanColumn};
                }
                // The same wording admission gives this escape,
                // so check and build print one diagnostic.
                finding.message = carrierCreation
                    ? "This closure escapes its owner: it views "
                      "borrowed storage through a captured "
                      "`Span`/`Str`/`ref` carrier, and it is "
                      "returned, stored through a parameter, or "
                      "handed to a parameter that keeps it, so "
                      "it may be called after the owner is "
                      "gone. Hint: keep the closure in the "
                      "function that owns the viewed value, or "
                      "capture the owning value itself with "
                      "`move` instead of a view of it."
                    : "This borrow-capture closure escapes its "
                      "owner: it is stored, returned, captured, "
                      "or called after a captured owner is "
                      "gone, so it may be called through a "
                      "dangling environment. Hint: write "
                      "`move |...| ...` to take ownership of "
                      "the captures, or keep the closure local "
                      "and only call it (or pass it to a "
                      "parameter that only calls it).";
                findings.push_back(std::move(finding));
            }
        }
    }
    return findings;
}

} // namespace claw::frontend::mir_analysis
