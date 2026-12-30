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


void EscapeAnalysis::addTypeDecl(const std::string& name, TypeDecl decl) {
    typeDeclsByName[name].push_back(decl);
    typeDeclsByTail[baseTail(name)].push_back(std::move(decl));
}


bool EscapeAnalysis::typeMayContainFn(const std::string& rawType,
                      size_t instanceIndex) const {
    std::set<std::string> visiting;
    return typeMayContainFn(rawType, instanceIndex, visiting,
                            0);
}


bool EscapeAnalysis::typeMayContainFn(const std::string& rawType,
                      size_t instanceIndex,
                      std::set<std::string>& visiting,
                      int depth) const {
    if (depth > 128) {
        return true;
    }
    const Instance& instance = instances[instanceIndex];
    const std::string type = trim(substituteType(
        stripRefPrefix(rawType), instance.subst));
    if (type.empty()) {
        return true;
    }
    if (type.find("fn(") != std::string::npos ||
        mentionsToken(type, "fn")) {
        return true;
    }
    // Abstract type parameters may instantiate as a closure
    // or a container of one.
    for (const std::string& name : instance.abstractNames) {
        if (mentionsToken(type, name)) {
            return true;
        }
    }
    const MirFunction& function =
        *functions[instance.function].function;
    for (const std::string& param : function.typeParams) {
        const auto bound = instance.subst.find(param);
        if ((bound == instance.subst.end() ||
             bound->second == param) &&
            mentionsToken(type, param)) {
            return true;
        }
    }
    // Const-generic arguments (`Array[Int32, 4]`,
    // `Pool[T, 8]`) hold no value.
    bool numeric = true;
    for (const char c : type) {
        numeric = numeric && c >= '0' && c <= '9';
    }
    if (numeric) {
        return false;
    }
    // Tuple spellings: any element may hold the closure.
    if (type.front() == '(' && type.back() == ')') {
        const std::string inner =
            type.substr(1, type.size() - 2);
        int nesting = 0;
        size_t start = 0;
        for (size_t i = 0; i <= inner.size(); ++i) {
            if (i < inner.size() &&
                (inner[i] == '[' || inner[i] == '(')) {
                ++nesting;
            } else if (
                i < inner.size() &&
                (inner[i] == ']' || inner[i] == ')')) {
                --nesting;
            }
            if (i == inner.size() ||
                (inner[i] == ',' && nesting == 0)) {
                if (typeMayContainFn(
                        inner.substr(start, i - start),
                        instanceIndex, visiting, depth + 1)) {
                    return true;
                }
                start = i + 1;
            }
        }
        return false;
    }
    const auto head = parseTypeHead(type);
    if (!head.has_value()) {
        return true;
    }
    const std::string tail = baseTail(head->base);
    // Handles into a container are indices, not the
    // closure: storing through `ref mut Id[fn]` cannot
    // replace the element.
    if (tail == "Id" || tail == "Anchor") {
        return false;
    }
    const auto anyArgMayContain = [&]() {
        for (const std::string& arg : head->args) {
            if (typeMayContainFn(arg, instanceIndex, visiting,
                                 depth + 1)) {
                return true;
            }
        }
        return false;
    };
    static const std::set<std::string> kContainers = {
        "Vec", "Span", "Maybe", "Result", "Map", "Set",
        "Queue", "Arena", "Pool", "Array"};
    if (kContainers.contains(tail)) {
        return anyArgMayContain();
    }
    static const std::set<std::string> kScalars = {
        "Bool", "Char", "String", "Str", "Unit", "CStr",
        "Bytes", "MutBytes",
        "USize", "ISize"};
    if (kScalars.contains(tail)) {
        return false;
    }
    const auto scalarWidth = [&](const std::string& prefix) {
        if (tail.rfind(prefix, 0) != 0 ||
            tail.size() == prefix.size()) {
            return false;
        }
        for (size_t i = prefix.size(); i < tail.size(); ++i) {
            if (tail[i] < '0' || tail[i] > '9') {
                return false;
            }
        }
        return true;
    };
    if (scalarWidth("Int") || scalarWidth("UInt") ||
        scalarWidth("Float")) {
        return false;
    }
    if (!visiting.insert(type).second) {
        // Recursive nominal: the outer expansion already
        // walks every field/payload once; this branch adds
        // no new member type.
        return false;
    }
    const auto exact = typeDeclsByName.find(head->base);
    const auto byTail = typeDeclsByTail.find(tail);
    const std::vector<TypeDecl>* candidates = nullptr;
    if (exact != typeDeclsByName.end()) {
        candidates = &exact->second;
    } else if (byTail != typeDeclsByTail.end()) {
        candidates = &byTail->second;
    }
    if (candidates == nullptr) {
        visiting.erase(type);
        return true;
    }
    bool mayContain = false;
    for (const TypeDecl& decl : *candidates) {
        if (decl.typeParams.size() != head->args.size()) {
            mayContain = true;
            continue;
        }
        Substitution bindings;
        for (size_t i = 0; i < decl.typeParams.size(); ++i) {
            bindings[decl.typeParams[i]] = head->args[i];
        }
        for (const std::string& member : decl.memberTypes) {
            if (typeMayContainFn(
                    substituteType(member, bindings),
                    instanceIndex, visiting, depth + 1)) {
                mayContain = true;
            }
        }
    }
    visiting.erase(type);
    return mayContain;
}


std::optional<size_t> EscapeAnalysis::resolve(const MirCallInst& call) const {
    if (call.calleeSymbol.empty()) {
        return std::nullopt;
    }
    const auto found = signatures->bySymbol.find(call.calleeSymbol);
    if (found == signatures->bySymbol.end()) {
        return std::nullopt;
    }
    const auto index = indexByFunction.find(found->second);
    return index == indexByFunction.end()
        ? std::nullopt
        : std::optional<size_t>(index->second);
}


std::optional<size_t> EscapeAnalysis::addInstance(
    size_t function, Substitution subst,
    std::set<std::string> abstractNames) {
    std::string key = std::to_string(function);
    for (const auto& [name, type] : subst) {
        key += "|" + name + "=" + type;
    }
    key += "#";
    for (const std::string& name : abstractNames) {
        key += name + ",";
    }
    if (const auto found = instanceByKey.find(key);
        found != instanceByKey.end()) {
        return found->second;
    }
    if (!subst.empty() &&
        genericInstances >= kMaxGenericInstances) {
        return std::nullopt;
    }
    for (const auto& [name, type] : subst) {
        (void)name;
        if (type.size() > kMaxSubstitutionLength) {
            return std::nullopt;
        }
        size_t depth = 0;
        for (const char c : type) {
            if (c == '[' || c == '(') {
                if (++depth > kMaxSubstitutionDepth) {
                    return std::nullopt;
                }
            } else if ((c == ']' || c == ')') && depth > 0) {
                --depth;
            }
        }
    }
    Instance instance;
    instance.function = function;
    instance.subst = std::move(subst);
    instance.abstractNames = std::move(abstractNames);
    instance.paramEscapes.assign(
        functions[function].function->params.size(), 0);
    if (!instance.subst.empty()) {
        ++genericInstances;
    }
    const size_t index = instances.size();
    instances.push_back(std::move(instance));
    instanceByKey.emplace(std::move(key), index);
    return index;
}


// Type-parameter names still abstract in the caller's
// context: names the caller's own substitution left unbound,
// plus the ones its substitution values carry.
std::set<std::string> EscapeAnalysis::callerAbstract(
    size_t function, const Substitution& subst,
    const std::set<std::string>& abstractNames) const {
    std::set<std::string> abstract = abstractNames;
    for (const std::string& param :
         functions[function].function->typeParams) {
        if (!subst.contains(param)) {
            abstract.insert(param);
        }
    }
    return abstract;
}


// The abstract names a callee substitution carries over from
// the caller: substitution values mentioning a name that is
// still abstract in the caller.
std::set<std::string> EscapeAnalysis::carriedAbstract(
    const Substitution& subst,
    const std::set<std::string>& callerAbstractNames) {
    std::set<std::string> carried;
    for (const auto& [name, type] : subst) {
        for (const std::string& abstract : callerAbstractNames) {
            if (mentionsToken(type, abstract)) {
                carried.insert(abstract);
            }
        }
    }
    return carried;
}


// Identity substitution for a generic callee whose call site
// stamped no usable type arguments: the body is still
// summarized (a direct store escapes), and a bound dispatch
// inside resolves against every contract implementation.
std::optional<size_t> EscapeAnalysis::identityInstance(size_t function) {
    Substitution subst;
    std::set<std::string> abstractNames;
    for (const std::string& param :
         functions[function].function->typeParams) {
        subst[param] = param;
        abstractNames.insert(param);
    }
    return addInstance(
        function, std::move(subst), std::move(abstractNames));
}


EscapeAnalysis::CalleeResolution EscapeAnalysis::singleInstance(
    std::optional<size_t> instance) {
    CalleeResolution resolution;
    if (instance.has_value()) {
        resolution.instances.push_back(*instance);
    } else {
        // Past the discovery cap: forwarding is not proven
        // an escape, exactly as before.
        resolution.optimistic = true;
    }
    return resolution;
}


EscapeAnalysis::CalleeResolution EscapeAnalysis::optimisticResolution() {
    CalleeResolution resolution;
    resolution.optimistic = true;
    return resolution;
}


// Every implementation of the dispatch's contract + member
// + arity in the program. Coverage: a user contract's
// implementations are all manual `implements` blocks (no
// blanket impl, no contract default method, and builtin
// contract names cannot be redeclared, so no derived or
// builtin implementation hides outside this set), each
// lowered to a function named `<type head>.<member>` with
// the contract identity sema stamped. The one exception is
// a builtin contract itself (`builtin::Show` and friends),
// whose implementations are partly derived/builtin and not
// all functions here; those stay optimistic.
std::vector<size_t> EscapeAnalysis::contractImplementations(
    const MirCallInst& call, const std::string& member) const {
    std::vector<size_t> impls;
    if (call.contractName.empty() &&
        call.contractIdentity.empty()) {
        return impls;
    }
    if (call.contractIdentity.rfind("builtin::", 0) == 0) {
        return impls;
    }
    for (size_t f = 0; f < functions.size(); ++f) {
        const MirFunction& fn = *functions[f].function;
        if (!isOutlinedClosure(fn) &&
            tailSegment(fn.name) == member &&
            sameContract(fn.contractName, fn.contractIdentity,
                         call.contractName,
                         call.contractIdentity) &&
            fn.params.size() == call.args.size() + 1) {
            impls.push_back(f);
        }
    }
    return impls;
}


// Multi-candidate resolution over `impls`: a concrete
// implementation at its root instance, a generic one at the
// substitution `unified` supplies for it or at its identity
// instance when the receiver names none. Optimistic when
// the set is empty (no implementation could store, so no
// escape is proven; sema rejects the unsatisfied bound) or
// a candidate instance is past the discovery cap (an AND
// over a subset would be unsound).
EscapeAnalysis::CalleeResolution EscapeAnalysis::candidateResolution(
    const std::vector<size_t>& impls,
    const std::map<size_t, Substitution>& unified,
    const std::set<std::string>& callerAbstractNames) {
    if (impls.empty()) {
        return optimisticResolution();
    }
    CalleeResolution resolution;
    resolution.summaryOnly = true;
    for (const size_t f : impls) {
        const MirFunction& impl = *functions[f].function;
        std::optional<size_t> instance;
        if (impl.typeParams.empty()) {
            instance = addInstance(f, {}, {});
        } else if (const auto found = unified.find(f);
                   found != unified.end()) {
            instance = addInstance(
                f, found->second,
                carriedAbstract(
                    found->second, callerAbstractNames));
        } else {
            instance = identityInstance(f);
        }
        if (!instance.has_value()) {
            return optimisticResolution();
        }
        resolution.instances.push_back(*instance);
    }
    return resolution;
}


// Resolve a bound-contract dispatch (`v.run(f)` inside a
// generic template, an unresolved Generic.method) under
// this instantiation, using monomorphization's own receiver
// resolution first: candidate methods by receiver base tail
// + member + contract identity (an import alias is the same
// contract) + arity, exact module-qualified symbol first, a
// unique candidate otherwise, generic-impl substitution
// unified from the `self` pattern. When that names one
// implementation, forwarding is judged against it alone.
//
// When it does not -- the receiver is still abstract, the
// match is ambiguous across modules, no candidate resolves,
// or the receiver is not an instantiation of the unique
// candidate's `self` pattern -- forwarding is judged
// against every implementation that could be selected:
// the ambiguous tail candidates whose `self` pattern the
// receiver does instantiate (plus any bare-type-parameter
// pattern, which no source form produces today), or, for
// the abstract/no-candidate/unify-fail shapes, every
// implementation of the contract. The escape is proven
// exactly when all of them store; one call-only
// implementation keeps the summary optimistic, because the
// instantiation may select that one (a nested template
// instantiated at the call-only type, the left of two
// same-tailed shapes). Source forms of the unresolved
// shapes are mostly rejected by sema already (unsatisfied
// bound, duplicate impl) or resolve by qualified receiver;
// this is the MIR-level proof for the ones that reach here,
// and it never rejects a dispatch some implementation
// would only call through.
EscapeAnalysis::CalleeResolution EscapeAnalysis::boundDispatchResolution(
    const MirCallInst& call, const Substitution& subst,
    const std::set<std::string>& callerAbstractNames) {
    if (!call.builtinReceiver.has_value()) {
        return optimisticResolution();
    }
    const std::string receiverType =
        substituteType(call.builtinReceiver->type, subst);
    const std::string member = tailSegment(call.callee);
    bool abstractReceiver = false;
    for (const std::string& abstract : callerAbstractNames) {
        if (mentionsToken(receiverType, abstract)) {
            abstractReceiver = true;
            break;
        }
    }
    if (!abstractReceiver) {
        const std::string stripped = stripRefPrefix(receiverType);
        const auto head = parseTypeHead(stripped);
        const std::string base =
            head.has_value() ? head->base : stripped;
        const std::string wantedName =
            baseTail(base) + "." + member;
        const std::string wantedSymbol = base + "." + member;
        std::vector<size_t> candidates;
        for (size_t f = 0; f < functions.size(); ++f) {
            const MirFunction& fn = *functions[f].function;
            if (fn.name == wantedName &&
                sameContract(fn.contractName, fn.contractIdentity,
                             call.contractName,
                             call.contractIdentity) &&
                fn.params.size() == call.args.size() + 1) {
                candidates.push_back(f);
            }
        }
        std::optional<size_t> chosen;
        bool exactAmbiguous = false;
        for (const size_t f : candidates) {
            if (functions[f].function->linkage.symbol ==
                wantedSymbol) {
                if (chosen.has_value()) {
                    exactAmbiguous = true;
                    break;
                }
                chosen = f;
            }
        }
        if (exactAmbiguous) {
            chosen = std::nullopt;
        }
        if (!chosen.has_value() && candidates.size() == 1) {
            chosen = candidates.front();
        }
        if (chosen.has_value()) {
            const MirFunction& impl =
                *functions[*chosen].function;
            if (impl.typeParams.empty()) {
                return singleInstance(
                    addInstance(*chosen, {}, {}));
            }
            Substitution implSubst;
            const std::set<std::string> params(
                impl.typeParams.begin(), impl.typeParams.end());
            if (!impl.params.empty() &&
                unifySelfPattern(
                    impl.params.front().type, receiverType,
                    params, implSubst)) {
                return singleInstance(addInstance(
                    *chosen, implSubst,
                    carriedAbstract(
                        implSubst, callerAbstractNames)));
            }
            // Not an instantiation of the unique candidate's
            // `self` pattern: fall through to every contract
            // implementation below.
        } else if (candidates.size() > 1) {
            // Ambiguous: only candidates whose `self`
            // pattern this receiver instantiates could be
            // selected; a generic pattern that does not
            // unify names a different type.
            std::vector<size_t> applicable;
            std::map<size_t, Substitution> unified;
            for (const size_t f : candidates) {
                const MirFunction& impl =
                    *functions[f].function;
                Substitution implSubst;
                const std::set<std::string> params(
                    impl.typeParams.begin(),
                    impl.typeParams.end());
                if (!impl.params.empty() &&
                    unifySelfPattern(
                        impl.params.front().type, receiverType,
                        params, implSubst)) {
                    applicable.push_back(f);
                    if (!impl.typeParams.empty()) {
                        unified.emplace(
                            f, std::move(implSubst));
                    }
                }
            }
            // A bare-type-parameter `self` pattern could
            // apply to any receiver whatever its head tail;
            // include such contract implementations in the
            // AND set even though no source form lowers to
            // one today.
            for (const size_t f :
                 contractImplementations(call, member)) {
                if (std::find(
                        candidates.begin(), candidates.end(),
                        f) != candidates.end()) {
                    continue;
                }
                const MirFunction& impl =
                    *functions[f].function;
                if (impl.params.empty()) {
                    continue;
                }
                const std::string pattern =
                    stripRefPrefix(impl.params.front().type);
                if (std::find(
                        impl.typeParams.begin(),
                        impl.typeParams.end(), pattern) !=
                    impl.typeParams.end()) {
                    applicable.push_back(f);
                }
            }
            if (!applicable.empty()) {
                return candidateResolution(
                    applicable, unified, callerAbstractNames);
            }
            // No candidate pattern applies: fall through.
        }
    }
    return candidateResolution(
        contractImplementations(call, member), {},
        callerAbstractNames);
}


EscapeAnalysis::CalleeResolution EscapeAnalysis::calleeResolution(
    size_t instanceIndex, const MirCallInst& call) {
    const auto key = std::make_pair(instanceIndex, &call);
    if (const auto found = resolutionCache.find(key);
        found != resolutionCache.end()) {
        return found->second;
    }
    const size_t function = instances[instanceIndex].function;
    const Substitution subst = instances[instanceIndex].subst;
    const std::set<std::string> abstractNames =
        instances[instanceIndex].abstractNames;
    CalleeResolution resolution =
        calleeInstance(call, function, subst, abstractNames);
    resolutionCache.emplace(key, resolution);
    return resolution;
}


// The callee instance a call forwards to, under the caller's
// substitution. A generic free call instantiates its
// template at the stamped type arguments (substituted by the
// caller's own), a resolved generic method unifies its impl
// substitution from the receiver, an unresolved generic
// method is bound dispatch, and an outlined closure body
// inherits its creator's substitution.
EscapeAnalysis::CalleeResolution EscapeAnalysis::calleeInstance(
    const MirCallInst& call, size_t callerFunction,
    const Substitution& subst,
    const std::set<std::string>& abstractNames) {
    const std::string tag = call.builtinTag.value_or("");
    const std::set<std::string> abstract =
        callerAbstract(callerFunction, subst, abstractNames);
    if (tag == "Closure.create" || tag == "Closure.create_move") {
        const auto outlined = resolve(call);
        if (!outlined.has_value()) {
            return optimisticResolution();
        }
        return singleInstance(
            addInstance(*outlined, subst, abstract));
    }
    const auto callee = resolve(call);
    if (tag == "Generic.method" && !callee.has_value()) {
        return boundDispatchResolution(call, subst, abstract);
    }
    if (!callee.has_value()) {
        // Builtin, foreign, print: no summary, and handing a
        // derived value there is an escape, as admission
        // treats it. (Only reached for a plain call; other
        // builtin tags never consult this.)
        return CalleeResolution{};
    }
    const MirFunction& fn = *functions[*callee].function;
    if (fn.typeParams.empty()) {
        return singleInstance(addInstance(*callee, {}, {}));
    }
    if (tag == "Generic.method" && call.builtinReceiver.has_value()) {
        const std::string receiverType =
            substituteType(call.builtinReceiver->type, subst);
        Substitution implSubst;
        const std::set<std::string> params(
            fn.typeParams.begin(), fn.typeParams.end());
        if (!fn.params.empty() &&
            unifySelfPattern(
                fn.params.front().type, receiverType, params,
                implSubst) &&
            implSubst.size() == fn.typeParams.size()) {
            return singleInstance(addInstance(
                *callee, implSubst,
                carriedAbstract(implSubst, abstract)));
        }
    }
    if (call.typeArgs.size() == fn.typeParams.size()) {
        Substitution calleeSubst;
        for (size_t i = 0; i < fn.typeParams.size(); ++i) {
            calleeSubst[fn.typeParams[i]] =
                substituteType(call.typeArgs[i], subst);
        }
        return singleInstance(addInstance(
            *callee, calleeSubst,
            carriedAbstract(calleeSubst, abstract)));
    }
    return singleInstance(identityInstance(*callee));
}


// Reachable instances, mirroring monomorphization:
// ordinary functions are roots whether or not they are
// called (admission validates every admitted function); a
// generic template, generic-impl method, bound-contract
// implementation, or outlined closure body is reachable
// only through a reachable call that instantiates it, so an
// uninstantiated template's creations are not reported and
// a storing implementation no instantiation selects does
// not poison a call-only instantiation.
void EscapeAnalysis::discoverInstances() {
    // Work items carry whether this discovery path selects
    // the instance for real (creation-reachable) or only
    // summarizes it as a possible bound implementation. An
    // instance first summarized and later selected is
    // reprocessed so its own callees upgrade with it.
    std::vector<std::pair<size_t, bool>> work;
    std::unordered_map<size_t, bool> processed;
    const auto enqueue = [&](
                             std::optional<size_t> instance,
                             bool reachable) {
        if (!instance.has_value()) {
            return;
        }
        if (reachable) {
            instances[*instance].creationReachable = true;
        }
        const auto found = processed.find(*instance);
        if (found != processed.end() &&
            (found->second || !reachable)) {
            return;
        }
        processed[*instance] = reachable;
        work.emplace_back(*instance, reachable);
    };
    for (size_t f = 0; f < functions.size(); ++f) {
        const MirFunction& function = *functions[f].function;
        if (function.typeParams.empty() &&
            !isOutlinedClosure(function)) {
            enqueue(addInstance(f, {}, {}), true);
        }
    }
    while (!work.empty()) {
        const auto [index, reachable] = work.back();
        work.pop_back();
        const size_t function = instances[index].function;
        for (const MirBlock& block :
             functions[function].function->blocks) {
            for (const MirInst& inst : block.insts) {
                const auto* call = std::get_if<MirCallInst>(&inst);
                if (call == nullptr) {
                    continue;
                }
                const std::string tag =
                    call->builtinTag.value_or("");
                if (!tag.empty() && tag != "Generic.call" &&
                    tag != "Generic.method" &&
                    tag != "Closure.create" &&
                    tag != "Closure.create_move") {
                    continue;
                }
                const CalleeResolution callee =
                    calleeResolution(index, *call);
                for (const size_t instance : callee.instances) {
                    enqueue(
                        instance,
                        reachable && !callee.summaryOnly);
                }
            }
        }
    }
}


// True when handing a derived value to parameter `param` of
// the resolved callee is not proven escaping: an optimistic
// resolution, or at least one possible implementation whose
// parameter does not (yet) escape. The fixpoint only marks
// escapes, so a multi-candidate forwarding flips to proven
// exactly when the last candidate is marked storing, and a
// recursive forwarding cycle with no storing base never
// flips.
bool EscapeAnalysis::forwardsSafely(
    const CalleeResolution& callee, size_t param) const {
    if (callee.optimistic) {
        return true;
    }
    if (callee.instances.empty()) {
        return false;
    }
    for (const size_t index : callee.instances) {
        const Instance& instance = instances[index];
        if (param >= instance.paramEscapes.size() ||
            !instance.paramEscapes[param]) {
            return true;
        }
    }
    return false;
}

} // namespace closure_escape_detail

} // namespace claw::frontend::mir_analysis
