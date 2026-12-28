// MIR borrow check: provenance collection and the entry
// point (see mir_borrow_check_internal.h for the phase map).

#include "claw_ir/mir/analysis/borrow_check/mir_borrow_check.h"
#include "claw_ir/mir/analysis/borrow_check/mir_borrow_check_internal.h"

#include "claw_ir/mir/analysis/persistent_state_map.h"
#include "claw_ir/mir/analysis/rpo_worklist.h"

#include <algorithm>
#include <array>
#include <cctype>
#include <functional>
#include <limits>
#include <memory>
#include <optional>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>

namespace claw::frontend::mir_analysis {

namespace borrow_check_detail {


EnvKind combineEnvKind(EnvKind left, EnvKind right) {
    if (left == EnvKind::EnvOwned || right == EnvKind::EnvOwned) {
        return EnvKind::EnvOwned;
    }
    if (left == EnvKind::ProvenNoEnv &&
        right == EnvKind::ProvenNoEnv) {
        return EnvKind::ProvenNoEnv;
    }
    return EnvKind::Unknown;
}


std::string tempStateKey(const std::string& temp) {
    return "$temp:" + temp;
}


void addParent(ProvState& state, const std::string& key) {
    for (const std::string& existing : state.parents) {
        if (existing == key) {
            return;
        }
    }
    state.parents.push_back(key);
}


// Union `source` into `target` (join of two paths, or several
// provenance sources for one aggregate/temp). Returns whether
// anything grew, for the dataflow fixpoint.
bool unionProvState(ProvState& target, const ProvState& source) {
    if (!source.present) {
        return false;
    }
    bool changed = !target.present;
    const bool wasPresent = target.present;
    target.present = true;
    for (const Root& root : source.roots) {
        const size_t before = target.roots.size();
        bool exists = false;
        for (const Root& existing : target.roots) {
            exists = exists ||
                (existing.key == root.key && existing.path == root.path);
        }
        if (!exists) {
            target.roots.push_back(root);
        }
        changed = changed || target.roots.size() != before;
    }
    for (const std::string& parent : source.parents) {
        const size_t before = target.parents.size();
        addParent(target, parent);
        changed = changed || target.parents.size() != before;
    }
    const EnvKind combinedEnv =
        wasPresent
            ? combineEnvKind(target.envKind, source.envKind)
            : source.envKind;
    changed = changed || (source.mut && !target.mut) ||
        (source.unresolved && !target.unresolved) ||
        combinedEnv != target.envKind;
    target.mut = target.mut || source.mut;
    target.unresolved = target.unresolved || source.unresolved;
    target.envKind = combinedEnv;
    if (target.name.empty()) {
        target.name = source.name;
    }
    return changed;
}


bool provStateEqual(const ProvState& a, const ProvState& b) {
    if (a.present != b.present || a.mut != b.mut ||
        a.unresolved != b.unresolved || a.envKind != b.envKind ||
        a.roots.size() != b.roots.size() ||
        a.parents.size() != b.parents.size()) {
        return false;
    }
    for (const Root& root : a.roots) {
        bool found = false;
        for (const Root& other : b.roots) {
            found = found ||
                (other.key == root.key && other.path == root.path);
        }
        if (!found) {
            return false;
        }
    }
    for (const std::string& parent : a.parents) {
        bool found = false;
        for (const std::string& other : b.parents) {
            found = found || other == parent;
        }
        if (!found) {
            return false;
        }
    }
    return true;
}


// Whether unioning `source` into `current` would leave
// `current` unchanged (the unionSlot identity case),
// checked without copying either state: every root and
// parent of the source is already present, its
// mut/unresolved bits are already set, and the env-kind
// combination is the current kind. Name and root
// placeRoot are ignored, exactly as provStateEqual
// ignores them in the unionSlot comparison.
bool provStateSubset(const ProvState& source,
                     const ProvState& current) {
    if (!source.present) {
        return true;
    }
    if (!current.present) {
        return false;
    }
    if ((source.mut && !current.mut) ||
        (source.unresolved && !current.unresolved) ||
        combineEnvKind(current.envKind, source.envKind) !=
            current.envKind) {
        return false;
    }
    for (const Root& root : source.roots) {
        bool found = false;
        for (const Root& other : current.roots) {
            found = found ||
                (other.key == root.key && other.path == root.path);
        }
        if (!found) {
            return false;
        }
    }
    for (const std::string& parent : source.parents) {
        bool found = false;
        for (const std::string& other : current.parents) {
            found = found || other == parent;
        }
        if (!found) {
            return false;
        }
    }
    return true;
}


std::string joinPath(const std::string& parent, const std::string& child) {
    if (parent.empty()) {
        return child;
    }
    if (child.empty()) {
        return parent;
    }
    return parent + "." + child;
}


// Two paths into one root overlap when one is a prefix of the
// other (segment-wise, "*" matches any segment): borrowing
// holder.values conflicts with mutating holder or holder.values,
// never with mutating holder.other.
bool pathsOverlap(const std::string& a, const std::string& b) {
    size_t ai = 0;
    size_t bi = 0;
    while (ai < a.size() && bi < b.size()) {
        const size_t aEnd = a.find('.', ai);
        const size_t bEnd = b.find('.', bi);
        const std::string aSeg = a.substr(
            ai, aEnd == std::string::npos ? std::string::npos : aEnd - ai);
        const std::string bSeg = b.substr(
            bi, bEnd == std::string::npos ? std::string::npos : bEnd - bi);
        if (aSeg != "*" && bSeg != "*" && aSeg != bSeg) {
            return false;
        }
        ai = aEnd == std::string::npos ? a.size() : aEnd + 1;
        bi = bEnd == std::string::npos ? b.size() : bEnd + 1;
    }
    return true;
}


std::string display(const std::string& name) {
    return name.empty() ? std::string("a binding") : "'" + name + "'";
}


bool isIdentifier(const std::string& name) {
    if (name.empty() ||
        !(name.front() == '_' ||
          (name.front() >= 'a' && name.front() <= 'z') ||
          (name.front() >= 'A' && name.front() <= 'Z'))) {
        return false;
    }
    for (const char c : name) {
        if (!(c == '_' || (c >= 'a' && c <= 'z') ||
              (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'))) {
            return false;
        }
    }
    return name != "true" && name != "false" && name != "unit";
}


// Scan over Array[T, N] with N > 0, or over a provably
// non-empty range/vec/string literal (stamped at lowering), always enters
// the body at least once (the AST must-enter rule); the CFG
// header exit edge is only taken after an iteration has run.
bool scanMustEnter(const MirScanInst& scan) {
    if (scan.mustEnter) {
        return true;
    }
    const std::string& type = scan.iterable.type;
    if (type.find("Array[") == std::string::npos ||
        type.empty() || type.back() != ']') {
        return false;
    }
    const size_t comma = type.rfind(", ");
    if (comma == std::string::npos) {
        return false;
    }
    const std::string length =
        type.substr(comma + 2, type.size() - comma - 3);
    return !length.empty() &&
        length.find_first_not_of("0123456789") == std::string::npos &&
        length != "0";
}


bool isStaticLiteral(const std::string& text) {
    return !text.empty() && text.front() == '"';
}


// Anonymous temporary owner identity: a borrow whose source is
// a temp slot (`%tN`) with no named root -- a scan item over
// `make()`/a vec literal, a pick payload over
// `make().view().get(..)`, a projection `make().values` --
// roots at that slot. The slot is unique within the function,
// so conflicts against other borrows of the same temporary
// (and a drop/move/mutation of the slot while the borrow is
// live) check exactly like a named root, and the binding is
// tracked instead of counted untracked. It is not a named
// owner a program can keep alive: the escape check still
// rejects storing the borrow past the statement/construct
// that owns the temporary.
bool isTempSlot(const std::string& name) {
    return name.size() > 1 && name.front() == '%';
}


std::string anonRootKey(const std::string& temp) {
    return "$anon:" + temp;
}


bool isAnonRootKey(const std::string& key) {
    return key.rfind("$anon:", 0) == 0;
}


void addSource(Creation& creation, Source source) {
    for (const Source& existing : creation.sources) {
        if (existing.key == source.key && existing.path == source.path &&
            existing.placeRoot == source.placeRoot &&
            existing.envOwned == source.envOwned) {
            return;
        }
    }
    creation.sources.push_back(std::move(source));
}


void addRoot(Provenance& prov, Root root) {
    for (const Root& existing : prov.roots) {
        if (existing.key == root.key && existing.path == root.path &&
            existing.placeRoot == root.placeRoot) {
            return;
        }
    }
    prov.roots.push_back(std::move(root));
}

bool BorrowCheckState::collectProvenance() {
    // Events per block/instruction, computed once. Parameters
    // and statics carry no binding key in MIR (their identity is
    // the name), so a plain identifier operand without a key
    // gets a synthesized identity; locals always carry a real
    // key and temporaries (%tN) never match.
    blockEvents.assign(fn.blocks.size(), {});
    for (size_t b = 0; b < fn.blocks.size(); ++b) {
        for (const MirInst& inst : fn.blocks[b].insts) {
            EventList events = mirInstEvents(inst, signatures);
            for (MirOperandEvent& event : events) {
                if (event.key.empty() && isIdentifier(event.name)) {
                    event.key = "$name:" + event.name;
                }
            }
            blockEvents[b].push_back(std::move(events));
        }
    }

    // Ordinary fn parameters carry no backend binding key (their
    // identity is the name; see MirParam), so their events arrive
    // keyless (synthesized "$name:<name>" above) and a borrow
    // rooted at a parameter (scan item over a ref/Span parameter,
    // reborrow of a ref parameter) was untracked. Map those
    // events to the "$place.<name>" identity lowering stamps as
    // the scan root for a keyless root place, so the scan item's
    // root and a mutation through the parameter itself are one
    // identity. A local shadowing the parameter carries its own
    // binding key, so its events never collide with the
    // parameter place.
    std::unordered_set<std::string> placeNames;
    for (const MirParam& param : fn.params) {
        if (param.bindingKey.empty() && !param.name.empty()) {
            placeNames.insert(param.name);
        }
    }
    // A scan root lowering stamped "$place.<name>" (keyless root
    // place behind an inline view) names the same identity.
    for (const auto& events : blockEvents) {
        for (const EventList& instEvents : events) {
            for (const MirOperandEvent& event : instEvents) {
                if (event.key.rfind("$place.", 0) == 0 &&
                    !event.name.empty()) {
                    placeNames.insert(event.name);
                }
            }
        }
    }
    if (!placeNames.empty()) {
        for (auto& events : blockEvents) {
            for (EventList& instEvents : events) {
                for (MirOperandEvent& event : instEvents) {
                    if ((event.key.empty() ||
                         event.key == "$name:" + event.name) &&
                        placeNames.count(event.name)) {
                        event.key = "$place." + event.name;
                    }
                }
            }
        }
    }

    // --- Provenance collection -------------------------------------
    // Borrow creations keyed by created binding key, and by temp
    // slot name for borrows that land in a result slot first.
    // Several creations into one temp slot union their sources:
    // a branch result slot may hold either branch's borrow.

    const auto mergeTemp = [&](const std::string& temp,
                               const Creation& creation) {
        Creation& slot = byTemp[temp];
        const bool wasPresent = !slot.sources.empty() ||
            slot.envKind != EnvKind::Unknown;
        for (const Source& source : creation.sources) {
            addSource(slot, source);
        }
        slot.mut = slot.mut || creation.mut;
        slot.envKind = wasPresent
            ? combineEnvKind(slot.envKind, creation.envKind)
            : creation.envKind;
    };

    const auto noteCreation = [&](const MirOperandEvent& event,
                                  size_t blockIndex,
                                  bool redefineInInst) {
        Creation creation;
        creation.mut = event.kind == MirEventKind::BorrowMut;
        creation.name = event.createsName;
        if (event.envOwned) {
            // Owned environment created in the result temp:
            // the source is that temp slot until an Fn carrier
            // adoption transfers it to a named place.
            creation.envKind = EnvKind::EnvOwned;
            addSource(creation,
                      Source{{}, event.valueText, event.placeKind,
                             {}, true, true});
        } else if (event.rootPlace) {
            // Receiver-place root of a closure call, suppressed
            // when the receiver creation proves no owned
            // environment (borrow/static/plain/carrier-only
            // literal): rebinding that slot cannot destroy a
            // view of its captures or of static text.
            const Creation* receiverCreation = nullptr;
            if (!event.key.empty()) {
                const auto found = byKey.find(event.key);
                if (found != byKey.end() && event.path.empty()) {
                    receiverCreation = &found->second;
                }
            } else {
                const auto found = byTemp.find(event.valueText);
                if (found != byTemp.end()) {
                    receiverCreation = &found->second;
                }
            }
            if (receiverCreation &&
                receiverCreation->envKind ==
                    EnvKind::ProvenNoEnv) {
                creation.envKind = EnvKind::ProvenNoEnv;
                addSource(creation,
                          Source{staticRootKey, "static text",
                                 MirPlaceKind::Ref, {}});
            } else {
                creation.envKind = receiverCreation
                    ? receiverCreation->envKind
                    : EnvKind::Unknown;
                addSource(creation,
                          Source{event.key, event.name,
                                 event.placeKind, event.path,
                                 true, false});
            }
        }
        if (creation.sources.empty()) {
        // Binding init from a borrow temp (`val m = ref mut
        // holder.other`, `val f = |...| ...`): the init event
        // names only the temp, so chain through the temp slot's
        // creation instead of recording an anonymous source.
        const auto temp = byTemp.find(event.valueText);
        if (event.key.empty() || event.key.rfind("$name:", 0) == 0) {
            if (temp != byTemp.end() && event.valueText != event.createsName) {
                creation.sources = temp->second.sources;
                creation.mut = creation.mut || temp->second.mut;
                creation.envKind = temp->second.envKind;
                for (Source& source : creation.sources) {
                    source.path = joinPath(source.path, event.path);
                }
            }
        }
        }
        if (creation.sources.empty()) {
            if (event.fnCarrier && event.provenanceOnly &&
                event.key.empty() && !isIdentifier(event.name) &&
                byTemp.find(event.valueText) == byTemp.end()) {
                // Implicit fn provenance store of a fresh
                // owned temporary with no recorded creation
                // (a plain aggregate literal stored by
                // `alloc`/`push`, an empty container): the
                // value owns its storage and borrows no
                // outside owner, so it records static
                // provenance instead of an anonymous
                // temporary-borrow escape. A temporary that
                // does carry provenance has a creation above
                // and chains through it; a borrow-carrier
                // event (not fnCarrier) keeps the escape.
                creation.envKind = EnvKind::ProvenNoEnv;
                addSource(creation,
                          Source{staticRootKey, "static text",
                                 MirPlaceKind::Ref, {}});
            } else if (isStaticLiteral(event.valueText)) {
                creation.envKind = EnvKind::ProvenNoEnv;
                addSource(creation,
                          Source{staticRootKey, "static text",
                                 MirPlaceKind::Ref, {}});
            } else {
                addSource(creation,
                          Source{event.key, event.name, event.placeKind,
                                 event.path});
            }
        }
        if (event.provenNoEnv &&
            creation.envKind == EnvKind::Unknown) {
            creation.envKind = EnvKind::ProvenNoEnv;
        }
        if (event.fnCarrier && event.provenanceOnly) {
            // Storing a closure into an Fn field/payload
            // transfers its environment root to that place.
            for (Source& source : creation.sources) {
                if (source.envOwned && source.key.empty()) {
                    source.key = event.createsKey;
                    source.name = event.createsName.empty()
                        ? event.name
                        : event.createsName;
                    if (!event.createsKey.empty()) {
                        source.path = event.path;
                        source.envOwned = false;
                    }
                    source.placeRoot = true;
                }
            }
        }
        if (!event.createsKey.empty()) {
            // Provenance-only creations into an existing binding
            // (view-shape fields stored one by one) union their
            // sources; a fresh borrow creation replaces.
            const auto existing = byKey.find(event.createsKey);
            if (event.provenanceOnly && existing != byKey.end()) {
                for (const Source& source : creation.sources) {
                    addSource(existing->second, source);
                }
                existing->second.mut =
                    existing->second.mut || creation.mut;
                existing->second.envKind = combineEnvKind(
                    existing->second.envKind, creation.envKind);
            } else {
                byKey[event.createsKey] = creation;
            }
            borrowBindingKeys.insert(event.createsKey);
            if (!event.scopedCarrier) {
                EscapeCheck check;
                check.key = event.createsKey;
                check.name = event.createsName;
                check.span = event.span;
                check.block = blockIndex;
                check.sources = creation.sources;
                // A provenance-only creation into a named
                // binding stores into an aggregate declared
                // earlier (view-shape field), like a rebind.
                check.kind = redefineInInst || event.provenanceOnly
                    ? EscapeKind::RedefineOrStore
                    : EscapeKind::Binding;
                escapeChecks.push_back(std::move(check));
            }
        } else if (!event.createsName.empty()) {
            mergeTemp(event.createsName, creation);
        }
    };

    const auto noteAdoption = [&](const MirOperandEvent& event,
                                  size_t blockIndex,
                                  Creation& creation) {
        // Adopting an owned closure environment into an Fn
        // carrier (or any owned aggregate holding one, whose
        // type spelling may not name the fn) transfers the
        // environment root to the adopting place; adopting it
        // into a borrow carrier leaves the anonymous source,
        // which the escape check below rejects.
        if (event.fnCarrier ||
            event.placeKind == MirPlaceKind::Owned) {
            for (Source& source : creation.sources) {
                if (source.envOwned && source.key.empty()) {
                    source.key = event.key;
                    source.name = event.name;
                    source.path = {};
                    source.envOwned = false;
                    source.placeRoot = true;
                }
            }
        }
        EscapeCheck check;
        check.key = event.key;
        check.name = event.name;
        check.span = event.span;
        check.block = blockIndex;
        check.sources = creation.sources;
        check.kind = event.redefine ? EscapeKind::RedefineOrStore
                                     : EscapeKind::Binding;
        escapeChecks.push_back(std::move(check));
    };

    // Creation for an Fn ownership transfer (`var owned = fs`,
    // `var g = f`, a branch result slot holding either): the
    // target inherits the source's provenance roots instead
    // of borrowing the source slot. A root at the source slot
    // itself (the environment place) and an anonymous
    // owned-environment root move to the target place (a
    // named binding, or the anonymous temp slot until a
    // binding adopts it), so rebinding/dropping/mutating the
    // target while a derived view is live still conflicts
    // while the source slot is dead. An anonymous
    // temporary-borrow root stays behind a parent link to
    // the source, so storing a scoped carrier past its
    // construct still escapes. A source with no creation in
    // this function (a parameter) has an unknown
    // environment: the target place itself is the
    // conservative root.
    const auto transferCreation = [&](const MirOperandEvent& init,
                                      const std::string& targetKey,
                                      const std::string& targetName,
                                      bool targetEnvOwned) {
        Creation creation;
        const auto sourceCreation = byKey.find(init.key);
        if (sourceCreation == byKey.end()) {
            addSource(creation,
                      Source{targetKey, targetName,
                             MirPlaceKind::Owned, {}, true,
                             targetEnvOwned});
            return creation;
        }
        creation.envKind = sourceCreation->second.envKind;
        creation.mut = sourceCreation->second.mut;
        bool needsParent = false;
        for (Source source : sourceCreation->second.sources) {
            if (source.key == init.key ||
                (!targetKey.empty() && source.key == targetKey) ||
                (source.envOwned && source.key.empty())) {
                source.key = targetKey;
                source.name = targetName;
                source.placeRoot = true;
                source.envOwned = targetEnvOwned;
                addSource(creation, source);
            } else if (source.key.empty() &&
                       !isIdentifier(source.name)) {
                needsParent = true;
            } else {
                addSource(creation, source);
            }
        }
        if (needsParent) {
            addSource(creation,
                      Source{init.key, init.name, init.placeKind,
                             init.path});
        }
        if (creation.sources.empty() &&
            creation.envKind != EnvKind::ProvenNoEnv) {
            addSource(creation,
                      Source{targetKey, targetName,
                             MirPlaceKind::Owned, {}, true,
                             targetEnvOwned});
        }
        return creation;
    };

    for (size_t blockIndex = 0; blockIndex < blockEvents.size();
         ++blockIndex) {
        const auto& events = blockEvents[blockIndex];
        for (const EventList& instEvents : events) {
            for (size_t ei = 0; ei < instEvents.size(); ++ei) {
                const MirOperandEvent& event = instEvents[ei];
                if (!event.key.empty() && bindingNames[event.key].empty()) {
                    bindingNames[event.key] = event.name;
                }
                if ((event.kind == MirEventKind::Borrow ||
                     event.kind == MirEventKind::BorrowMut) &&
                    (!event.createsKey.empty() ||
                     !event.createsName.empty())) {
                    bool redefineInInst = false;
                    for (const MirOperandEvent& other : instEvents) {
                        redefineInInst = redefineInInst ||
                            (other.kind == MirEventKind::Define &&
                             other.redefine &&
                             other.key == event.createsKey);
                    }
                    noteCreation(event, blockIndex, redefineInInst);
                }
                if (event.kind == MirEventKind::Define) {
                    // The init/store value event leads the
                    // instruction's event list.
                    const MirOperandEvent* init =
                        ei > 0 ? &instEvents.front() : nullptr;
                    const auto temp = byTemp.find(event.valueText);
                    if (event.key.empty()) {
                        // Result slot store/binding: alias the
                        // temp's provenance (branch merge), a
                        // carrier/ref value stored into the slot,
                        // or a static literal.
                        if (temp != byTemp.end() &&
                            event.valueText != event.name) {
                            mergeTemp(event.name, temp->second);
                        } else if (init && !init->key.empty() &&
                                   (init->placeKind == MirPlaceKind::Ref ||
                                    init->placeKind ==
                                        MirPlaceKind::RefMut ||
                                    init->placeKind ==
                                        MirPlaceKind::Carrier)) {
                            Creation creation;
                            creation.mut =
                                init->placeKind == MirPlaceKind::RefMut;
                            addSource(
                                creation,
                                Source{init->key, init->name,
                                       init->placeKind, init->path});
                            mergeTemp(event.name, creation);
                        } else if (init && !init->key.empty() &&
                                   event.fnCarrier &&
                                   init->kind ==
                                       MirEventKind::Move) {
                            // Fn ownership transfer into a
                            // branch result slot: the slot
                            // holds the environment root
                            // until a binding adopts it (see
                            // transferCreation above).
                            mergeTemp(event.name,
                                      transferCreation(
                                          *init, std::string{},
                                          event.name, true));
                        } else if (isStaticLiteral(event.valueText)) {
                            Creation creation;
                            addSource(
                                creation,
                                Source{staticRootKey, "static text",
                                       MirPlaceKind::Ref, {}});
                            mergeTemp(event.name, creation);
                        }
                        continue;
                    }
                    if (!event.redefine) {
                        definedInFunction.insert(event.key);
                    }
                    const bool borrowTyped =
                        event.placeKind == MirPlaceKind::Ref ||
                        event.placeKind == MirPlaceKind::RefMut ||
                        event.placeKind == MirPlaceKind::Carrier;
                    // Adopt the init temp's creation for carrier
                    // bindings (Span, Maybe[ref Str], the Arena
                    // Result carrier) and any binding whose init
                    // temp is a stamped borrow result; a carrier
                    // copy inherits its source binding. A plain
                    // store rebinds the same way: a rebind
                    // (`view = identity(ref other)`) adopts the
                    // new temp's creation over the carrier's first
                    // owner, mirroring a Borrow rebind event
                    // overwriting byKey. A branch-merged temp
                    // carries the union of both branches' sources
                    // (mergeTemp), so adoption needs no ambiguity
                    // guard: the may-set roots all conflict-check.
                    // A plain-copy destination copied the value
                    // out of any borrow behind the initializer:
                    // it adopts no provenance and is no carrier,
                    // even when the initializer temp carries a
                    // borrow creation.
                    if (!event.plainCopyOut &&
                        (borrowTyped || temp != byTemp.end() ||
                         borrowBindingKeys.count(event.key) ||
                         event.fnCarrier) &&
                        (!byKey.count(event.key) || event.redefine)) {
                        if (temp != byTemp.end() &&
                            event.valueText != event.name) {
                            Creation creation = temp->second;
                            creation.name = event.name;
                            creation.mut = creation.mut ||
                                event.placeKind == MirPlaceKind::RefMut;
                            noteAdoption(event, blockIndex, creation);
                            byKey[event.key] = std::move(creation);
                            borrowBindingKeys.insert(event.key);
                        } else if (isStaticLiteral(event.valueText) &&
                                   (borrowTyped ||
                                    borrowBindingKeys.count(event.key))) {
                            // A static rebind of a known carrier
                            // (`s = "static"`) borrows no owner,
                            // even when the store's place kind was
                            // not stamped carrier.
                            Creation creation;
                            creation.name = event.name;
                            addSource(
                                creation,
                                Source{staticRootKey, "static text",
                                       MirPlaceKind::Ref, {}});
                            noteAdoption(event, blockIndex, creation);
                            byKey[event.key] = std::move(creation);
                            borrowBindingKeys.insert(event.key);
                        } else if (
                            init && !init->key.empty() &&
                            init->key != event.key &&
                            (init->placeKind == MirPlaceKind::Ref ||
                             init->placeKind == MirPlaceKind::RefMut ||
                             init->placeKind == MirPlaceKind::Carrier ||
                             event.fnCarrier) &&
                            (borrowTyped ||
                             borrowBindingKeys.count(event.key) ||
                             event.fnCarrier)) {
                            Creation creation;
                            if (event.fnCarrier &&
                                init->kind == MirEventKind::Move) {
                                // Fn ownership transfer: see
                                // transferCreation above.
                                creation = transferCreation(
                                    *init, event.key, event.name,
                                    false);
                            } else {
                                // Borrow-carrier copy (`val s2 =
                                // s`, `val r = ref f`): the
                                // target borrows through the
                                // source binding, which stays
                                // alive beside it.
                                addSource(
                                    creation,
                                    Source{init->key, init->name,
                                           init->placeKind,
                                           init->path});
                                const auto sourceCreation =
                                    byKey.find(init->key);
                                if (sourceCreation != byKey.end()) {
                                    creation.envKind =
                                        sourceCreation->second.envKind;
                                }
                            }
                            creation.name = event.name;
                            creation.mut = creation.mut ||
                                event.placeKind == MirPlaceKind::RefMut;
                            noteAdoption(event, blockIndex, creation);
                            byKey[event.key] = std::move(creation);
                            borrowBindingKeys.insert(event.key);
                        } else if (borrowTyped) {
                            borrowBindingKeys.insert(event.key);
                        }
                    }
                }
                // A use of a ref/ref mut/carrier place is a borrow
                // binding; one never defined here is a borrow
                // parameter whose owner lives outside.
                if ((event.placeKind == MirPlaceKind::Ref ||
                     event.placeKind == MirPlaceKind::RefMut ||
                     event.placeKind == MirPlaceKind::Carrier) &&
                    !event.key.empty() &&
                    event.kind != MirEventKind::Define) {
                    borrowBindingKeys.insert(event.key);
                }
            }
        }
    }

    // Returning a borrow is an escape like storing it in a
    // binding declared earlier: a closure literal returning
    // `make().view()` reaches MIR in exactly this shape, and
    // the AST return check does not cover closure bodies.
    for (size_t blockIndex = 0; blockIndex < fn.blocks.size();
         ++blockIndex) {
        for (const MirInst& inst : fn.blocks[blockIndex].insts) {
            const auto* ret = std::get_if<MirReturnInst>(&inst);
            if (!ret || ret->value.isUnit || ret->plainCopyOut) {
                continue;
            }
            EscapeCheck check;
            check.name = ret->value.text;
            check.span = ret->span;
            check.block = blockIndex;
            check.kind = EscapeKind::Return;
            const auto temp = byTemp.find(ret->value.text);
            if (ret->value.bindingKey.empty() &&
                temp != byTemp.end()) {
                check.sources = temp->second.sources;
            } else if (!ret->value.bindingKey.empty() &&
                       borrowBindingKeys.count(
                           ret->value.bindingKey)) {
                check.key = ret->value.bindingKey;
                const auto creation = byKey.find(check.key);
                if (creation != byKey.end()) {
                    check.sources = creation->second.sources;
                }
            } else if (ret->value.bindingKey.empty() &&
                       ret->value.borrowRootKey.empty() &&
                       !isIdentifier(ret->value.text) &&
                       !isIdentifier(ret->value.borrowRootName) &&
                       (ret->value.useKind == MirUseKind::Borrow ||
                        ret->value.useKind ==
                            MirUseKind::BorrowMut)) {
                // A projection temp (`return ref xs[0]`,
                // `return ref self.values`) names its root in
                // borrowRootName: an identifier there is a
                // parameter/static root, a temp there is the
                // anonymous temporary owner.
                check.sources.push_back(Source{
                    {},
                    ret->value.borrowRootName.empty()
                        ? ret->value.text
                        : ret->value.borrowRootName,
                    ret->value.placeKind, {}});
            } else {
                continue;
            }
            if (!check.sources.empty()) {
                escapeChecks.push_back(std::move(check));
            }
        }
    }

    // Borrow bindings whose provenance cannot be followed to a
    // named root: a direct anonymous-temporary source, or a
    // parent carrier that is itself unresolved (a pick payload
    // over a temporary scrutinee, and copies of it). A keyless
    // source naming an identifier is a parameter or static
    // root (their identity is the name), never a temporary.
    const auto isAnonymousSource = [](const Source& source) {
        return source.key.empty() && !isIdentifier(source.name);
    };
    std::unordered_set<std::string> unresolvedKeys;
    for (bool changed = true; changed;) {
        changed = false;
        for (const auto& [key, creation] : byKey) {
            if (unresolvedKeys.count(key)) {
                continue;
            }
            for (const Source& source : creation.sources) {
                if (isAnonymousSource(source) ||
                    (source.key != key &&
                     unresolvedKeys.count(source.key))) {
                    changed = unresolvedKeys.insert(key).second ||
                        changed;
                    break;
                }
            }
        }
    }

    // Temporary-borrow escapes are definite user errors, like
    // the borrow conflicts below: the temporary owner has no
    // named root to conflict with, so without this check the
    // borrow was only counted untracked and the program built
    // with a view of a destroyed temporary.
    {
        std::unordered_set<std::string> reportedEscapes;
        for (const EscapeCheck& check : escapeChecks) {
            bool escapes = false;
            for (const Source& source : check.sources) {
                // An owned environment returned to the caller
                // transfers with the closure value; a borrow
                // carrier adopting that environment (anonymous
                // source, not rewritten to an Fn place) escapes.
                const bool anonymousEscape =
                    isAnonymousSource(source) &&
                    !(source.envOwned &&
                      check.kind == EscapeKind::Return);
                escapes = escapes || anonymousEscape ||
                    (check.kind != EscapeKind::Binding &&
                     source.key != check.key &&
                     unresolvedKeys.count(source.key));
            }
            if (!escapes) {
                continue;
            }
            const std::string dedup = check.key + "|" +
                std::to_string(check.span.line) + ":" +
                std::to_string(check.span.column);
            if (!reportedEscapes.insert(dedup).second) {
                continue;
            }
            std::string name = check.name;
            if (!isIdentifier(name) && !check.key.empty()) {
                name = bindingNames[check.key];
            }
            MirFinding finding;
            finding.severity = MirFindingSeverity::Definite;
            finding.code = "temporary-borrow-escape";
            finding.moduleName = moduleName;
            finding.functionName = fn.name;
            finding.blockLabel = fn.blocks[check.block].label;
            finding.span = check.span;
            finding.bindingKey = check.key;
            if (check.kind == EscapeKind::Return) {
                finding.message =
                    (isIdentifier(name) ? display(name)
                                        : std::string("the returned view")) +
                    " borrows a temporary value that is destroyed "
                    "when the function returns; return an owned "
                    "value, or a view borrowed from a parameter";
            } else {
                finding.message = display(name) +
                    " borrows a temporary value that is destroyed "
                    "at the end of the statement; keep the owner "
                    "in its own variable first, then borrow from "
                    "that variable";
            }
            result.findings.push_back(std::move(finding));
        }
    }

    // Resolve roots through parent borrows (fixpoint; chains are
    // short and acyclic by construction, the bound is a guard).
    for (const std::string& key : borrowBindingKeys) {
        Provenance prov;
        prov.name = bindingNames[key];
        const auto creation = byKey.find(key);
        if (creation != byKey.end()) {
            prov.mut = creation->second.mut;
            prov.name = creation->second.name.empty() ? prov.name
                                                      : creation->second.name;
            for (const Source& source : creation->second.sources) {
                if (source.key.empty()) {
                    if (isTempSlot(source.name)) {
                        addRoot(prov,
                                Root{anonRootKey(source.name),
                                     source.name, source.path,
                                     source.placeRoot});
                    } else {
                        prov.unresolved = true;
                    }
                    continue;
                }
                const bool sourceIsBorrow =
                    !source.placeRoot &&
                    (source.kind == MirPlaceKind::Ref ||
                     source.kind == MirPlaceKind::RefMut ||
                     source.kind == MirPlaceKind::Carrier ||
                     borrowBindingKeys.count(source.key));
                if (sourceIsBorrow && source.key != key &&
                    source.key != staticRootKey) {
                    prov.parents.push_back(
                        ParentLink{source.key, source.path});
                } else {
                    addRoot(prov,
                            Root{source.key, source.name, source.path,
                                 source.placeRoot});
                }
            }
        } else if (!definedInFunction.count(key)) {
            // Borrow parameter: owner is outside this function.
            addRoot(prov, Root{key, prov.name, {}});
            prov.mut = true; // refined below from use kinds if shared
            for (const auto& events : blockEvents) {
                for (const EventList& instEvents : events) {
                    for (const MirOperandEvent& event : instEvents) {
                        if (event.key == key &&
                            (event.placeKind == MirPlaceKind::Ref ||
                             event.placeKind == MirPlaceKind::Carrier)) {
                            prov.mut = false;
                        }
                    }
                }
            }
        } else {
            ++result.untrackedBorrowBindings;
            continue;
        }
        if (prov.roots.empty() && prov.parents.empty()) {
            ++result.untrackedBorrowBindings;
            continue;
        }
        if (prov.unresolved) {
            ++result.untrackedBorrowBindings;
        }
        provenance[key] = std::move(prov);
    }
    for (size_t round = 0; round < provenance.size() + 1; ++round) {
        bool changed = false;
        for (auto& [key, prov] : provenance) {
            for (const ParentLink& parent : prov.parents) {
                const auto found = provenance.find(parent.key);
                if (found == provenance.end()) {
                    if (!prov.unresolved) {
                        prov.unresolved = true;
                        ++result.untrackedBorrowBindings;
                    }
                    continue;
                }
                if (found->second.unresolved && !prov.unresolved) {
                    prov.unresolved = true;
                    ++result.untrackedBorrowBindings;
                }
                for (const Root& root : found->second.roots) {
                    const size_t before = prov.roots.size();
                    addRoot(prov, Root{root.key, root.name,
                                       joinPath(root.path, parent.path),
                                       root.placeRoot});
                    changed = changed || prov.roots.size() != before;
                }
            }
        }
        if (!changed) {
            break;
        }
    }
    result.trackedBorrows = provenance.size();
    if (provenance.empty()) {
        return false;
    }
    return true;
}

} // namespace borrow_check_detail

using namespace borrow_check_detail;

MirBorrowCheckResult checkMirBorrows(
    const std::string& moduleName,
    const MirFunction& fn,
    const MirCfg& cfg,
    const MirSignatures& signatures) {
    BorrowCheckState state{moduleName, fn, cfg, signatures};
    if (fn.blocks.empty()) {
        return state.result;
    }
    if (!state.collectProvenance()) {
        return state.result;
    }
    state.computeLiveness();
    state.prepareForwardFlow();
    state.computeForwardFlow();
    state.scanConflicts();
    return state.result;
}

} // namespace claw::frontend::mir_analysis
