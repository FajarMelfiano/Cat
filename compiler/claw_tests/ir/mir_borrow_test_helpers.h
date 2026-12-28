#pragma once

// Shared MIR builders for the borrow/carrier provenance test
// suites (mir_borrow_analysis_tests.cpp,
// mir_carrier_provenance_tests.cpp, and
// mir_closure_provenance_tests.cpp), split out of
// mir_borrow_analysis_tests.cpp in the i49 modular lane.

#include "mir_analysis_test_helpers.h"

namespace claw::frontend::mir_analysis_tests {


// Call whose result temp carries a stamped borrow source
// (`values.span()`, `arena.try_get(id)` shape).
inline MirCallInst borrowCall(
    const std::string& result, const std::string& ownerName,
    const std::string& ownerKey, const std::string& type) {
    MirCallInst call;
    call.result = result;
    call.callee = ownerName + ".view";
    call.builtinReceiver = owned(ownerName, ownerKey);
    call.receiverParamKind = MirPlaceKind::Ref;
    call.borrowFromReceiver = true;
    call.type = type;
    call.span = IrSpan{8, 1};
    return call;
}

inline MirBindingInst carrierBind(
    const std::string& name, const std::string& key,
    const std::string& temp, const std::string& type) {
    MirBindingInst inst;
    inst.name = name;
    inst.type = type;
    inst.init = value(temp);
    inst.init->type = type;
    inst.bindingKey = key;
    inst.placeKind = MirPlaceKind::Carrier;
    inst.span = IrSpan{9, 1};
    return inst;
}

inline MirCallInst useCarrier(const std::string& name, const std::string& key) {
    MirCallInst inst;
    inst.callee = "println";
    MirValue arg = value(name, key);
    arg.placeKind = MirPlaceKind::Carrier;
    inst.args = {arg};
    inst.type = "Unit";
    inst.span = IrSpan{10, 1};
    return inst;
}

inline MirValue carrierValue(const std::string& text, const std::string& type) {
    MirValue v = value(text);
    v.type = type;
    v.placeKind = MirPlaceKind::Carrier;
    return v;
}

inline MirChoiceMakeInst choiceMake(
    const std::string& result, const std::string& type,
    const std::string& variant, std::vector<MirValue> payloads) {
    MirChoiceMakeInst inst;
    inst.result = result;
    inst.type = type;
    inst.variantName = variant;
    inst.payloads = std::move(payloads);
    inst.span = IrSpan{13, 1};
    return inst;
}

// c = %t9  (plain store rebinding a carrier binding)
inline MirStoreInst carrierStore(
    const std::string& name, const std::string& key,
    const std::string& temp, const std::string& type) {
    MirStoreInst inst;
    inst.target = name;
    inst.value = carrierValue(temp, type);
    inst.targetBindingKey = key;
    inst.span = IrSpan{14, 1};
    return inst;
}

inline size_t untrackedOf(const MirFunction& f) {
    const MirCfg cfg = buildMirCfg(f);
    return checkMirBorrows("test", f, cfg, {}).untrackedBorrowBindings;
}

} // namespace claw::frontend::mir_analysis_tests
