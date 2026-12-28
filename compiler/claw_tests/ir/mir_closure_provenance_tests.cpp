// Closure, temporary, and stamped-provenance unit tests
// for the MIR borrow gate, over hand-built MIR.

#include "mir_borrow_test_helpers.h"

namespace claw::frontend::mir_analysis_tests {


void testBranchTempProvenance() {
    const std::string aKey = "$local.binding.1";
    const std::string bKey = "$local.binding.2";
    const std::string viewKey = "$local.binding.3";
    // Branch result slot stored from two owners: the merged
    // carrier may borrow either, so mutating either while it is
    // used conflicts (may-analysis over both roots).
    const auto storeTemp = [](const std::string& temp) {
        MirStoreInst store;
        store.target = "%t2";
        store.value = value(temp);
        store.span = IrSpan{8, 1};
        return store;
    };
    MirBindingInst slot;
    slot.isMutable = true;
    slot.name = "%t2";
    slot.type = "ref Str";
    slot.span = IrSpan{7, 1};
    const MirFunction bad = fn({block("entry", {
        bindOwned("first", aKey), bindOwned("second", bKey), slot,
        borrowCall("%t0", "first", aKey, "ref Str"), storeTemp("%t0"),
        borrowCall("%t1", "second", bKey, "ref Str"), storeTemp("%t1"),
        carrierBind("view", viewKey, "%t2", "ref Str"),
        redefine("second", bKey), useCarrier("view", viewKey), ret(),
    })});
    expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "branch-merged carrier tracks both owners");
    expect(untrackedOf(bad) == 0, "branch-merged carrier tracked");
}

void testStaticAndParamProvenance() {
    // A literal Str binding borrows static text: no owner, not
    // untracked, never a conflict.
    MirBindingInst literal;
    literal.name = "greeting";
    literal.type = "ref Str";
    literal.init = value("\"hello\"");
    literal.init->placeKind = MirPlaceKind::Ref;
    literal.bindingKey = "$local.binding.1";
    literal.placeKind = MirPlaceKind::Ref;
    literal.span = IrSpan{5, 1};
    const MirFunction staticFn = fn({block("entry", {
        literal, useRef("greeting", "$local.binding.1", false), ret(),
    })});
    expect(definite(allFindings(staticFn)) == 0,
           "static literal view passes");
    expect(untrackedOf(staticFn) == 0,
           "static literal view is not untracked");

    // A borrow derived from a ref mut parameter (no binding key
    // in MIR; the parameter name is its identity) conflicts with
    // mutating through the parameter while the child is live.
    const std::string childKey = "$local.binding.2";
    MirBindingInst child;
    child.name = "child";
    child.type = "ref mut String";
    child.init = refValue("cfg", "", true);
    child.bindingKey = childKey;
    child.placeKind = MirPlaceKind::RefMut;
    child.span = IrSpan{6, 1};
    MirStoreFieldInst throughParam;
    throughParam.object = refValue("cfg", "", true);
    throughParam.field = "port";
    throughParam.value = value("1");
    throughParam.span = IrSpan{7, 1};
    const MirFunction paramBad = fn({block("entry", {
        child, throughParam, useRef("child", childKey, true), ret(),
    })});
    expect(hasCode(allFindings(paramBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "param-derived borrow conflicts with param mutate");
    expect(untrackedOf(paramBad) == 0, "param-derived borrow tracked");
}


void testMustEnterScanRebind() {
    const std::string dataKey = "$local.binding.1";
    const std::string viewKey = "$local.binding.2";
    const std::string fixedKey = "$local.binding.3";
    const std::string itemKey = "$local.binding.4";
    MirScanInst scan;
    scan.itemName = "n";
    scan.itemType = "ref Int32";
    scan.iterable = owned("fixed", fixedKey);
    scan.iterable.type = "Array[Int32, 2]";
    scan.bodyLabel = "body";
    scan.exitLabel = "exit";
    scan.itemBindingKey = itemKey;
    scan.borrowsIterable = true;
    scan.span = IrSpan{8, 1};
    MirStoreInst rebind;
    rebind.target = "view";
    rebind.value = value("%t1");
    rebind.targetBindingKey = viewKey;
    rebind.span = IrSpan{9, 1};
    // Owner mutated before a must-enter scan whose body rebinds
    // the carrier read after the scan: the old borrow is dead.
    const MirFunction clean = fn({
        block("entry", {
            bindOwned("data", dataKey),
            borrowCall("%t0", "data", dataKey, "Span[Int32]"),
            carrierBind("view", viewKey, "%t0", "Span[Int32]"),
            useCarrier("view", viewKey), redefine("data", dataKey),
            bindOwned("fixed", fixedKey), go("head")}),
        block("head", {scan}),
        block("body", {borrowCall("%t1", "data", dataKey, "Span[Int32]"),
                       rebind, go("head")}),
        block("exit", {useCarrier("view", viewKey), ret()}),
    });
    expect(definite(allFindings(clean)) == 0,
           "must-enter scan rebind kills old carrier borrow");
    // The same shape over a Vec (may enter zero times) keeps
    // the old borrow possibly live at the mutation.
    MirScanInst vecScan = scan;
    vecScan.iterable.type = "Vec[Int32]";
    MirFunction bad = clean;
    bad.blocks[1].insts = {vecScan};
    expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "may-enter scan rebind keeps old carrier borrow live");
    // A scan over a provably non-empty range literal is
    // must-enter the same way (lowering stamps mustEnter from
    // the AST predicate); without the stamp it may be empty.
    MirScanInst rangeScan = scan;
    rangeScan.iterable.type = "Range[Int32]";
    rangeScan.mustEnter = true;
    MirFunction rangeClean = clean;
    rangeClean.blocks[1].insts = {rangeScan};
    expect(definite(allFindings(rangeClean)) == 0,
           "must-enter range scan rebind kills old carrier borrow");
    rangeScan.mustEnter = false;
    MirFunction rangeBad = clean;
    rangeBad.blocks[1].insts = {rangeScan};
    expect(hasCode(allFindings(rangeBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "maybe-empty range scan rebind keeps old carrier borrow live");

    // Rebind nested in both branches of the scan body: no
    // top-level body kill, but the first iteration always
    // rebinds before the exit read, so the old borrow is dead
    // at the mutation before the scan.
    MirBranchInst branch;
    branch.condition = value("flag");
    branch.trueLabel = "then";
    branch.falseLabel = "else";
    branch.span = IrSpan{11, 1};
    const MirFunction branchClean = fn({
        block("entry", {
            bindOwned("data", dataKey),
            borrowCall("%t0", "data", dataKey, "Span[Int32]"),
            carrierBind("view", viewKey, "%t0", "Span[Int32]"),
            useCarrier("view", viewKey), redefine("data", dataKey),
            bindOwned("fixed", fixedKey), go("head")}),
        block("head", {scan}),
        block("body", {branch}),
        block("then", {borrowCall("%t1", "data", dataKey, "Span[Int32]"),
                       rebind, go("join")}),
        block("else", {borrowCall("%t2", "data", dataKey, "Span[Int32]"),
                       rebind, go("join")}),
        block("join", {go("head")}),
        block("exit", {useCarrier("view", viewKey), ret()}),
    });
    expect(definite(allFindings(branchClean)) == 0,
           "must-enter scan branch rebind kills old carrier borrow");

    // A skip path that returns to the header without
    // rebinding may repeat until the exit read, so the old
    // borrow stays live at the mutation.
    MirSkipInst skip;
    skip.targetLabel = "head";
    skip.span = IrSpan{12, 1};
    MirBranchInst skipBranch = branch;
    skipBranch.trueLabel = "skipBlock";
    skipBranch.falseLabel = "rebindBlock";
    const MirFunction skipBad = fn({
        block("entry", {
            bindOwned("data", dataKey),
            borrowCall("%t0", "data", dataKey, "Span[Int32]"),
            carrierBind("view", viewKey, "%t0", "Span[Int32]"),
            useCarrier("view", viewKey), redefine("data", dataKey),
            bindOwned("fixed", fixedKey), go("head")}),
        block("head", {scan}),
        block("body", {skipBranch}),
        block("skipBlock", {skip}),
        block("rebindBlock",
              {borrowCall("%t1", "data", dataKey, "Span[Int32]"), rebind,
               go("head")}),
        block("exit", {useCarrier("view", viewKey), ret()}),
    });
    expect(hasCode(allFindings(skipBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "must-enter scan skip before rebind keeps old borrow live");

    // A stop path that leaves the scan without rebinding
    // reaches the exit read with the old borrow.
    MirStopInst stop;
    stop.targetLabel = "exit";
    stop.span = IrSpan{13, 1};
    MirBranchInst stopBranch = branch;
    stopBranch.trueLabel = "rebindBlock";
    stopBranch.falseLabel = "stopBlock";
    const MirFunction stopBad = fn({
        block("entry", {
            bindOwned("data", dataKey),
            borrowCall("%t0", "data", dataKey, "Span[Int32]"),
            carrierBind("view", viewKey, "%t0", "Span[Int32]"),
            useCarrier("view", viewKey), redefine("data", dataKey),
            bindOwned("fixed", fixedKey), go("head")}),
        block("head", {scan}),
        block("body", {stopBranch}),
        block("rebindBlock",
              {borrowCall("%t1", "data", dataKey, "Span[Int32]"), rebind,
               go("head")}),
        block("stopBlock", {stop}),
        block("exit", {useCarrier("view", viewKey), ret()}),
    });
    expect(hasCode(allFindings(stopBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "must-enter scan stop before rebind keeps old borrow live");
}

void testClosureCallProvenance() {
    const std::string textKey = "$local.binding.1";
    const std::string identKey = "$local.binding.2";
    const std::string partKey = "$local.binding.3";
    // val part = ident(text.as_str()); text = ...; use part:
    // the fn type cannot say whether the returned borrow came
    // from the argument or a capture, so both are may-sources.
    MirCallInst call;
    call.result = "%t0";
    call.callee = "ident";
    call.builtinTag = "Closure.call";
    call.builtinReceiver = owned("ident", identKey);
    MirValue arg = value("%t1");
    arg.type = "ref Str";
    arg.borrowRootKey = textKey;
    arg.borrowRootName = "text";
    arg.borrowRootKind = MirPlaceKind::Owned;
    call.args = {arg};
    call.argParamKinds = {MirPlaceKind::Carrier};
    call.borrowFromClosureInputs = true;
    call.type = "ref Str";
    call.span = IrSpan{8, 1};
    const MirFunction bad = fn({block("entry", {
        bindOwned("text", textKey), bindOwned("ident", identKey), call,
        carrierBind("part", partKey, "%t0", "ref Str"),
        redefine("text", textKey), useCarrier("part", partKey), ret(),
    })});
    expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "closure call borrow conflicts with argument owner mutate");
    expect(untrackedOf(bad) == 0,
           "closure call borrow binding tracked, not untracked");

    const MirFunction clean = fn({block("entry", {
        bindOwned("text", textKey), bindOwned("ident", identKey), call,
        carrierBind("part", partKey, "%t0", "ref Str"),
        useCarrier("part", partKey), redefine("text", textKey),
        use("text", textKey), drop("text", textKey), ret(),
    })});
    expect(definite(allFindings(clean)) == 0,
           "owner mutate after closure result last use passes");

    // Capture source: the closure binding holds the capture
    // borrow, and the call result inherits it through the
    // receiver even with no borrow-typed argument.
    MirCallInst create;
    create.result = "%t0";
    create.callee = "closure";
    create.builtinTag = "Closure.create";
    create.args = {owned("text", textKey)};
    create.type = "fn() -> ref Str";
    create.span = IrSpan{8, 1};
    MirCallInst captureCall = call;
    captureCall.result = "%t2";
    captureCall.args.clear();
    captureCall.argParamKinds.clear();
    const MirFunction captureBad = fn({block("entry", {
        bindOwned("text", textKey), create,
        carrierBind("ident", identKey, "%t0", "fn() -> ref Str"),
        captureCall,
        carrierBind("part", partKey, "%t2", "ref Str"),
        redefine("text", textKey), useCarrier("part", partKey), ret(),
    })});
    expect(hasCode(allFindings(captureBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "closure call borrow conflicts with captured owner mutate");
    expect(untrackedOf(captureBad) == 0,
           "closure capture call borrow binding tracked");

    // A static-borrow result borrows no owner: mutating the
    // receiver owner while it is live is not a conflict, and
    // the binding is tracked as static, not untracked.
    MirCallInst staticCall;
    staticCall.result = "%t0";
    staticCall.callee = "Box.greeting";
    staticCall.args = {owned("text", textKey)};
    staticCall.argParamKinds = {MirPlaceKind::Ref};
    staticCall.borrowStaticResult = true;
    staticCall.type = "ref Str";
    staticCall.span = IrSpan{8, 1};
    const MirFunction staticClean = fn({block("entry", {
        bindOwned("text", textKey), staticCall,
        carrierBind("part", partKey, "%t0", "ref Str"),
        redefine("text", textKey), useCarrier("part", partKey),
        use("text", textKey), drop("text", textKey), ret(),
    })});
    expect(definite(allFindings(staticClean)) == 0,
           "static borrow result does not conflict with owner mutate");
    expect(untrackedOf(staticClean) == 0,
           "static borrow binding tracked, not untracked");
}

void testTemporaryBorrowEscape() {
    const std::string partKey = "$local.binding.1";
    const std::string outKey = "$local.binding.2";
    const std::string sliceKey = "$local.binding.3";
    // val part = make().view(): a user method returns a borrow
    // of its receiver, and the receiver is an anonymous
    // temporary. Storing that borrow in a named binding lets it
    // outlive the temporary owner, so the gate rejects it even
    // though no named root exists to conflict with.
    MirCallInst methodCall;
    methodCall.result = "%t1";
    methodCall.callee = "Box.view";
    methodCall.args = {owned("%t0", "")};
    methodCall.argParamKinds = {MirPlaceKind::Ref};
    methodCall.borrowFromReceiver = true;
    methodCall.type = "ref Str";
    methodCall.span = IrSpan{8, 1};
    const MirFunction bound = fn({block("entry", {
        methodCall, carrierBind("part", partKey, "%t1", "ref Str"),
        useCarrier("part", partKey), ret(),
    })});
    expect(hasCode(allFindings(bound), "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "borrow of anonymous temporary stored in a binding escapes");

    // The same borrow used only inside the statement that
    // created the temporary is transient and legal:
    // println(make().view()).
    const MirFunction transient = fn({block("entry", {
        methodCall, useRef("%t1", "", false), ret(),
    })});
    expect(definite(allFindings(transient)) == 0,
           "transient borrow of anonymous temporary passes");

    // Returning the borrow is an escape too (a closure literal
    // returning make().view() reaches MIR in this shape).
    MirReturnInst escapeReturn;
    escapeReturn.value = refValue("%t1", "", false);
    escapeReturn.span = IrSpan{9, 1};
    const MirFunction returned = fn({block("entry", {
        methodCall, escapeReturn,
    })});
    expect(hasCode(allFindings(returned), "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "returned borrow of anonymous temporary escapes");

    // Returning a keyless named root (a parameter downgrade
    // `return ref xs`, a static `return ref version`) or a
    // projection temp rooted at one (`return ref xs[0]`) is
    // not a temporary escape: parameters and statics carry
    // their identity in the name.
    MirReturnInst paramReturn;
    paramReturn.value = refValue("xs", "", false);
    paramReturn.value.useKind = MirUseKind::Borrow;
    paramReturn.span = IrSpan{9, 1};
    const MirFunction paramReturned = fn({block("entry", {
        paramReturn,
    })});
    expect(definite(allFindings(paramReturned)) == 0,
           "returned parameter borrow passes");
    MirReturnInst projectionReturn;
    projectionReturn.value = refValue("%t0", "", false);
    projectionReturn.value.useKind = MirUseKind::Borrow;
    projectionReturn.value.borrowRootName = "xs";
    projectionReturn.span = IrSpan{9, 1};
    const MirFunction projectionReturned = fn({block("entry", {
        projectionReturn,
    })});
    expect(definite(allFindings(projectionReturned)) == 0,
           "returned projection of parameter passes");

    // A pick payload over a temporary scrutinee carrier is a
    // scoped carrier: using it (or copying it into a fresh
    // binding) inside the pick is legal, while assigning it to
    // a binding declared before the pick lets it escape.
    MirPickInst pick;
    pick.value = value("%t2");
    pick.value.type = "Maybe[ref Str]";
    MirPickCase some;
    some.tag = "Some";
    some.bindings = {"slice"};
    some.targetLabel = "some";
    some.bindingKeys = {sliceKey};
    some.bindingPlaceKinds = {MirPlaceKind::Ref};
    MirPickCase none;
    none.tag = "None";
    none.targetLabel = "none";
    pick.cases = {some, none};
    pick.span = IrSpan{10, 1};
    MirBindingInst copy;
    copy.name = "again";
    copy.type = "ref Str";
    copy.init = refValue("slice", sliceKey, false);
    copy.bindingKey = partKey;
    copy.placeKind = MirPlaceKind::Ref;
    copy.span = IrSpan{11, 1};
    const MirFunction scoped = fn({
        block("entry", {pick}),
        block("some", {copy, useRef("again", partKey, false),
                       go("join")}),
        block("none", {go("join")}),
        block("join", {ret()}),
    });
    expect(definite(allFindings(scoped)) == 0,
           "pick payload over temporary used inside pick passes");

    MirStoreInst assignOut;
    assignOut.target = "out";
    assignOut.value = refValue("slice", sliceKey, false);
    assignOut.targetBindingKey = outKey;
    assignOut.span = IrSpan{12, 1};
    const MirFunction escaped = fn({
        block("entry", {
            carrierBind("out", outKey, "\"static\"", "ref Str"), pick}),
        block("some", {assignOut, go("join")}),
        block("none", {go("join")}),
        block("join", {useCarrier("out", outKey), ret()}),
    });
    expect(hasCode(allFindings(escaped), "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "pick payload over temporary assigned to outer binding escapes");
}

void testAnonymousTemporaryProvenance() {
    const std::string itemKey = "$local.binding.1";
    const std::string outKey = "$local.binding.2";
    const std::string sliceKey = "$local.binding.3";
    const std::string savedKey = "$local.binding.4";

    // Scan item over an anonymous temporary iterable
    // (`scan item over make()`): the item borrow roots at the
    // temporary slot itself, so it is tracked (scan-borrows
    // counted, untracked 0) and using it inside the scan --
    // with the temporary dropping at scan exit -- is clean.
    MirScanInst scan;
    scan.itemName = "item";
    scan.itemType = "ref String";
    scan.iterable = owned("%t0", "");
    scan.iterable.type = "Vec[String]";
    scan.bodyLabel = "body";
    scan.exitLabel = "exit";
    scan.itemBindingKey = itemKey;
    scan.borrowsIterable = true;
    scan.span = IrSpan{8, 1};
    const MirFunction scanClean = fn({
        block("entry", {go("head")}),
        block("head", {scan}),
        block("body", {useRef("item", itemKey, false), go("head")}),
        block("exit", {drop("%t0", ""), ret()}),
    });
    expect(definite(allFindings(scanClean)) == 0,
           "scan item over temporary used inside scan passes");
    expect(untrackedOf(scanClean) == 0,
           "scan item over temporary is tracked, not untracked");
    {
        const MirCfg cfg = buildMirCfg(scanClean);
        expect(analyzeMirMoves("test", scanClean, cfg, {}).scanBorrows ==
                   1,
               "scan over temporary counts as a scan borrow");
    }

    // Assigning that item to a binding declared before the
    // scan lets it escape the temporary owner, which drops at
    // scan exit: definite temporary-borrow-escape, exactly
    // like the pick payload form. Before the temporary root
    // was tracked, the item rooted at itself and this passed
    // the MIR gate silently.
    MirStoreInst assignItem;
    assignItem.target = "out";
    assignItem.value = refValue("item", itemKey, false);
    assignItem.targetBindingKey = outKey;
    assignItem.span = IrSpan{9, 1};
    const MirFunction scanEscaped = fn({
        block("entry", {carrierBind("out", outKey, "\"static\"",
                                    "ref Str"),
                        go("head")}),
        block("head", {scan}),
        block("body", {assignItem, go("head")}),
        block("exit", {drop("%t0", ""), useCarrier("out", outKey),
                       ret()}),
    });
    expect(hasCode(allFindings(scanEscaped),
                   "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "scan item over temporary assigned to outer binding escapes");
    expect(untrackedOf(scanEscaped) == 0,
           "escaped scan item provenance is tracked, not untracked");

    // Pick payload over a temporary scrutinee carrier
    // (`pick make().view().get(..)` Some(slice)): the slice
    // roots at the temporary owner slot, so a scoped copy is
    // tracked and clean instead of counted untracked.
    MirPickInst pick;
    pick.value = value("%t2");
    pick.value.type = "Maybe[ref Str]";
    MirPickCase some;
    some.tag = "Some";
    some.bindings = {"slice"};
    some.targetLabel = "some";
    some.bindingKeys = {sliceKey};
    some.bindingPlaceKinds = {MirPlaceKind::Ref};
    MirPickCase none;
    none.tag = "None";
    none.targetLabel = "none";
    pick.cases = {some, none};
    pick.span = IrSpan{10, 1};
    MirBindingInst copy;
    copy.name = "again";
    copy.type = "ref Str";
    copy.init = refValue("slice", sliceKey, false);
    copy.bindingKey = outKey;
    copy.placeKind = MirPlaceKind::Ref;
    copy.span = IrSpan{11, 1};
    const MirFunction pickScoped = fn({
        block("entry", {pick}),
        block("some", {copy, useRef("again", outKey, false),
                       go("join")}),
        block("none", {go("join")}),
        block("join", {ret()}),
    });
    expect(definite(allFindings(pickScoped)) == 0,
           "pick payload over temporary used inside pick passes");
    expect(untrackedOf(pickScoped) == 0,
           "pick payload over temporary is tracked, not untracked");

    // The dangerous pair stays definite: storing a temporary
    // projection borrow into a Maybe carrier
    // (`saved = Some(make().view())`) escapes, even though
    // its provenance root (the temporary slot) is now tracked
    // instead of counted untracked.
    MirCallInst methodCall;
    methodCall.result = "%t1";
    methodCall.callee = "Box.view";
    methodCall.args = {owned("%t0", "")};
    methodCall.argParamKinds = {MirPlaceKind::Ref};
    methodCall.borrowFromReceiver = true;
    methodCall.type = "ref Str";
    methodCall.span = IrSpan{12, 1};
    const MirFunction maybeEscaped = fn({block("entry", {
        methodCall,
        choiceMake("%t2", "Maybe[ref Str]", "Some",
                   {refValue("%t1", "", false)}),
        carrierBind("saved", savedKey, "%t2", "Maybe[ref Str]"),
        useCarrier("saved", savedKey), ret(),
    })});
    expect(hasCode(allFindings(maybeEscaped),
                   "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "temporary projection stored in Maybe carrier escapes");
    expect(untrackedOf(maybeEscaped) == 0,
           "escaped Maybe carrier provenance is tracked, not untracked");
}

void testStampedProvenanceSources() {
    const std::string sourceKey = "$local.binding.1";
    const std::string carrierKey = "$local.binding.2";
    const std::string outKey = "$local.binding.3";
    const std::string otherKey = "$local.binding.4";

    // Scoped field projection (`parser.current -> ref[s] Str`):
    // the field stamp makes the extracted view tracked under
    // the parser's root, so mutating the source owner while
    // the view is live conflicts and the binding is not
    // untracked. Before the stamp the `ref[s]` spelling fell
    // through every provenance path.
    MirFieldInst field;
    field.result = "%t1";
    field.object = carrierValue("parser", "Parser[borrow]");
    field.object.bindingKey = carrierKey;
    field.field = "current";
    field.type = "ref[borrow] Str";
    field.borrowResult = true;
    field.span = IrSpan{20, 1};
    MirBindingInst cur = carrierBind("cur", outKey, "%t1",
                                     "ref[borrow] Str");
    cur.placeKind = MirPlaceKind::Ref;
    const MirFunction fieldBad = fn({block("entry", {
        bindOwned("source", sourceKey),
        borrowCall("%t0", "source", sourceKey, "Parser[borrow]"),
        carrierBind("parser", carrierKey, "%t0", "Parser[borrow]"),
        field, cur, redefine("source", sourceKey),
        useCarrier("cur", outKey), ret(),
    })});
    expect(hasCode(allFindings(fieldBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "mutate source while scoped field view live conflicts");
    expect(untrackedOf(fieldBad) == 0,
           "scoped field view binding is tracked, not untracked");
    const MirFunction fieldClean = fn({block("entry", {
        bindOwned("source", sourceKey),
        borrowCall("%t0", "source", sourceKey, "Parser[borrow]"),
        carrierBind("parser", carrierKey, "%t0", "Parser[borrow]"),
        field, cur, useCarrier("cur", outKey),
        redefine("source", sourceKey), use("source", sourceKey),
        ret(),
    })});
    expect(definite(allFindings(fieldClean)) == 0,
           "mutate source after scoped field view last use passes");

    // Carrier index projection (`span[0] -> ref Int32`): the
    // index stamp roots the element borrow at the span's
    // owner the same way.
    MirIndexInst index;
    index.result = "%t1";
    index.object = carrierValue("view", "Span[Int32]");
    index.object.bindingKey = carrierKey;
    index.index = value("0");
    index.index.type = "Int32";
    index.type = "ref Int32";
    index.borrowResult = true;
    index.span = IrSpan{21, 1};
    MirBindingInst elem = carrierBind("elem", outKey, "%t1",
                                      "ref Int32");
    elem.placeKind = MirPlaceKind::Ref;
    const MirFunction indexBad = fn({block("entry", {
        bindOwned("values", sourceKey),
        borrowCall("%t0", "values", sourceKey, "Span[Int32]"),
        carrierBind("view", carrierKey, "%t0", "Span[Int32]"),
        index, elem, redefine("values", sourceKey),
        useCarrier("elem", outKey), ret(),
    })});
    expect(hasCode(allFindings(indexBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "mutate owner while indexed element borrow live conflicts");
    expect(untrackedOf(indexBad) == 0,
           "indexed element borrow binding is tracked, not untracked");

    // Payload-less scoped carrier (`None` of
    // `Maybe[Name[s]]`): the choice stamp records static
    // provenance even though the scoped spelling names no
    // carrier the gate recognizes, so rebinding releases the
    // previous owner.
    MirChoiceMakeInst none = choiceMake("%t1", "Maybe[Name[s]]",
                                        "None", {});
    none.borrowCarrierResult = true;
    const MirFunction noneRebind = fn({block("entry", {
        bindOwned("source", sourceKey),
        borrowCall("%t0", "source", sourceKey, "Maybe[Name[s]]"),
        carrierBind("m", carrierKey, "%t0", "Maybe[Name[s]]"),
        none,
        carrierStore("m", carrierKey, "%t1", "Maybe[Name[s]]"),
        redefine("source", sourceKey),
        useCarrier("m", carrierKey), ret(),
    })});
    expect(definite(allFindings(noneRebind)) == 0,
           "rebind scoped carrier to None releases previous owner");
    expect(untrackedOf(noneRebind) == 0,
           "scoped carrier None rebind is tracked, not untracked");

    // Move-capture closure over a carrier (`move || view[0]`):
    // the create_move stamp records the capture's roots on
    // the closure binding, so mutating the captured owner
    // while the closure is live conflicts.
    MirCallInst createMove;
    createMove.result = "%t1";
    createMove.callee = "closure";
    createMove.builtinTag = "Closure.create_move";
    MirValue capture = carrierValue("view", "Span[Int32]");
    capture.bindingKey = carrierKey;
    createMove.args = {capture};
    createMove.type = "fn() -> Int32";
    createMove.span = IrSpan{22, 1};
    MirBindingInst closure = carrierBind("f", outKey, "%t1",
                                         "fn() -> Int32");
    closure.placeKind = MirPlaceKind::Owned;
    const MirFunction moveCaptureBad = fn({block("entry", {
        bindOwned("values", sourceKey),
        borrowCall("%t0", "values", sourceKey, "Span[Int32]"),
        carrierBind("view", carrierKey, "%t0", "Span[Int32]"),
        createMove, closure, redefine("values", sourceKey),
        useCarrier("f", outKey), ret(),
    })});
    expect(hasCode(allFindings(moveCaptureBad),
                   "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "mutate owner while move-captured carrier closure live conflicts");
    expect(untrackedOf(moveCaptureBad) == 0,
           "move-capture closure binding is tracked, not untracked");

    // Zero-capture closure call result: static provenance, so
    // rebinding a carrier to it releases the previous owner
    // instead of keeping the unknown root alive.
    MirCallInst createEmpty;
    createEmpty.result = "%t1";
    createEmpty.callee = "closure";
    createEmpty.builtinTag = "Closure.create_move";
    createEmpty.type = "fn() -> Maybe[Span[Int32]]";
    createEmpty.span = IrSpan{23, 1};
    MirBindingInst emptyClosure = carrierBind(
        "g", outKey, "%t1", "fn() -> Maybe[Span[Int32]]");
    emptyClosure.placeKind = MirPlaceKind::Owned;
    MirCallInst closureCall;
    closureCall.result = "%t2";
    closureCall.callee = "g";
    closureCall.builtinTag = "Closure.call";
    MirValue callee = value("g", outKey);
    callee.type = "fn() -> Maybe[Span[Int32]]";
    closureCall.builtinReceiver = callee;
    closureCall.borrowFromClosureInputs = true;
    closureCall.type = "Maybe[Span[Int32]]";
    closureCall.span = IrSpan{24, 1};
    const MirFunction zeroCaptureRebind = fn({block("entry", {
        bindOwned("values", sourceKey),
        borrowCall("%t0", "values", sourceKey, "Maybe[Span[Int32]]"),
        carrierBind("m", carrierKey, "%t0", "Maybe[Span[Int32]]"),
        createEmpty, emptyClosure, closureCall,
        carrierStore("m", carrierKey, "%t2", "Maybe[Span[Int32]]"),
        redefine("values", sourceKey),
        useCarrier("m", carrierKey), ret(),
    })});
    expect(definite(allFindings(zeroCaptureRebind)) == 0,
           "rebind carrier to zero-capture closure result releases owner");
    expect(untrackedOf(zeroCaptureRebind) == 0,
           "zero-capture closure result is tracked, not untracked");

    // Operator candidate stamp (`a + b -> Str`, unproven
    // source): the result may borrow either operand, so
    // mutating one while the result is live conflicts, and
    // rebinding to a static literal releases both.
    MirCallInst add;
    add.result = "%t0";
    add.callee = "Holder.add";
    MirValue leftArg = owned("a", sourceKey);
    leftArg.type = "Holder";
    leftArg.useKind = MirUseKind::Borrow;
    MirValue rightArg = owned("b", otherKey);
    rightArg.type = "Holder";
    rightArg.useKind = MirUseKind::Borrow;
    add.args = {leftArg, rightArg};
    add.argParamKinds = {MirPlaceKind::Ref, MirPlaceKind::Ref};
    add.borrowFromCandidateInputs = true;
    add.type = "Str";
    add.span = IrSpan{25, 1};
    const MirFunction operatorBad = fn({block("entry", {
        bindOwned("a", sourceKey), bindOwned("b", otherKey), add,
        carrierBind("s", carrierKey, "%t0", "Str"),
        redefine("a", sourceKey), useCarrier("s", carrierKey),
        ret(),
    })});
    expect(hasCode(allFindings(operatorBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "mutate operand while operator result live conflicts");
    expect(untrackedOf(operatorBad) == 0,
           "operator result binding is tracked, not untracked");
    const MirFunction operatorRebind = fn({block("entry", {
        bindOwned("a", sourceKey), bindOwned("b", otherKey), add,
        carrierBind("s", carrierKey, "%t0", "Str"),
        carrierStore("s", carrierKey, "\"static\"", "Str"),
        redefine("a", sourceKey), redefine("b", otherKey),
        useCarrier("s", carrierKey), ret(),
    })});
    expect(definite(allFindings(operatorRebind)) == 0,
           "rebind operator result to static releases operands");
    expect(untrackedOf(operatorRebind) == 0,
           "operator static rebind is tracked, not untracked");

    // Closure-environment provenance: a move capture of owned
    // storage lives in the environment, so the call result
    // roots at the closure slot and dropping/rebinding the
    // slot under the live result conflicts. A zero-capture
    // (proven no-environment) closure result does not root at
    // the slot, so the same rebind is clean. An unknown
    // receiver (parameter/payload shape, no creation) roots
    // at the slot conservatively.
    const auto envClosureCall = [&](const std::string& result,
                                    const std::string& calleeName,
                                    const std::string& calleeKey) {
        MirCallInst call;
        call.result = result;
        call.callee = calleeName;
        call.builtinTag = "Closure.call";
        MirValue receiver = value(calleeName, calleeKey);
        receiver.type = "fn() -> Str";
        receiver.placeKind = MirPlaceKind::Owned;
        call.builtinReceiver = receiver;
        call.borrowFromClosureInputs = true;
        call.type = "Str";
        call.span = IrSpan{26, 1};
        return call;
    };
    MirCallInst createEnv;
    createEnv.result = "%t1";
    createEnv.callee = "closure";
    createEnv.builtinTag = "Closure.create_move";
    MirValue ownedCapture = owned("text", sourceKey);
    ownedCapture.type = "String";
    createEnv.args = {ownedCapture};
    createEnv.type = "fn() -> Str";
    createEnv.span = IrSpan{27, 1};
    MirBindingInst envClosure = carrierBind("f", outKey, "%t1",
                                            "fn() -> Str");
    envClosure.placeKind = MirPlaceKind::Owned;
    const MirFunction envBad = fn({block("entry", {
        bindOwned("text", sourceKey), createEnv, envClosure,
        envClosureCall("%t2", "f", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        drop("f", outKey), redefine("f", outKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(hasCode(allFindings(envBad), "drop-while-borrowed",
                   MirFindingSeverity::Definite) ||
               hasCode(allFindings(envBad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
           "rebind move-env closure slot under live result conflicts");
    expect(untrackedOf(envBad) == 0,
           "move-env closure result is tracked, not untracked");
    const MirFunction envClean = fn({block("entry", {
        bindOwned("text", sourceKey), createEnv, envClosure,
        envClosureCall("%t2", "f", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        useCarrier("part", carrierKey),
        drop("f", outKey), redefine("f", outKey),
        useCarrier("f", outKey), ret(),
    })});
    expect(definite(allFindings(envClean)) == 0,
           "move-env result used before slot rebind passes");

    MirCallInst createStatic;
    createStatic.result = "%t1";
    createStatic.callee = "closure";
    createStatic.builtinTag = "Closure.create_move";
    createStatic.type = "fn() -> Str";
    createStatic.span = IrSpan{28, 1};
    const MirFunction staticClean = fn({block("entry", {
        createStatic, envClosure,
        envClosureCall("%t2", "f", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        drop("f", outKey), redefine("f", outKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(definite(allFindings(staticClean)) == 0,
           "static closure result survives slot rebind");
    expect(untrackedOf(staticClean) == 0,
           "static closure result is tracked, not untracked");

    MirBindingInst unknownClosure = carrierBind(
        "f", outKey, "%t0", "fn() -> Str");
    unknownClosure.placeKind = MirPlaceKind::Owned;
    const MirFunction unknownBad = fn({block("entry", {
        unknownClosure, envClosureCall("%t2", "f", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        drop("f", outKey), redefine("f", outKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(hasCode(allFindings(unknownBad), "drop-while-borrowed",
                   MirFindingSeverity::Definite) ||
               hasCode(allFindings(unknownBad),
                       "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
           "rebind unknown closure slot under live result conflicts");

    // Immediate move-env literal: binding the result escapes
    // the temporary environment.
    const MirFunction immediateBad = fn({block("entry", {
        bindOwned("text", sourceKey), createEnv,
        envClosureCall("%t2", "%t1", ""),
        carrierBind("part", carrierKey, "%t2", "Str"),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(hasCode(allFindings(immediateBad),
                   "temporary-borrow-escape",
                   MirFindingSeverity::Definite),
           "binding immediate move-env result escapes environment");

    // Builtin element move-out and Fn-carrier Default: the
    // environment transfers to the adopting binding (pop) or
    // is payload-less static (Default), so rebinding releases
    // the previous owner instead of keeping it bound.
    MirCallInst pop;
    pop.result = "%t1";
    pop.callee = "fs.pop";
    pop.builtinTag = "Vec.pop";
    pop.builtinReceiver = owned("fs", otherKey);
    pop.borrowEnvResult = true;
    pop.type = "Maybe[fn() -> Int32]";
    pop.span = IrSpan{29, 1};
    const MirFunction popRelease = fn({block("entry", {
        bindOwned("source", sourceKey), bindOwned("fs", otherKey),
        borrowCall("%t0", "source", sourceKey,
                   "Maybe[fn() -> Int32]"),
        carrierBind("part", carrierKey, "%t0",
                    "Maybe[fn() -> Int32]"),
        pop,
        carrierStore("part", carrierKey, "%t1",
                     "Maybe[fn() -> Int32]"),
        redefine("source", sourceKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(definite(allFindings(popRelease)) == 0,
           "rebind Fn carrier from pop releases previous owner");
    expect(untrackedOf(popRelease) == 0,
           "pop Fn carrier is tracked, not untracked");

    MirCallInst fnDefault;
    fnDefault.result = "%t1";
    fnDefault.callee = "Maybe.default";
    fnDefault.builtinTag = "Default.default";
    fnDefault.type = "Maybe[fn() -> Int32]";
    fnDefault.span = IrSpan{30, 1};
    const MirFunction defaultRelease = fn({block("entry", {
        bindOwned("source", sourceKey),
        borrowCall("%t0", "source", sourceKey,
                   "Maybe[fn() -> Int32]"),
        carrierBind("part", carrierKey, "%t0",
                    "Maybe[fn() -> Int32]"),
        fnDefault,
        carrierStore("part", carrierKey, "%t1",
                     "Maybe[fn() -> Int32]"),
        redefine("source", sourceKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(definite(allFindings(defaultRelease)) == 0,
           "rebind Fn carrier from Default releases previous owner");
    expect(untrackedOf(defaultRelease) == 0,
           "Default Fn carrier is tracked, not untracked");

    // Fn ownership transfer (`var owned = fs` for a parameter
    // Vec[fn(..)], `var g = f` for a parameter closure): the
    // move transfers the environment provenance to the new
    // binding instead of borrowing the source slot, so the
    // transfer itself is clean, pop-then-push on the new
    // container stays legal while the popped element is live,
    // and rebinding/moving the new slot under a live call
    // result still conflicts at the new slot.
    const std::string transferKey = "$local.binding.5";
    MirBindingInst containerTransfer =
        moveBind("owned", outKey, "fs", otherKey);
    containerTransfer.type = "Vec[fn() -> Int32]";
    containerTransfer.init->type = "Vec[fn() -> Int32]";
    MirCallInst popOwned;
    popOwned.result = "%t3";
    popOwned.callee = "owned.pop";
    popOwned.builtinTag = "Vec.pop";
    popOwned.builtinReceiver = owned("owned", outKey);
    popOwned.borrowEnvResult = true;
    popOwned.type = "Maybe[fn() -> Int32]";
    popOwned.span = IrSpan{31, 1};
    MirCallInst pushOwned;
    pushOwned.callee = "owned.push";
    pushOwned.builtinTag = "Vec.push";
    pushOwned.builtinReceiver = owned("owned", outKey);
    pushOwned.type = "Unit";
    pushOwned.span = IrSpan{32, 1};
    const MirFunction transferPopPush = fn({block("entry", {
        bindOwned("fs", otherKey), containerTransfer, popOwned,
        carrierBind("popped", carrierKey, "%t3",
                    "Maybe[fn() -> Int32]"),
        pushOwned, useCarrier("popped", carrierKey),
        useCarrier("owned", outKey), ret(),
    })});
    expect(definite(allFindings(transferPopPush)) == 0,
           "parameter Fn container transfer, pop, then push passes");
    expect(untrackedOf(transferPopPush) == 0,
           "transferred Fn container is tracked, not untracked");

    MirBindingInst bareTransfer =
        moveBind("g", outKey, "f", otherKey);
    bareTransfer.type = "fn() -> Str";
    bareTransfer.init->type = "fn() -> Str";
    const MirFunction transferRebindBad = fn({block("entry", {
        bindOwned("f", otherKey), bareTransfer,
        envClosureCall("%t2", "g", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        drop("g", outKey), redefine("g", outKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(hasCode(allFindings(transferRebindBad),
                   "drop-while-borrowed",
                   MirFindingSeverity::Definite) ||
               hasCode(allFindings(transferRebindBad),
                       "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
           "rebind transferred closure slot under live result conflicts");
    expect(!hasCode(allFindings(transferRebindBad),
                    "move-while-borrowed",
                    MirFindingSeverity::Definite),
           "Fn transfer itself is not a move while borrowed");
    const MirFunction transferRebindClean = fn({block("entry", {
        bindOwned("f", otherKey), bareTransfer,
        envClosureCall("%t2", "g", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        useCarrier("part", carrierKey),
        drop("g", outKey), redefine("g", outKey),
        useCarrier("g", outKey), ret(),
    })});
    expect(definite(allFindings(transferRebindClean)) == 0,
           "transferred closure result used before slot rebind passes");

    MirBindingInst slotMove =
        moveBind("h", transferKey, "g", outKey);
    slotMove.type = "fn() -> Str";
    slotMove.init->type = "fn() -> Str";
    const MirFunction transferMoveBad = fn({block("entry", {
        bindOwned("f", otherKey), bareTransfer,
        envClosureCall("%t2", "g", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        slotMove, useCarrier("part", carrierKey),
        useCarrier("h", transferKey), ret(),
    })});
    // A plain move of the transferred closure slot while
    // its derived result is live transfers the
    // environment to the new binding (integrasi36): the
    // move itself is not a conflict, but dropping the
    // new binding before the result's last use is.
    expect(!hasCode(allFindings(transferMoveBad),
                    "move-while-borrowed",
                    MirFindingSeverity::Definite),
           "plain move transferred closure slot under live result passes");
    const MirFunction transferMoveDropBad = fn({block("entry", {
        bindOwned("f", otherKey), bareTransfer,
        envClosureCall("%t2", "g", outKey),
        carrierBind("part", carrierKey, "%t2", "Str"),
        slotMove, drop("h", transferKey),
        useCarrier("part", carrierKey), ret(),
    })});
    expect(hasCode(allFindings(transferMoveDropBad),
                   "drop-while-borrowed",
                   MirFindingSeverity::Definite),
           "drop plain-moved closure slot under live result conflicts");

    // Carrier-capture roots transfer with the closure: the
    // transfer move does not destroy the captured owner, but
    // mutating that owner while the transferred closure is
    // live still conflicts, and mutating it after the
    // transferred closure's last use passes.
    MirBindingInst captureTransfer =
        moveBind("g", transferKey, "f", outKey);
    captureTransfer.type = "fn() -> Int32";
    captureTransfer.init->type = "fn() -> Int32";
    const MirFunction captureTransferBad = fn({block("entry", {
        bindOwned("values", sourceKey),
        borrowCall("%t0", "values", sourceKey, "Span[Int32]"),
        carrierBind("view", carrierKey, "%t0", "Span[Int32]"),
        createMove, closure, captureTransfer,
        redefine("values", sourceKey),
        useCarrier("g", transferKey), ret(),
    })});
    expect(hasCode(allFindings(captureTransferBad),
                   "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "mutate captured owner while transferred closure live conflicts");
    const MirFunction captureTransferClean = fn({block("entry", {
        bindOwned("values", sourceKey),
        borrowCall("%t0", "values", sourceKey, "Span[Int32]"),
        carrierBind("view", carrierKey, "%t0", "Span[Int32]"),
        createMove, closure, captureTransfer,
        useCarrier("g", transferKey),
        redefine("values", sourceKey),
        use("values", sourceKey), ret(),
    })});
    expect(definite(allFindings(captureTransferClean)) == 0,
           "carrier-capture Fn transfer passes, owner free after last use");
    expect(untrackedOf(captureTransferClean) == 0,
           "carrier-capture transferred closure is tracked, not untracked");
}

} // namespace claw::frontend::mir_analysis_tests
