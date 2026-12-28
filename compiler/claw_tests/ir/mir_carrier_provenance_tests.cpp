// Carrier-provenance unit tests for the MIR borrow gate,
// over hand-built MIR: carrier rebind flows and pick/try
// token inheritance.

#include "mir_borrow_test_helpers.h"

namespace claw::frontend::mir_analysis_tests {


void testCarrierProvenance() {
    const std::string xKey = "$local.binding.1";
    const std::string viewKey = "$local.binding.2";
    // val view = values.span(); mutate owner; use view: the
    // carrier binding adopts the call temp's borrow provenance.
    const MirFunction bad = fn({block("entry", {
        bindOwned("values", xKey),
        borrowCall("%t0", "values", xKey, "Span[Int32]"),
        carrierBind("view", viewKey, "%t0", "Span[Int32]"),
        redefine("values", xKey), useCarrier("view", viewKey), ret(),
    })});
    expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "carrier span provenance conflicts with owner mutate");
    expect(untrackedOf(bad) == 0, "carrier span binding tracked");

    // Carrier copy inherits the same root.
    const std::string copyKey = "$local.binding.3";
    MirBindingInst copy;
    copy.name = "again";
    copy.type = "Span[Int32]";
    MirValue copyInit = value("view", viewKey);
    copyInit.placeKind = MirPlaceKind::Carrier;
    copy.init = copyInit;
    copy.bindingKey = copyKey;
    copy.placeKind = MirPlaceKind::Carrier;
    copy.span = IrSpan{11, 1};
    const MirFunction copyBad = fn({block("entry", {
        bindOwned("values", xKey),
        borrowCall("%t0", "values", xKey, "Span[Int32]"),
        carrierBind("view", viewKey, "%t0", "Span[Int32]"), copy,
        redefine("values", xKey), useCarrier("again", copyKey), ret(),
    })});
    expect(hasCode(allFindings(copyBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "carrier copy provenance conflicts with owner mutate");

    // Mutate after the carrier's last use stays clean.
    const MirFunction clean = fn({block("entry", {
        bindOwned("values", xKey),
        borrowCall("%t0", "values", xKey, "Span[Int32]"),
        carrierBind("view", viewKey, "%t0", "Span[Int32]"),
        useCarrier("view", viewKey), redefine("values", xKey),
        use("values", xKey), drop("values", xKey), ret(),
    })});
    expect(definite(allFindings(clean)) == 0,
           "owner mutate after carrier last use passes");

    // Span[fn] over a Vec[fn] owner whose fn payload proved
    // no capture roots (the empty/default owner state roots
    // only the static set): the span provenance roots at the
    // owner place itself, so mutating the owner while the
    // span is live is definite and mutating after its last
    // use is clean. Without the owner-place root the forward
    // state followed the owner's empty capture set and push
    // under a live Span[fn] passed this gate.
    const std::string fnVec = "Vec[fn(Int32) -> Int32]";
    const std::string fnSpan = "Span[fn(Int32) -> Int32]";
    MirCallInst emptyVec;
    emptyVec.result = "%t9";
    emptyVec.callee = "Vec.default";
    emptyVec.builtinTag = "Vec.default";
    emptyVec.type = fnVec;
    emptyVec.span = IrSpan{7, 1};
    MirBindingInst fnOwner = bindOwned("fs", xKey);
    fnOwner.type = fnVec;
    fnOwner.init = value("%t9");
    fnOwner.init->type = fnVec;
    MirCallInst fnSpanCall = borrowCall("%t0", "fs", xKey, fnSpan);
    fnSpanCall.builtinReceiver->type = fnVec;
    const MirFunction fnSpanBad = fn({block("entry", {
        emptyVec, fnOwner, fnSpanCall,
        carrierBind("view", viewKey, "%t0", fnSpan),
        redefine("fs", xKey), useCarrier("view", viewKey), ret(),
    })});
    expect(hasCode(allFindings(fnSpanBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "Span[fn] provenance roots at the Vec[fn] owner place");
    const MirFunction fnSpanClean = fn({block("entry", {
        emptyVec, fnOwner, fnSpanCall,
        carrierBind("view", viewKey, "%t0", fnSpan),
        useCarrier("view", viewKey), redefine("fs", xKey),
        use("fs", xKey), drop("fs", xKey), ret(),
    })});
    expect(definite(allFindings(fnSpanClean)) == 0,
           "Vec[fn] owner mutate after Span[fn] last use passes");

    // A user method returning a borrow of its receiver
    // (`box.view() -> ref Array[Int32, 3]`): lowering puts the
    // receiver in args[0], not builtinReceiver, so the stamped
    // borrowFromReceiver source is that first argument.
    MirCallInst methodCall;
    methodCall.result = "%t0";
    methodCall.callee = "Box.view";
    MirValue receiver = owned("box", xKey);
    methodCall.args = {receiver};
    methodCall.argParamKinds = {MirPlaceKind::Ref};
    methodCall.borrowFromReceiver = true;
    methodCall.type = "ref Array[Int32, 3]";
    methodCall.span = IrSpan{8, 1};
    const MirFunction methodBad = fn({block("entry", {
        bindOwned("box", xKey), methodCall,
        carrierBind("view", viewKey, "%t0", "ref Array[Int32, 3]"),
        redefine("box", xKey), useCarrier("view", viewKey), ret(),
    })});
    expect(hasCode(allFindings(methodBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "method receiver borrow provenance conflicts with mutate");
    expect(untrackedOf(methodBad) == 0,
           "method receiver borrow binding tracked");
}

void testCarrierRebindPayloadlessFlow() {
    const std::string xKey = "$local.binding.1";
    const std::string cKey = "$local.binding.2";
    const std::string maybeSpan = "Maybe[Span[Int32]]";
    const auto someSpan = [&](const std::string& spanTemp,
                              const std::string& resultTemp,
                              const std::string& ownerName,
                              const std::string& ownerKey) {
        return std::vector<MirInst>{
            borrowCall(spanTemp, ownerName, ownerKey, "Span[Int32]"),
            choiceMake(resultTemp, maybeSpan, "Some",
                       {carrierValue(spanTemp, "Span[Int32]")})};
    };
    const auto append = [](std::vector<MirInst>& insts,
                           std::vector<MirInst> more) {
        insts.insert(insts.end(), more.begin(), more.end());
    };

    // Straight rebind to None, then mutate the old owner while
    // the carrier is still used afterwards: the held value is
    // payload-less at the mutation, so no conflict. Rebinding
    // back to Some(view) before the mutation conflicts again.
    {
        std::vector<MirInst> insts{bindOwned("values", xKey)};
        append(insts, someSpan("%t0", "%t1", "values", xKey));
        insts.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        insts.push_back(choiceMake("%t2", maybeSpan, "None", {}));
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("values", xKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction clean = fn({block("entry", insts)});
        expect(definite(allFindings(clean)) == 0,
               "rebind carrier to None releases old owner at mutate");
        expect(untrackedOf(clean) == 0,
               "payload-less carrier rebind is tracked");

        std::vector<MirInst> badInsts{bindOwned("values", xKey)};
        append(badInsts, someSpan("%t0", "%t1", "values", xKey));
        badInsts.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        badInsts.push_back(choiceMake("%t2", maybeSpan, "None", {}));
        badInsts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        append(badInsts, someSpan("%t3", "%t4", "values", xKey));
        badInsts.push_back(carrierStore("c", cKey, "%t4", maybeSpan));
        badInsts.push_back(redefine("values", xKey));
        badInsts.push_back(useCarrier("c", cKey));
        badInsts.push_back(ret());
        const MirFunction bad = fn({block("entry", badInsts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "rebind back to Some(view) keeps owner borrowed");
    }

    // Result carrier rebound to Fail(...) releases the owner
    // the same way.
    {
        const std::string resultRef = "Result[ref Int32, ArenaError]";
        MirValue stale = value("StaleId");
        stale.type = "ArenaError";
        const MirFunction clean = fn({block("entry", {
            bindOwned("holder", xKey),
            borrowCall("%t0", "holder", xKey, resultRef),
            carrierBind("r", cKey, "%t0", resultRef),
            choiceMake("%t1", resultRef, "Fail", {stale}),
            carrierStore("r", cKey, "%t1", resultRef),
            redefine("holder", xKey), useCarrier("r", cKey), ret(),
        })});
        expect(definite(allFindings(clean)) == 0,
               "rebind Result carrier to Fail releases old owner");
    }

    MirBranchInst branch;
    branch.condition = value("flag");
    branch.trueLabel = "then";
    branch.falseLabel = "else";
    branch.span = IrSpan{11, 1};

    // Mutate in the branch where the carrier is None while
    // the other branch assigns Some(view): clean inside the
    // None branch, definite after the join where the carrier
    // may hold the view.
    {
        std::vector<MirInst> entry{bindOwned("values", xKey),
            choiceMake("%t0", maybeSpan, "None", {}),
            carrierBind("c", cKey, "%t0", maybeSpan), branch};
        std::vector<MirInst> thenInsts;
        append(thenInsts, someSpan("%t1", "%t2", "values", xKey));
        thenInsts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        thenInsts.push_back(go("join"));
        const MirFunction clean = fn({
            block("entry", entry),
            block("then", thenInsts),
            block("else", {redefine("values", xKey), go("join")}),
            block("join", {useCarrier("c", cKey), ret()}),
        });
        expect(definite(allFindings(clean)) == 0,
               "mutate owner in None branch passes");

        const MirFunction bad = fn({
            block("entry", entry),
            block("then", thenInsts),
            block("else", {go("join")}),
            block("join", {redefine("values", xKey),
                           useCarrier("c", cKey), ret()}),
        });
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "mutate owner after Some/None join conflicts");
    }

    // Both branches rebind to None: the join state is
    // payload-less, so mutating after the join passes.
    {
        std::vector<MirInst> entry{bindOwned("values", xKey)};
        append(entry, someSpan("%t0", "%t1", "values", xKey));
        entry.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        entry.push_back(branch);
        const auto noneBranch = [&](const std::string& temp) {
            return std::vector<MirInst>{
                choiceMake(temp, maybeSpan, "None", {}),
                carrierStore("c", cKey, temp, maybeSpan), go("join")};
        };
        const MirFunction clean = fn({
            block("entry", entry),
            block("then", noneBranch("%t2")),
            block("else", noneBranch("%t3")),
            block("join", {redefine("values", xKey),
                           useCarrier("c", cKey), ret()}),
        });
        expect(definite(allFindings(clean)) == 0,
               "both branches rebind None releases owner at join");
    }

    // Branch rebind to another owner's view: after the join
    // the carrier may borrow either owner, so mutating either
    // conflicts; a straight rebind releases the old owner.
    {
        const std::string bKey = "$local.binding.3";
        std::vector<MirInst> entry{bindOwned("first", xKey),
                                   bindOwned("second", bKey)};
        append(entry, someSpan("%t0", "%t1", "first", xKey));
        entry.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        std::vector<MirInst> thenInsts;
        append(thenInsts, someSpan("%t2", "%t3", "second", bKey));
        thenInsts.push_back(carrierStore("c", cKey, "%t3", maybeSpan));
        thenInsts.push_back(go("join"));
        std::vector<MirInst> branchEntry = entry;
        branchEntry.push_back(branch);
        for (const auto& owner :
             {std::pair{"first", xKey}, std::pair{"second", bKey}}) {
            const MirFunction bad = fn({
                block("entry", branchEntry),
                block("then", thenInsts),
                block("else", {go("join")}),
                block("join", {redefine(owner.first, owner.second),
                               useCarrier("c", cKey), ret()}),
            });
            expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                           MirFindingSeverity::Definite),
                   "branch-retargeted carrier keeps both owners");
        }
        std::vector<MirInst> straight = entry;
        append(straight, someSpan("%t2", "%t3", "second", bKey));
        straight.push_back(carrierStore("c", cKey, "%t3", maybeSpan));
        straight.push_back(redefine("first", xKey));
        straight.push_back(useCarrier("c", cKey));
        straight.push_back(ret());
        const MirFunction clean = fn({block("entry", straight)});
        expect(definite(allFindings(clean)) == 0,
               "straight rebind to other view releases old owner");
    }

    // Loop back edge: the carrier assigned Some(view) at the
    // end of the body may hold the view at the mutation near
    // the top of the next iteration, even though it starts
    // as None. Rebinding to None before the mutation on every
    // iteration releases it.
    {
        MirBranchInst loopBranch = branch;
        loopBranch.trueLabel = "body";
        loopBranch.falseLabel = "exit";
        const std::vector<MirInst> entry{
            bindOwned("values", xKey),
            choiceMake("%t0", maybeSpan, "None", {}),
            carrierBind("c", cKey, "%t0", maybeSpan), go("head")};
        const auto body = [&](bool rebindNoneFirst) {
            std::vector<MirInst> insts;
            if (rebindNoneFirst) {
                insts.push_back(
                    choiceMake("%t1", maybeSpan, "None", {}));
                insts.push_back(
                    carrierStore("c", cKey, "%t1", maybeSpan));
            }
            insts.push_back(redefine("values", xKey));
            insts.push_back(useCarrier("c", cKey));
            append(insts, someSpan("%t2", "%t3", "values", xKey));
            insts.push_back(carrierStore("c", cKey, "%t3", maybeSpan));
            insts.push_back(go("head"));
            return insts;
        };
        const MirFunction bad = fn({
            block("entry", entry),
            block("head", {loopBranch}),
            block("body", body(false)),
            block("exit", {useCarrier("c", cKey), ret()}),
        });
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "loop back-edge Some(view) conflicts at mutate");
        const MirFunction clean = fn({
            block("entry", entry),
            block("head", {loopBranch}),
            block("body", body(true)),
            block("exit", {useCarrier("c", cKey), ret()}),
        });
        expect(definite(allFindings(clean)) == 0,
               "loop rebind None before mutate releases owner");
    }

    // A copy snapshots the provenance: rebinding the original
    // to None does not release the owner while the copy is
    // still used.
    {
        const std::string copyKey = "$local.binding.3";
        MirBindingInst copy;
        copy.name = "again";
        copy.type = maybeSpan;
        copy.init = carrierValue("c", maybeSpan);
        copy.init->bindingKey = cKey;
        copy.bindingKey = copyKey;
        copy.placeKind = MirPlaceKind::Carrier;
        copy.span = IrSpan{12, 1};
        std::vector<MirInst> insts{bindOwned("values", xKey)};
        append(insts, someSpan("%t0", "%t1", "values", xKey));
        insts.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        insts.push_back(copy);
        insts.push_back(choiceMake("%t2", maybeSpan, "None", {}));
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("values", xKey));
        insts.push_back(useCarrier("again", copyKey));
        insts.push_back(ret());
        const MirFunction bad = fn({block("entry", insts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "carrier copy keeps owner after original rebind None");
    }
}

void testCarrierRebindCandidateCallFlow() {
    // A carrier result whose borrow source is not body-proven
    // (contract/generic-bound method, unproven export summary)
    // carries the candidate may-set stamp: provenance is the
    // borrow-typed inputs, so rebinding from such a call
    // replaces the carrier's previous roots with exactly the
    // candidate roots. An owner outside the candidate set is
    // released; every candidate owner stays borrowed; an
    // unstamped (unknown) call result stays conservative and
    // keeps the previous roots.
    const std::string localKey = "$local.binding.1";
    const std::string aKey = "$local.binding.2";
    const std::string bKey = "$local.binding.3";
    const std::string cKey = "$local.binding.4";
    const std::string hKey = "$local.binding.5";
    const std::string maybeSpan = "Maybe[Span[Int32]]";
    const auto someSpan = [&](const std::string& spanTemp,
                              const std::string& resultTemp,
                              const std::string& ownerName,
                              const std::string& ownerKey) {
        return std::vector<MirInst>{
            borrowCall(spanTemp, ownerName, ownerKey, "Span[Int32]"),
            choiceMake(resultTemp, maybeSpan, "Some",
                       {carrierValue(spanTemp, "Span[Int32]")})};
    };
    const auto append = [](std::vector<MirInst>& insts,
                           std::vector<MirInst> more) {
        insts.insert(insts.end(), more.begin(), more.end());
    };
    const auto refArg = [](const std::string& name,
                           const std::string& key) {
        MirValue arg = owned(name, key);
        arg.type = "Vec[Int32]";
        arg.useKind = MirUseKind::Borrow;
        return arg;
    };
    // h.pick_view(a, b) through a generic bound: owned
    // receiver in builtinReceiver, two ref arguments, result
    // stamped with the candidate may-set (or, with
    // `stamped` false, the unknown foreign/builtin shape).
    const auto candidateCall = [&](const std::string& result,
                                   const std::string& firstName,
                                   const std::string& firstKey,
                                   const std::string& secondName,
                                   const std::string& secondKey,
                                   bool stamped) {
        MirCallInst call;
        call.result = result;
        call.callee = "h.pick_view";
        call.builtinTag = std::string("Generic.method");
        call.builtinReceiver = owned("h", hKey);
        call.receiverParamKind = MirPlaceKind::Owned;
        call.args = {refArg(firstName, firstKey),
                     refArg(secondName, secondKey)};
        call.argParamKinds = {MirPlaceKind::Ref, MirPlaceKind::Ref};
        call.borrowFromCandidateInputs = stamped;
        call.type = maybeSpan;
        call.span = IrSpan{15, 1};
        return call;
    };
    const auto entryWithCarrier = [&]() {
        std::vector<MirInst> insts{bindOwned("local", localKey),
                                   bindOwned("a", aKey),
                                   bindOwned("b", bKey),
                                   bindOwned("h", hKey)};
        append(insts, someSpan("%t0", "%t1", "local", localKey));
        insts.push_back(carrierBind("c", cKey, "%t1", maybeSpan));
        return insts;
    };

    // Straight rebind from a candidate call over other owners:
    // mutating the previous owner while the carrier is still
    // used passes, and the carrier is tracked. Mutating a
    // candidate owner conflicts: the result may borrow it.
    {
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(
            candidateCall("%t2", "a", aKey, "b", bKey, true));
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction clean = fn({block("entry", insts)});
        expect(definite(allFindings(clean)) == 0,
               "rebind from candidate call releases previous owner");
        expect(untrackedOf(clean) == 0,
               "candidate call carrier rebind is tracked");

        for (const auto& owner :
             {std::pair{"a", aKey}, std::pair{"b", bKey}}) {
            std::vector<MirInst> badInsts = entryWithCarrier();
            badInsts.push_back(
                candidateCall("%t2", "a", aKey, "b", bKey, true));
            badInsts.push_back(
                carrierStore("c", cKey, "%t2", maybeSpan));
            badInsts.push_back(redefine(owner.first, owner.second));
            badInsts.push_back(useCarrier("c", cKey));
            badInsts.push_back(ret());
            const MirFunction bad = fn({block("entry", badInsts)});
            expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                           MirFindingSeverity::Definite),
                   "candidate owner stays borrowed after rebind");
        }

        // The call really may borrow the mutated owner when
        // that owner is one of its candidate inputs.
        std::vector<MirInst> badInsts = entryWithCarrier();
        badInsts.push_back(
            candidateCall("%t2", "local", localKey, "b", bKey, true));
        badInsts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        badInsts.push_back(redefine("local", localKey));
        badInsts.push_back(useCarrier("c", cKey));
        badInsts.push_back(ret());
        const MirFunction bad = fn({block("entry", badInsts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "candidate call borrowing mutated owner conflicts");
    }

    // An unstamped call result is unknown provenance: the
    // rebind keeps the previous roots (the conservative
    // foreign/builtin boundary), so the same shape conflicts.
    {
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(
            candidateCall("%t2", "a", aKey, "b", bKey, false));
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction bad = fn({block("entry", insts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "unknown call rebind keeps previous owner");
    }

    // An unproven derived source (borrowSourceArg) beside the
    // candidate stamp: every candidate stays borrowed, not
    // only the derived one, and the previous owner is released.
    {
        const auto unprovenCall = [&]() {
            MirCallInst call =
                candidateCall("%t2", "a", aKey, "b", bKey, true);
            call.borrowSourceArg = 0;
            return call;
        };
        std::vector<MirInst> cleanInsts = entryWithCarrier();
        cleanInsts.push_back(unprovenCall());
        cleanInsts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        cleanInsts.push_back(redefine("local", localKey));
        cleanInsts.push_back(useCarrier("c", cKey));
        cleanInsts.push_back(ret());
        const MirFunction clean = fn({block("entry", cleanInsts)});
        expect(definite(allFindings(clean)) == 0,
               "unproven call rebind releases previous owner");

        std::vector<MirInst> badInsts = entryWithCarrier();
        badInsts.push_back(unprovenCall());
        badInsts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        badInsts.push_back(redefine("b", bKey));
        badInsts.push_back(useCarrier("c", cKey));
        badInsts.push_back(ret());
        const MirFunction bad = fn({block("entry", badInsts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "unproven call keeps non-derived candidate borrowed");
    }

    // A proven multi-source return stamps every source in
    // borrowSourceArgs (pick2(a, b, c) returning a view of
    // a or b): both named owners stay borrowed after the
    // rebind, the non-source argument and the previous
    // owner are released, and no candidate stamp is needed.
    {
        const std::string cOwnerKey = "$local.binding.8";
        const auto provenCall = [&]() {
            MirCallInst call;
            call.result = "%t2";
            call.callee = "pick2";
            call.args = {refArg("a", aKey), refArg("b", bKey),
                         refArg("other", cOwnerKey)};
            call.argParamKinds = {MirPlaceKind::Ref,
                                  MirPlaceKind::Ref,
                                  MirPlaceKind::Ref};
            call.borrowSourceArg = 0;
            call.borrowSourceArgs = {0, 1};
            call.type = maybeSpan;
            call.span = IrSpan{23, 1};
            return call;
        };
        const auto build = [&](const std::string& mutateName,
                               const std::string& mutateKey) {
            std::vector<MirInst> insts = entryWithCarrier();
            insts.push_back(bindOwned("other", cOwnerKey));
            insts.push_back(provenCall());
            insts.push_back(
                carrierStore("c", cKey, "%t2", maybeSpan));
            insts.push_back(redefine(mutateName, mutateKey));
            insts.push_back(useCarrier("c", cKey));
            insts.push_back(ret());
            return fn({block("entry", insts)});
        };
        expect(definite(allFindings(build("local", localKey))) == 0,
               "proven multi-source rebind releases previous owner");
        expect(definite(allFindings(build("other", cOwnerKey))) == 0,
               "proven multi-source return releases non-source input");
        for (const auto& owner :
             {std::pair{"a", aKey}, std::pair{"b", bKey}}) {
            expect(hasCode(allFindings(build(owner.first, owner.second)),
                           "mutate-while-borrowed",
                           MirFindingSeverity::Definite),
                   "proven multi-source return keeps every source borrowed");
        }
        expect(untrackedOf(build("other", cOwnerKey)) == 0,
               "proven multi-source carrier is tracked");
    }

    MirBranchInst branch;
    branch.condition = value("flag");
    branch.trueLabel = "then";
    branch.falseLabel = "else";
    branch.span = IrSpan{16, 1};

    // Conditional candidate rebind: one path still holds
    // Some(local view), so mutating after the join conflicts.
    // Rebinding in both branches releases the previous owner.
    {
        std::vector<MirInst> entry = entryWithCarrier();
        entry.push_back(branch);
        const auto rebindBranch = [&](const std::string& temp) {
            return std::vector<MirInst>{
                candidateCall(temp, "a", aKey, "b", bKey, true),
                carrierStore("c", cKey, temp, maybeSpan),
                go("join")};
        };
        const MirFunction bad = fn({
            block("entry", entry),
            block("then", rebindBranch("%t2")),
            block("else", {go("join")}),
            block("join", {redefine("local", localKey),
                           useCarrier("c", cKey), ret()}),
        });
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "conditional candidate rebind keeps previous owner");
        const MirFunction clean = fn({
            block("entry", entry),
            block("then", rebindBranch("%t2")),
            block("else", rebindBranch("%t3")),
            block("join", {redefine("local", localKey),
                           useCarrier("c", cKey), ret()}),
        });
        expect(definite(allFindings(clean)) == 0,
               "both branches candidate rebind releases owner");
    }

    // A copy snapshots the old provenance: rebinding the
    // original from a candidate call does not release the
    // previous owner while the copy is still used.
    {
        const std::string copyKey = "$local.binding.6";
        MirBindingInst copy;
        copy.name = "again";
        copy.type = maybeSpan;
        copy.init = carrierValue("c", maybeSpan);
        copy.init->bindingKey = cKey;
        copy.bindingKey = copyKey;
        copy.placeKind = MirPlaceKind::Carrier;
        copy.span = IrSpan{17, 1};
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(copy);
        insts.push_back(
            candidateCall("%t2", "a", aKey, "b", bKey, true));
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("again", copyKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction bad = fn({block("entry", insts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "carrier copy keeps owner after candidate rebind");
    }

    // A carrier-typed candidate argument contributes its own
    // roots: Some(a view) as an argument keeps `a` borrowed
    // and releases the previous owner.
    {
        const auto carrierArgCall = [&]() {
            MirCallInst call;
            call.result = "%t4";
            call.callee = "h.pick_carrier";
            call.builtinTag = std::string("Generic.method");
            call.builtinReceiver = owned("h", hKey);
            call.receiverParamKind = MirPlaceKind::Owned;
            call.args = {carrierValue("%t3", maybeSpan),
                         carrierValue("%t5", maybeSpan)};
            call.argParamKinds = {MirPlaceKind::Carrier,
                                  MirPlaceKind::Carrier};
            call.borrowFromCandidateInputs = true;
            call.type = maybeSpan;
            call.span = IrSpan{18, 1};
            return call;
        };
        const auto build = [&](const std::string& mutateName,
                               const std::string& mutateKey) {
            std::vector<MirInst> insts = entryWithCarrier();
            append(insts, someSpan("%t2", "%t3", "a", aKey));
            insts.push_back(
                choiceMake("%t5", maybeSpan, "None", {}));
            insts.push_back(carrierArgCall());
            insts.push_back(
                carrierStore("c", cKey, "%t4", maybeSpan));
            insts.push_back(redefine(mutateName, mutateKey));
            insts.push_back(useCarrier("c", cKey));
            insts.push_back(ret());
            return fn({block("entry", insts)});
        };
        expect(definite(allFindings(build("local", localKey))) == 0,
               "carrier candidate argument releases previous owner");
        expect(hasCode(allFindings(build("a", aKey)),
                       "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "carrier candidate argument keeps its owner borrowed");
    }

    // An Fn-typed candidate argument contributes its captures:
    // a closure capturing `local` keeps `local` borrowed after
    // the rebind, even with a plain parameter kind stamp.
    {
        const std::string fKey = "$local.binding.7";
        MirCallInst create;
        create.result = std::string("%t2");
        create.callee = "closure#0";
        create.builtinTag = std::string("Closure.create");
        create.args = {owned("local", localKey)};
        create.argParamKinds = {MirPlaceKind::Ref};
        create.type = "fn() -> Maybe[Span[Int32]]";
        create.span = IrSpan{19, 1};
        MirBindingInst fBind;
        fBind.name = "make";
        fBind.type = "fn() -> Maybe[Span[Int32]]";
        fBind.init = value("%t2");
        fBind.init->placeKind = MirPlaceKind::Ref;
        fBind.bindingKey = fKey;
        fBind.placeKind = MirPlaceKind::Ref;
        fBind.span = IrSpan{20, 1};
        MirCallInst call;
        call.result = "%t3";
        call.callee = "h.pick_with";
        call.builtinTag = std::string("Generic.method");
        call.builtinReceiver = owned("h", hKey);
        call.receiverParamKind = MirPlaceKind::Owned;
        MirValue fnArg = value("make", fKey);
        fnArg.type = "fn() -> Maybe[Span[Int32]]";
        fnArg.placeKind = MirPlaceKind::Plain;
        call.args = {fnArg, refArg("a", aKey)};
        call.argParamKinds = {MirPlaceKind::Plain, MirPlaceKind::Ref};
        call.borrowFromCandidateInputs = true;
        call.type = maybeSpan;
        call.span = IrSpan{21, 1};
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(create);
        insts.push_back(fBind);
        insts.push_back(call);
        insts.push_back(carrierStore("c", cKey, "%t3", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction bad = fn({block("entry", insts)});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "Fn candidate argument keeps captured owner borrowed");
    }

    // A stamped candidate call with no candidate input at all
    // (`make[Maybe[Span[T]]]()` over a `T: Default` bound):
    // the may-set is empty, so the result is static/None and
    // the rebind releases the previous owner. The same call
    // without the stamp (the foreign/builtin unknown shape)
    // stays conservative and keeps it.
    for (const bool stamped : {true, false}) {
        MirCallInst call;
        call.result = "%t2";
        call.callee = "make";
        call.builtinTag = std::string("Generic.call");
        call.borrowFromCandidateInputs = stamped;
        call.type = maybeSpan;
        call.span = IrSpan{22, 1};
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(call);
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction flow = fn({block("entry", insts)});
        if (stamped) {
            expect(definite(allFindings(flow)) == 0,
                   "zero-candidate call rebind releases previous owner");
            expect(untrackedOf(flow) == 0,
                   "zero-candidate call carrier rebind is tracked");
        } else {
            expect(hasCode(allFindings(flow), "mutate-while-borrowed",
                           MirFindingSeverity::Definite),
                   "unstamped zero-input call keeps previous owner");
        }
    }

    // An exact derived source beside the stamp with no other
    // candidate input keeps exactly that source borrowed: the
    // empty may-set must not wash the exact root away.
    {
        MirCallInst call;
        call.result = "%t2";
        call.callee = "pick_one";
        call.args = {owned("a", aKey)};
        call.argParamKinds = {MirPlaceKind::Owned};
        call.borrowSourceArg = 0;
        call.borrowFromCandidateInputs = true;
        call.type = maybeSpan;
        call.span = IrSpan{23, 1};
        const auto build = [&](const std::string& mutateName,
                               const std::string& mutateKey) {
            std::vector<MirInst> insts = entryWithCarrier();
            insts.push_back(call);
            insts.push_back(
                carrierStore("c", cKey, "%t2", maybeSpan));
            insts.push_back(redefine(mutateName, mutateKey));
            insts.push_back(useCarrier("c", cKey));
            insts.push_back(ret());
            return fn({block("entry", insts)});
        };
        expect(definite(allFindings(build("local", localKey))) == 0,
               "exact-source call rebind releases previous owner");
        expect(hasCode(allFindings(build("a", aKey)),
                       "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "exact source stays borrowed beside empty may-set");
    }

    // `Maybe[Span[T]].default()` is the builtin None (the
    // orphan rule keeps a user Default impl off the carrier),
    // so its result borrows no owner and the rebind releases
    // the previous owner like a payload-less `None`.
    {
        MirCallInst call;
        call.result = "%t2";
        call.callee = "Maybe[Span[Int32]].default";
        call.builtinTag = std::string("Default.default");
        call.type = maybeSpan;
        call.span = IrSpan{24, 1};
        std::vector<MirInst> insts = entryWithCarrier();
        insts.push_back(call);
        insts.push_back(carrierStore("c", cKey, "%t2", maybeSpan));
        insts.push_back(redefine("local", localKey));
        insts.push_back(useCarrier("c", cKey));
        insts.push_back(ret());
        const MirFunction clean = fn({block("entry", insts)});
        expect(definite(allFindings(clean)) == 0,
               "carrier Default rebind releases previous owner");
        expect(untrackedOf(clean) == 0,
               "carrier Default rebind is tracked");
    }
}

void testPickTryTokenInheritance() {
    const std::string arenaKey = "$local.binding.1";
    const std::string nodeKey = "$local.binding.2";
    MirPickInst pick;
    pick.value = value("%t0");
    pick.value.type = "Result[ref Node, ArenaError]";
    MirPickCase ok;
    ok.tag = "Ok";
    ok.bindings = {"node"};
    ok.targetLabel = "ok";
    ok.bindingKeys = {nodeKey};
    ok.bindingPlaceKinds = {MirPlaceKind::Ref};
    MirPickCase fail;
    fail.tag = "Fail";
    fail.targetLabel = "fail";
    pick.cases = {ok, fail};
    pick.span = IrSpan{8, 1};
    // pick arena.try_get(id) { Ok(node) { reset; use node } }
    const MirFunction bad = fn({
        block("entry", {
            bindOwned("arena", arenaKey),
            borrowCall("%t0", "arena", arenaKey,
                       "Result[ref Node, ArenaError]"),
            pick}),
        block("ok", {redefine("arena", arenaKey),
                     useRef("node", nodeKey, false), go("join")}),
        block("fail", {go("join")}),
        block("join", {ret()}),
    });
    expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "pick payload inherits scrutinee borrow token");

    // An owned payload owns its data: mutating the scrutinee
    // owner while the payload is used is legal.
    MirPickInst ownedPick = pick;
    ownedPick.cases[0].bindingPlaceKinds = {MirPlaceKind::Owned};
    const MirFunction ownedClean = fn({
        block("entry", {
            bindOwned("arena", arenaKey),
            borrowCall("%t0", "arena", arenaKey,
                       "Result[ref Node, ArenaError]"),
            ownedPick}),
        block("ok", {redefine("arena", arenaKey),
                     use("node", nodeKey), go("join")}),
        block("fail", {go("join")}),
        block("join", {ret()}),
    });
    expect(definite(allFindings(ownedClean)) == 0,
           "owned pick payload inherits no borrow");

    // try ok payload inherits the same way.
    MirTryInst tryInst;
    tryInst.value = value("%t0");
    tryInst.value.type = "Result[ref Node, ArenaError]";
    tryInst.okName = "node";
    tryInst.failName = "error";
    tryInst.failLabel = "fail";
    tryInst.okBindingKey = nodeKey;
    tryInst.consumesScrutinee = true;
    tryInst.okPlaceKind = MirPlaceKind::Ref;
    tryInst.span = IrSpan{8, 1};
    const MirFunction tryBad = fn({
        block("entry", {
            bindOwned("arena", arenaKey),
            borrowCall("%t0", "arena", arenaKey,
                       "Result[ref Node, ArenaError]"),
            tryInst, redefine("arena", arenaKey),
            useRef("node", nodeKey, false), ret()}),
        block("fail", {ret()}),
    });
    expect(hasCode(allFindings(tryBad), "mutate-while-borrowed",
                   MirFindingSeverity::Definite),
           "try payload inherits scrutinee borrow token");
}

void testClosureCaptureProvenance() {
    const std::string aKey = "$local.binding.1";
    const std::string bKey = "$local.binding.2";
    const std::string fKey = "$local.binding.3";
    MirCallInst create;
    create.result = std::string("%t0");
    create.callee = "closure#0";
    create.builtinTag = std::string("Closure.create");
    create.args = {owned("first", aKey), owned("second", bKey)};
    create.argParamKinds = {MirPlaceKind::Ref, MirPlaceKind::Ref};
    create.type = "fn() -> USize";
    create.span = IrSpan{8, 1};
    MirBindingInst fBind;
    fBind.name = "measure";
    fBind.type = "fn() -> USize";
    fBind.init = value("%t0");
    fBind.init->placeKind = MirPlaceKind::Ref;
    fBind.bindingKey = fKey;
    fBind.placeKind = MirPlaceKind::Ref;
    fBind.span = IrSpan{9, 1};
    // Mutating either capture while the closure is still used
    // conflicts; the closure holds both roots.
    for (const auto& owner : {std::pair{"first", aKey},
                              std::pair{"second", bKey}}) {
        const MirFunction bad = fn({block("entry", {
            bindOwned("first", aKey), bindOwned("second", bKey),
            create, fBind, redefine(owner.first, owner.second),
            useRef("measure", fKey, false), ret(),
        })});
        expect(hasCode(allFindings(bad), "mutate-while-borrowed",
                       MirFindingSeverity::Definite),
               "closure capture provenance conflicts with owner mutate");
        expect(untrackedOf(bad) == 0, "closure binding tracked");
    }
    const MirFunction clean = fn({block("entry", {
        bindOwned("first", aKey), bindOwned("second", bKey),
        create, fBind, useRef("measure", fKey, false),
        redefine("first", aKey), use("first", aKey),
        drop("first", aKey), ret(),
    })});
    expect(definite(allFindings(clean)) == 0,
           "capture mutate after closure last use passes");
}

} // namespace claw::frontend::mir_analysis_tests
