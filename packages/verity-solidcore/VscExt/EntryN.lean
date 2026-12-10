-- Generic library content. See README.md, section "v8 layer".
import VscExt.CertN
import VscExt.EntryM
import VeritySolidCore.Direct.Bytes.ModSliceSound

/-!
# `restricted` entry points with a v8 body (`VscExt.EntryN`)

Extends the v7 `restricted` entry checker (`VscExt.EntryM`) to v8 `StN` (`VscExt.CertN`):
* Proves **`ozModSlice_fmp_le`**: on any continuing `ozModSlice` run, the post-modifier free-memory
  pointer satisfies `(dM.world.memory 64).val ≤ 608 + 96 * ((ctx.calldata.length + 31) / 32)`;
* Adds **`headroom : Nat := 0`** to `DFnCertAN` so post-modifier bodies that allocate memory / issue
  `yulMemoryCall` (e.g. `extCallVoidInt2` / `callVoidInt2`) start at `cap = yulMemoryCallRangeLimit - c.headroom`
  under `hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + c.headroom ≤ yulMemoryCallRangeLimit`
  (identical to v7 when `headroom = 0`);
* Supports signed downcast errors (`ErrorAgreesInt`, `errWidthsOKN`) via `c.body.signedErrors`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes
open EvmCompiler.Simulation

open private body_splitAE body_splitRetAE noAlias_ozHoist midSRelEA postBody_agreesE_void
  postBody_agreesE_named preRetLinksE_ok from VeritySolidCore.Direct.Bytes.CertModESound

set_option autoImplicit false

/-! ## Tight post-modifier FMP bound (`ozModSlice_fmp_le`) -/

private theorem fmp_of_memAllocInvN {w : Verity.ContractState} {fp : Nat}
    (hcoh : PhysicalMemory.Coherent w) (hinv : MemAllocInv w.byteMemory fp) :
    (w.memory 64).val = fp :=
  (congrArg Verity.Core.Uint256.val (hcoh 64)).trans hinv.fp_word

private theorem ozModSlice_delayed_req2 {ctx : Context} {stDel : DenoteState} {st1SC : State}
    {mDel : DenoteMemory.Memory} {amSlot gas : Nat}
    (hmDel : stDel.world.byteMemory = mDel) (hselfD : stDel.world.thisAddress.val = ctx.self)
    (hobsDel : BytesObs mDel (384 + 32 * ((ctx.calldata.length + 31) / 32) + 96 + ((ctx.calldata.length + 31) / 32) * 32 + 28)
      (consumePayloadBytes ctx.sender ctx.calldata)) :
    let nw := (ctx.calldata.length + 31) / 32
    let auth2 := laneOf (stDel.world.storageWords (.slot amSlot)).val 0 20
    let ptr := 384 + 32 * nw + 96 + nw * 32 + 28
    let len := (3 + nw) * 32 + 4
    ReqImage ({ kind := .call, caller := stDel.world.thisAddress.val, target := auth2 % 2 ^ 160, value := 0, gas := gas, calldata := (List.range len).map fun i => UInt8.ofNat (stDel.world.physicalByte (ptr + i)).val })
      (.external (snapshotWorld { ctx with checked := true } st1SC)
        (.call (buildCallRequest { ctx with checked := true } .call auth2 (consumePayloadBytes ctx.sender ctx.calldata) 0 none))) := by
  intro nw auth2 ptr len
  have hlenEq : (consumePayloadBytes ctx.sender ctx.calldata).length = len := length_consumePayloadBytes ctx.sender ctx.calldata
  have hauthMod : auth2 % 2 ^ 160 = auth2 := Nat.mod_eq_of_lt (laneOf_lt _ 0 20)
  refine ⟨rfl, by simp only [buildCallRequest, hauthMod], by simp only [buildCallRequest, hselfD], rfl, ?_⟩
  simp only [buildCallRequest]
  rw [bytesToByteArray_data_toList, ← hlenEq]; exact (list_range_physicalByte_eq_of_bytesObs hmDel hobsDel).symm

private def ozVarLen : String :=
  match ozModDelPayloadBody.getLast? with | some (.forEach _ (.localVar x) _) => x | _ => ""
private def ozVarB0 : String :=
  match ozModBranchStmts 0 "" with | [.letVar x _, _] => x | _ => ""
private def ozVarB1 : String :=
  match ozModBranchStmts 0 "" with | [_, .ite _ (.letVar x _ :: _) _] => x | _ => ""
private def ozVarAuth : String :=
  match ozModDelCallStmts with | [.ecm _ [.localVar x], _, _, _] => x | _ => ""
private def ozVarPtr : String :=
  match ozModDelCallStmts with | [_, _, .ecm _ [_, .localVar x, _, _, _], _] => x | _ => ""
private def ozVarLen2 : String :=
  match ozModDelCallStmts with | [_, _, .ecm _ [_, _, .localVar x, _, _], _] => x | _ => ""
private def ozVarCode : String :=
  match ozModDelCallStmts with | [_, .ite (.eq (.localVar x) _) _ _, _, _] => x | _ => ""
private def ozVarOk : String :=
  match ozModDelCallStmts with | [_, _, _, .ite (.eq (.localVar x) _) _ _] => x | _ => ""

private theorem ozModSlice_delayed_call_fmp {oracle : DenoteOracle} {fields : List Field}
    {amSlot gas : Nat} {rawField : String} {A : Adv} {ans : Answerer} {ctx : Context}
    {stDel dM : DenoteState} {st1SC : State} {mDel : DenoteMemory.Memory}
    (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hA : stDel.byteCallAdversary = some A) (hG : stDel.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hmDel : stDel.world.byteMemory = mDel)
    (hinvDel : MemAllocInv mDel (608 + 96 * ((ctx.calldata.length + 31) / 32)))
    (hWRDel : WorldRel ctx.self stDel.world (snapshotWorld { ctx with checked := true } st1SC))
    (hselfD : stDel.world.thisAddress.val = ctx.self)
    (hauthDel : lookupValue stDel.bindings ozVarAuth = laneOf (stDel.world.storageWords (.slot amSlot)).val 0 20)
    (hptrDel : lookupValue stDel.bindings ozVarPtr = 384 + 32 * ((ctx.calldata.length + 31) / 32) + 96 + ((ctx.calldata.length + 31) / 32) * 32 + 28)
    (hlenDel : lookupValue stDel.bindings ozVarLen2 = (3 + (ctx.calldata.length + 31) / 32) * 32 + 4)
    (hslotDel : lookupValue stDel.bindings "raw_slot" = amSlot)
    (hobsDel : BytesObs mDel (384 + 32 * ((ctx.calldata.length + 31) / 32) + 96 + ((ctx.calldata.length + 31) / 32) * 32 + 28) (consumePayloadBytes ctx.sender ctx.calldata))
    (hlimDel : 384 + 32 * ((ctx.calldata.length + 31) / 32) + 96 + ((ctx.calldata.length + 31) / 32) * 32 + 28 + ((3 + (ctx.calldata.length + 31) / 32) * 32 + 4) ≤ yulMemoryCallRangeLimit)
    (hExec : execStmtList oracle fields stDel (ozModDelCallStmts ++ ozModDelClear0 rawField) = .continue dM) :
    (dM.world.memory 64).val ≤ 608 + 96 * ((ctx.calldata.length + 31) / 32) := by
  set nw := (ctx.calldata.length + 31) / 32; set auth2 := laneOf (stDel.world.storageWords (.slot amSlot)).val 0 20
  by_cases hcode : (stDel.world.accountWorld (Verity.Core.Address.ofNat auth2)).code.length = 0
  · have hEmpty := exec_amConsumeCall_emptyCode (oracle := oracle) (fields := fields) (st := stDel) (v53 := ozVarCode) hauthDel hcode
    dsimp only [ozVarCode, ozVarAuth, ozModDelCallStmts] at hEmpty
    have hsp : ozModDelCallStmts ++ ozModDelClear0 rawField =
        (ozModDelCallStmts.take 2) ++ (ozModDelCallStmts.drop 2 ++ ozModDelClear0 rawField) := rfl
    rw [hsp, execStmtList_append] at hExec; dsimp only [ozModDelCallStmts, List.take] at hExec; rw [hEmpty] at hExec; cases hExec
  · have hpos : 0 < (stDel.world.accountWorld (Verity.Core.Address.ofNat auth2)).code.length := Nat.pos_of_ne_zero hcode
    set ptr := 384 + 32 * nw + 96 + nw * 32 + 28; set len := (3 + nw) * 32 + 4
    set req2 : ByteExternalCall.Request := { kind := .call, caller := stDel.world.thisAddress.val, target := auth2 % 2 ^ 160, value := 0, gas := gas, calldata := (List.range len).map fun i => UInt8.ofNat (stDel.world.physicalByte (ptr + i)).val }
    set cr2 := buildCallRequest { ctx with checked := true } .call auth2 (consumePayloadBytes ctx.sender ctx.calldata) 0 none
    have hE2 := hEnv stDel.world (snapshotWorld { ctx with checked := true } st1SC) req2 cr2 hWRDel
      (ozModSlice_delayed_req2 (st1SC := st1SC) (amSlot := amSlot) (gas := gas) hmDel hselfD hobsDel)
    cases hs2 : (A.respond req2 stDel.world).succeeded with
    | false =>
        have hRev := exec_amConsumeCall_revert (oracle := oracle) (fields := fields) (st := stDel) (authVar := ozVarAuth) (ptrVar := ozVarPtr) (lenVar := ozVarLen2) (v53 := ozVarCode) (v54 := ozVarOk) (req := req2) hA hG hauthDel hptrDel hlenDel hpos (Or.inr hlimDel) rfl hE2.1 (by rw [ByteExternalCall.execute]; exact hs2) (by decide)
        dsimp only [ozVarCode, ozVarAuth, ozVarPtr, ozVarLen2, ozVarOk, ozModDelCallStmts] at hRev
        unfold ozModDelCallStmts at hExec; rw [execStmtList_append, hRev] at hExec; cases hExec
    | true =>
        have hOk := exec_amConsumeCall_ok (oracle := oracle) (fields := fields) (st := stDel) (authVar := ozVarAuth) (ptrVar := ozVarPtr) (lenVar := ozVarLen2) (v53 := ozVarCode) (v54 := ozVarOk) (req := req2) hA hG hauthDel hptrDel hlenDel hpos (Or.inr hlimDel) rfl hE2.1 (by rw [ByteExternalCall.execute]; exact hs2) (by decide)
        dsimp only [ozVarCode, ozVarAuth, ozVarPtr, ozVarLen2, ozVarOk, ozModDelCallStmts] at hOk
        set obs2 := ByteExternalCall.execute A req2 stDel.world
        set w2Mod : Verity.ContractState := { obs2.world.copyPhysicalMemory (rawPhysicalByte obs2.returndata) 0 0 0 with rawReturndata := some obs2.returndata }
        set stAfter : DenoteState := { stDel with world := w2Mod, bindings := bindValue (bindValue stDel.bindings ozVarCode (stDel.world.accountWorld (Verity.Core.Address.ofNat auth2)).code.length) ozVarOk 1, byteCallAccesses := stDel.byteCallAccesses ++ obs2.touched }
        obtain ⟨bsClear, hclear, _⟩ := ozModel_delClear0 (oracle := oracle) (fields := fields) stAfter hamLt hraw (by simp only [stAfter]; rw [lookupValue_bindValue_ne _ _ (by decide), lookupValue_bindValue_ne _ _ (by decide), hslotDel])
        unfold ozModDelCallStmts at hExec; rw [execStmtList_append_continue _ hOk] at hExec
        dsimp only [stAfter, ozVarCode, ozVarOk, ozModDelCallStmts] at hclear; rw [hclear] at hExec; cases hExec
        have hfk2 : FrameKept stDel.world obs2.world := by simpa [obs2, ByteExternalCall.execute] using (hE2.2.2.2.1 hs2).2
        have hmemEq : ∀ x, 64 ≤ x → w2Mod.byteMemory.readByte x = mDel.readByte x := fun x hx => by
          change (obs2.world.byteMemory.copyFrom (rawPhysicalByte obs2.returndata) 0 0 0).readByte x = _
          rw [readByte_copyFrom, if_neg (by omega), hfk2.byteMemory, hmDel]
        have hfmp := fmp_of_memAllocInvN (w := w2Mod) (fun off => coherent_install obs2.world _ off) (memAllocInv_of_agree_ge64 hinvDel hmemEq)
        simpa [stAfter, Verity.ContractState.writePhysicalSlots] using Nat.le_of_eq hfmp

private theorem ozModSlice_delayed_fmp {oracle : DenoteOracle} {fields : List Field}
    {amSlot gas : Nat} {rawField : String} {A : Adv} {ans : Answerer} {ctx : Context}
    {stPost dM : DenoteState} {stPostSC : State}
    (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hA : stPost.byteCallAdversary = some A) (hG : stPost.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hcoh : PhysicalMemory.Coherent stPost.world)
    (hinv : MemAllocInv stPost.world.byteMemory (384 + 32 * ((ctx.calldata.length + 31) / 32)))
    (hobs2 : BytesObs stPost.world.byteMemory 128 ctx.calldata)
    (hdata : lookupValue stPost.bindings "data" = 128) (hlen : lookupValue stPost.bindings ozVarLen = ctx.calldata.length)
    (hslot : lookupValue stPost.bindings "raw_slot" = amSlot)
    (hwr1 : WorldRel ctx.self stPost.world (snapshotWorld { ctx with checked := true } stPostSC))
    (hS1 : StorageAgrees stPost.world stPostSC) (hWF1 : StorageMap.WF stPostSC.storage)
    (hsender : stPost.world.sender.val = ctx.sender) (hself : stPost.world.thisAddress.val = ctx.self)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hDelExec : execStmtList oracle fields stPost (ozModDelayedStmts amSlot rawField) = .continue dM) :
    (dM.world.memory 64).val ≤ 608 + 96 * ((ctx.calldata.length + 31) / 32) := by
  obtain ⟨bsDel, mDel, hpre, hauthDel, hptrDel, hlenDel, hslotDel, _, hobsDel, hlimDel, hinvDel⟩ :=
    ozModel_delayedPrefix (oracle := oracle) (fields := fields) stPost ctx hamLt hraw hcoh hinv hobs2 hdata (by simpa [ozVarLen, ozModDelPayloadBody, allocBlock] using hlen) hslot (by omega) (by omega)
  set w1 := stPost.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (stPost.world.storageWords (.slot amSlot)).val 1))
  set stDel : DenoteState := { stPost with world := w1.installPhysicalMemory mDel, bindings := bsDel }
  have hha : ozModDelayedStmts amSlot rawField = (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++
      ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap) ++ (ozModDelCallStmts ++ ozModDelClear0 rawField) := by
    simp [ozModDelayedStmts, List.append_assoc]
  rw [hha, execStmtList_append_continue _ hpre] at hDelExec
  set st1SC := stPostSC.storeSlot amSlot (wordReplaceBitRange 160 8 (stPostSC.loadSlot amSlot) 1)
  have hWRDel : WorldRel ctx.self stDel.world (snapshotWorld { ctx with checked := true } st1SC) := by
    have hW1 : WorldRel ctx.self w1 (snapshotWorld { ctx with checked := true } st1SC) := by
      change WorldRel ctx.self (stPost.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (stPost.world.storageWords (.slot amSlot)).val 1))) _
      rw [← hS1 amSlot hamLt]
      exact worldRel_storeSlot_snapshot (ctx := { ctx with checked := true }) hwr1 hS1 hWF1 hamLt (wordReplaceBitRange_lt 160 8 (stPostSC.loadSlot amSlot) 1)
    exact worldRel_installPhysicalMemory hW1
  exact ozModSlice_delayed_call_fmp (stDel := stDel) (st1SC := st1SC) (mDel := mDel) hamLt hraw hA hG hEnv rfl
    (by simpa [show 384 + 32 * ((ctx.calldata.length + 31) / 32) + 224 + 64 * ((ctx.calldata.length + 31) / 32) = 608 + 96 * ((ctx.calldata.length + 31) / 32) by omega] using hinvDel)
    hWRDel (by simpa [stDel, w1, Verity.ContractState.installPhysicalMemory, writePhysicalSlots_frame] using hself)
    (by simpa [stDel, Verity.ContractState.installPhysicalMemory, ozVarAuth, ozModDelCallStmts] using hauthDel)
    (by simpa [stDel, ozVarPtr, ozModDelCallStmts] using hptrDel)
    (by simpa [stDel, ozVarLen2, ozModDelCallStmts] using hlenDel) hslotDel (hsender ▸ hobsDel) hlimDel hDelExec

private theorem ozModSlice_postStatic_fmp {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {amSlot gas : Nat} {rawField : String} {d1 dM : DenoteState} {cs : State} {ctx : Context} {A : Adv} {ans : Answerer}
    (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField) (hcoh : PhysicalMemory.Coherent d1.world)
    (hinv : MemAllocInv d1.world.byteMemory 128) (hA : d1.byteCallAdversary = some A) (hG : d1.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hwr0 : WorldRel ctx.self d1.world (snapshotWorld ctx cs))
    (hcd : CalldataAgrees d1.world ctx) (hsel : d1.selector = d1.world.selector) (hE : EnvAgrees d1.world ctx) (hErrEq : d1.errors = errs)
    (hUnauthModel : errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) (hlen4 : 4 ≤ ctx.calldata.length)
    (hsl : execStmtList oracle fields d1 (ozModSlice amSlot rawField) = .continue dM) :
    ∃ stPost stPostSC, execStmtList oracle fields stPost (ozModBranchStmts amSlot rawField) = .continue dM ∧
      stPost.byteCallAdversary = some A ∧ stPost.byteCallGas = some gas ∧ stPost.errors = errs ∧
      PhysicalMemory.Coherent stPost.world ∧ MemAllocInv stPost.world.byteMemory (384 + 32 * ((ctx.calldata.length + 31) / 32)) ∧
      BytesObs stPost.world.byteMemory 128 ctx.calldata ∧ lookupValue stPost.bindings "data" = 128 ∧
      lookupValue stPost.bindings ozVarLen = ctx.calldata.length ∧ lookupValue stPost.bindings "raw_slot" = amSlot ∧
      WorldRel ctx.self stPost.world (snapshotWorld { ctx with checked := true } stPostSC) ∧ StorageAgrees stPost.world stPostSC ∧
      StorageMap.WF stPostSC.storage ∧ stPost.world.sender.val = ctx.sender ∧ stPost.world.thisAddress.val = ctx.self := by
  set auth := laneOf (d1.world.storageWords (.slot amSlot)).val 0 20; set sel := bytesToWordBE (ctx.calldata.take 4)
  have hauthNorm : normWord auth = auth := VeritySolidCore.Core.norm_of_lt (Nat.lt_trans (laneOf_lt _ 0 20) (by decide : 2 ^ 160 < 2 ^ 256))
  set cr1 := buildCallRequest { ctx with checked := true } .staticcall (normWord auth) (canCallPayloadBytes ctx.sender ctx.self sel) 0 none
  set req1 : ByteExternalCall.Request := { kind := .staticcall, caller := d1.world.thisAddress.val, target := auth, value := 0, gas := gas, calldata := (canCallPayloadBytes d1.world.sender.val d1.world.thisAddress.val sel).map UInt8.ofNat }
  have hreq1 : ReqImage req1 (.external (snapshotWorld { ctx with checked := true } cs) (.call cr1)) :=
    ⟨rfl, by simp only [req1, cr1, buildCallRequest, hauthNorm], by simp [req1, cr1, buildCallRequest, hE.self], rfl,
     by simp [req1, cr1, buildCallRequest, hE.sender, hE.self, bytesToByteArray_data_toList]⟩
  have hacc1 : ∀ w0, w0.storageWords = d1.world.storageWords → w0.accountWorld = d1.world.accountWorld → A.accepts req1 w0 = true := fun w0 hsw haw => by
    obtain ⟨hs0, hc0⟩ := hwr0; exact (hEnv w0 (snapshotWorld { ctx with checked := true } cs) req1 cr1 ⟨fun s hs => by rw [hsw]; exact hs0 s hs, fun a ha => by rw [haw]; exact hc0 a ha⟩ hreq1).1
  obtain ⟨m2, bs5, obs, hobsEq, hmodStatic, hinv2, hobs2, hdata5, hlen5, hslot5, _, himm5, hdel5⟩ :=
    ozModel_to_staticcall (oracle := oracle) (fields := fields) d1 ctx hamLt hraw hcoh hinv hA hG hcd hsel hlen4 hRange hacc1
  set wSc0 := ((d1.world.installPhysicalMemory m2).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0
  have hEnv1 := hEnv wSc0 (snapshotWorld { ctx with checked := true } cs) req1 cr1 (worldRel_writePhysicalMemoryValue (worldRel_writePhysicalMemoryValue (worldRel_installPhysicalMemory hwr0))) hreq1
  set wPost : Verity.ContractState := { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata }
  set stPost : DenoteState := { d1 with world := wPost, bindings := bs5, byteCallAccesses := d1.byteCallAccesses ++ obs.touched }
  unfold ozModSlice at hsl; rw [execStmtList_append_continue _ hmodStatic] at hsl
  have hobsSucc : obs.success = true := by
    by_contra hf; rw [ozModel_branch_unauth stPost (by simp [stPost, himm5, Bool.eq_false_iff.mpr hf]) (by simp [stPost, hdel5, Bool.eq_false_iff.mpr hf]) (by simpa [stPost, hErrEq] using hUnauthModel)] at hsl; cases hsl
  have hs1 : (A.respond req1 wSc0).succeeded = true := by rw [hobsEq] at hobsSucc; simpa [ByteExternalCall.execute] using hobsSucc
  have hfk1 : FrameKept wSc0 obs.world := by rw [hobsEq]; simpa [ByteExternalCall.execute] using (hEnv1.2.2.2.1 hs1).2
  have hwrPost : WorldRel ctx.self wPost (ans (.external (snapshotWorld { ctx with checked := true } cs) (.call cr1))).postWorld := worldRel_copyAndReturndata (by rw [hobsEq]; simpa [ByteExternalCall.execute] using (hEnv1.2.2.2.1 hs1).1)
  have hmemGe64 : ∀ x, 64 ≤ x → wPost.byteMemory.readByte x = m2.readByte x := fun x hx => by
    change (obs.world.byteMemory.copyFrom (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length)).readByte x = _; rw [readByte_copyFrom, if_neg (by omega), hfk1.byteMemory]; exact readByte_wSc0_ge64 d1.world m2 x hx
  set resp1 := ans (.external (snapshotWorld { ctx with checked := true } cs) (.call cr1))
  set ei1 := ExternalInteraction.lowLevelCall (decodeCallResponse resp1 .staticcall (normWord auth) (canCallPayloadBytes ctx.sender ctx.self sel) 0 none)
  set stPostSC : State := ((mkRt (adoptWorld resp1.postWorld { ctx with checked := true } cs) default 0 0).recordExternalInteraction ei1).state
  exact ⟨stPost, stPostSC, hsl, hA, hG, hErrEq, fun off => coherent_install obs.world _ off, memAllocInv_of_agree_ge64 hinv2 hmemGe64,
    fun k hk => by rw [hmemGe64 (128 + k) (by omega)]; exact hobs2 k hk, hdata5, by simpa [ozVarLen, ozModDelPayloadBody, allocBlock] using hlen5, hslot5,
    worldRel_after_adopt_record (ctx := { ctx with checked := true }) hwrPost,
    fun s hs => by simpa [stPostSC, mkRt, Runtime.recordExternalInteraction, State.loadSlot] using storageAgrees_adoptWorld (ctx := { ctx with checked := true }) (cs := cs) hwrPost s hs,
    by simpa [stPostSC, mkRt, Runtime.recordExternalInteraction] using wf_adoptWorld resp1.postWorld { ctx with checked := true } cs,
    by have h1 := congrArg Verity.Core.Address.val hfk1.env.1; simpa [stPost, wPost, wSc0, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, hE.sender] using h1,
    by have h1 := congrArg Verity.Core.Address.val hfk1.env.2.1; simpa [stPost, wPost, wSc0, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, hE.self] using h1⟩

private theorem ozModBranch_delayed_step {oracle : DenoteOracle} {fields : List Field}
    {st : DenoteState} {amSlot : Nat} {rawField : String}
    (himm : lookupValue st.bindings "immediate_1" = 0)
    (hdel : lookupValue st.bindings "delay_1" &&& 4294967295 ≠ 0) :
    execStmtList oracle fields st (ozModBranchStmts amSlot rawField) =
      execStmtList oracle fields
        { st with bindings := bindValue (bindValue st.bindings ozVarB0 1) ozVarB1 1 }
        (ozModDelayedStmts amSlot rawField) := by
  unfold ozModBranchStmts
  have hnot : Denote.evalExpr oracle fields st (.logicalNot (.localVar "immediate_1")) = some 1 := by
    simp [Denote.evalExpr, himm, Denote.boolWord]
  rw [execStmtList_cons, exec_letVar hnot]; dsimp only
  set st1 : DenoteState := { st with bindings := bindValue st.bindings ozVarB0 1 }
  have hv30 : Denote.evalExpr oracle fields st1 (.localVar ozVarB0) = some 1 := by
    rw [eval_localVar, lookupValue_bindValue_eq]
  have hdl : Denote.evalExpr oracle fields st1 (.localVar "delay_1") = some (lookupValue st.bindings "delay_1") := by
    rw [eval_localVar]; simp only [st1]; rw [lookupValue_bindValue_ne _ _ (by decide)]
  have hand : Denote.evalExpr oracle fields st1 (.bitAnd (.localVar "delay_1") (.literal 4294967295)) =
      some (lookupValue st.bindings "delay_1" &&& 4294967295) := by
    rw [eval_bitAnd hdl (lit_small (by decide))]; congr 1
    simp only [Verity.Core.Uint256.and, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
    have hdvd : 2 ^ 32 ∣ 2 ^ 256 := ⟨2 ^ 224, by norm_num⟩
    change ((lookupValue st.bindings "delay_1" % 2 ^ 256) &&& (4294967295 % 2 ^ 256)) % 2 ^ 256 = _
    rw [show 4294967295 % 2 ^ 256 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      ← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 32 - 1 = 4294967295 by decide]
  have hgt1 : Denote.evalExpr oracle fields st1 (.gt (.bitAnd (.localVar "delay_1") (.literal 4294967295)) (.literal 0)) = some 1 := by
    rw [eval_gt hand (lit_small (by decide))]; simp [Denote.boolWord, show 0 < lookupValue st.bindings "delay_1" &&& 4294967295 by omega]
  dsimp only [st1, ozVarB0, ozVarB1, ozModBranchStmts] at hv30 hgt1 ⊢
  rw [execStmtList_cons, exec_ite hv30, if_pos (by decide), execStmtList_cons, exec_letVar hgt1]; dsimp only
  rw [execStmtList_cons, exec_ite (by rw [eval_localVar, lookupValue_bindValue_eq]), if_pos (by decide)]
  simp only [execStmtList]; cases execStmtList oracle fields _ (ozModDelayedStmts amSlot rawField) <;> rfl

/-- **Tight post-modifier FMP bound**: any continuing `ozModSlice` run leaves `(dM.world.memory 64).val`
    at most `608 + 96 * ((ctx.calldata.length + 31) / 32)` (`384 + 32*nw` on immediate, `608 + 96*nw` on delayed). -/
theorem ozModSlice_fmp_le {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {amSlot gas : Nat} {rawField : String} {d1 dM : DenoteState} {cs : State} {ctx : Context}
    {A : Adv} {ans : Answerer}
    (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : PhysicalMemory.Coherent d1.world) (hinv : MemAllocInv d1.world.byteMemory 128)
    (hA : d1.byteCallAdversary = some A) (hG : d1.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hwr0 : WorldRel ctx.self d1.world (snapshotWorld ctx cs))
    (hcd : CalldataAgrees d1.world ctx) (hsel : d1.selector = d1.world.selector)
    (hE : EnvAgrees d1.world ctx) (hErrEq : d1.errors = errs)
    (hUnauthModel : errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hsl : execStmtList oracle fields d1 (ozModSlice amSlot rawField) = .continue dM) :
    (dM.world.memory 64).val ≤ 608 + 96 * ((ctx.calldata.length + 31) / 32) := by
  by_cases hshort : ctx.calldata.length < 4
  · rw [ozModel_short d1 ctx hamLt hraw hcoh hinv hcd hsel hshort] at hsl; cases hsl
  · obtain ⟨stPost, stPostSC, hbr, hA', hG', hErr', hcohP, hinvP, hobsP, hdP, hlP, hsP, hwrP, hSP, hWFP, hsnP, hsfP⟩ :=
      ozModSlice_postStatic_fmp hamLt hraw hcoh hinv hA hG hEnv hwr0 hcd hsel hE hErrEq hUnauthModel hRange (by omega) hsl
    by_cases himm : lookupValue stPost.bindings "immediate_1" ≠ 0
    · rw [ozModel_branch_immediate stPost himm] at hbr; cases hbr
      have hfmp := fmp_of_memAllocInvN hcohP hinvP; dsimp only; omega
    · push Not at himm
      by_cases hdel : lookupValue stPost.bindings "delay_1" &&& 4294967295 = 0
      · rw [ozModel_branch_unauth stPost himm hdel (by simpa [hErr'] using hUnauthModel)] at hbr; cases hbr
      · set stB2 : DenoteState := { stPost with bindings := bindValue (bindValue stPost.bindings ozVarB0 1) ozVarB1 1 }
        rw [ozModBranch_delayed_step himm hdel] at hbr
        exact ozModSlice_delayed_fmp (stPost := stB2) (stPostSC := stPostSC) hamLt hraw hA' hG' hEnv hcohP hinvP hobsP
          (by simp only [stB2]; rw [lookupValue_bindValue_ne _ _ (by decide), lookupValue_bindValue_ne _ _ (by decide), hdP])
          (by simp only [stB2]; rw [lookupValue_bindValue_ne _ _ (by decide), lookupValue_bindValue_ne _ _ (by decide), hlP])
          (by simp only [stB2]; rw [lookupValue_bindValue_ne _ _ (by decide), lookupValue_bindValue_ne _ _ (by decide), hsP])
          hwrP hSP hWFP hsnP hsfP hRange hbr

/-! ## The v8 `restricted` certificate & checker (`DFnCertAN`, `chkFnAN`, `chkFnANW`) -/

/-- A certificate for a `restricted` entry point whose post-modifier body is a v8 `StN`
    (with optional `headroom` reserved below `yulMemoryCallRangeLimit` for post-modifier `yulMemoryCall`s). -/
structure DFnCertAN where
  guards : List (Nat × Nat) := []
  slLen : Nat
  nMS : String
  nMD : String
  nCheck : String
  params : List LocalLink := []
  assume : DAssume := {}
  noAlias : List String := []
  headroom : Nat := 0
  body : StN
  rets : List SolType := []
  preRets : List String := []
  deriving Repr

/-- The library certificate with the same non-body fields. -/
def DFnCertAN.toAE (c : DFnCertAN) : DFnCertAE :=
  { guards := c.guards, slLen := c.slLen, nMS := c.nMS, nMD := c.nMD, nCheck := c.nCheck,
    params := c.params, assume := c.assume, noAlias := c.noAlias, body := .skip, rets := c.rets,
    preRets := c.preRets }

/-- The checker body (with `chkStN` at `M = []`, `I = []`, `cap = yulMemoryCallRangeLimit - c.headroom`). -/
def chkFnANCore (st : DStatic) (c : DFnCertAN) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue (some c.guards) true body, ozModBody? cfn.body with
  | some rest, some (cls, (nMS, nMD, nCheck), post) =>
      chkFnAEBase c.toAE cfn cls nMS nMD nCheck &&
      let cap0 := yulMemoryCallRangeLimit - c.headroom
      if c.rets.isEmpty then
        c.preRets.isEmpty && cfn.returns.isEmpty &&
        decide ((cfn.params.map (·.name)).Nodup) &&
        decide (c.slLen < rest.length) && (rest.getLast?.map MSV.isStop == some true) &&
        (declsOfM post == declsOf post) &&
        ((chkStN { st with checked := true } c.assume c.noAlias
          { locals := c.params, smallArr := c.assume.smallArraySlots } [] []
          cap0 [] (.entry []) c.body ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) == some false
      else
        match chkPreRets c.preRets rest with
        | none => false
        | some rest1 =>
            match rest1.getLast? >>= MSV.returnValues? with
            | none => false
            | some es =>
                let S0 := { namedScope (preRetLinksE c.toAE) cfn.returns with smallArr := c.assume.smallArraySlots }
                let specs := c.rets.map retSpec
                decide (c.slLen < rest1.length) && retsOKB cfn.returns c.rets &&
                decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
                cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" &&
                  b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
                c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
                c.params.all (fun l => !c.preRets.contains l.m) &&
                match chkStN { st with checked := true } c.assume c.noAlias S0 [] []
                    cap0 [] (.entry specs) c.body ((rest1.drop c.slLen).dropLast) post with
                | none => false
                | some o => !o.rv && (declsOfM post).isEmpty && (!o.ft || namedLinksB o.S cfn.returns es specs)
  | _, _ => false

/-- **The v8 `restricted` entry checker**: no small-array slot assumption, then `chkFnANCore`. -/
def chkFnAN (st : DStatic) (c : DFnCertAN) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  c.assume.smallArraySlots.isEmpty && chkFnANCore st c body cfn

/-- **The v8 `restricted` entry checker with width-checked error declarations (`errWidthsOKN`)**. -/
def chkFnANW (st : DStatic) (c : DFnCertAN) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  errWidthsOKN st.errs c.assume && chkFnAN st c body cfn

theorem midSRelEA_headroom {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias : List String}
    {S : DScope} {d1 dM : DenoteState} {rM : Runtime}
    (hR0 : SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S d1 dM rM)
    (hfmp : (dM.world.memory 64).val ≤ cap) :
    SRelEA X A gas cap noAlias [] S d1 dM rM :=
  ⟨⟨hR0.base.srel, hR0.base.wf, hR0.base.wr, hR0.base.seedCode, hR0.base.adv, hR0.base.gasEq,
    hR0.base.coh, ⟨hR0.base.fmp.1, hfmp⟩⟩, hR0.svOK, hR0.naOK, hR0.code256⟩

theorem ozModSlice_fmp_of_envAY {st : DStatic} {c : DFnCertAE} {body : List Bytes.MStmt}
    {cfn : FunctionDef} {amSlot gas headroom : Nat} {rawField nAM nAuth nCC : String}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings bs1 : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : Adv} {ans : Answerer} {decl : ErrorDecl} {dM : DenoteState}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
    (hsl : execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM) :
    (dM.world.memory 64).val ≤ yulMemoryCallRangeLimit - headroom := by
  set d1 := { initState st.errs world bindings ⟨some A, some gas⟩ imm with
    world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
  have hS1 : StorageAgrees d1.world cs := fun s hs => by
    simpa [d1, initState, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord,
      Verity.ContractState.installPhysicalMemory] using storageAgrees_begin E.hS s hs
  have hwr1 : WorldRel ctx.self d1.world (snapshotWorld ctx cs) :=
    worldRel_writePhysicalMemoryValue (worldRel_beginTransaction E.hwr)
  have hCd1 : CalldataAgrees d1.world ctx :=
    let h := calldataAgrees_beginTransaction E.hCdA; ⟨h.size, h.bytes, h.zeroPast, h.small⟩
  have hE1 : EnvAgrees d1.world ctx :=
    let h := envAgrees_beginTransaction E.hEnv; ⟨h.sender, h.value, h.self, h.checked⟩
  rw [E.hSlice] at hsl
  have hle := ozModSlice_fmp_le (errs := st.errs) (cs := cs) E.T.hamLt E.hraw (coherent_install _ _)
    (memAllocInv_init _) rfl rfl E.hCorr hwr1 hCd1 rfl hE1 rfl E.hUnauthModel E.hRange hsl
  omega

private theorem postBody_agreesE_void_cap {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S S' : DScope} {ft : Bool}
    {ms : List Bytes.MStmt} {post : CStmt} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {dM : DenoteState} {rM : Runtime}
    (hok : StmtOKAE X A gas ans keepE cap cap' noAlias [] S S' ft false (.entry []) ms post)
    (hR : SRelEA X A gas cap noAlias [] S dM dM rM)
    (hret : cfn.returns = []) (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.stop])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
  refine ⟨r, hr, ?_⟩; rw [execStmtList_append]
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    refine ⟨⟨true, [], d'.world⟩, by simp [execStmtList, execStmt, finishFrame], ?_⟩
    rw [callBodyResult_popScope3_normal hret]; exact ⟨rfl, by simp [hret]; rfl, ho.2.1.storage⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, _⟩ := ho
    cases cws with
    | nil =>
        refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
        · cases mws with | nil => simp [finishFrame, hstop, hw] | cons _ _ => simp [WordsMatch] at hm
        · simp only [List.map_nil, callBodyResult_popScope3_returned hret]; exact ⟨rfl, by simp [hret]; rfl, hsto⟩
    | cons _ _ => simp [WordsMatch] at hm
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩; rw [callBodyResult_popScope3_reverted]; exact ⟨rfl, ho, storageAgrees_begin hS0⟩

private theorem postBody_agreesE_named_cap {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S0 S' : DScope} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {ms : List Bytes.MStmt} {es : List Bytes.MExpr}
    {post : CStmt} {cfn : FunctionDef} {cs : State} {world : Verity.ContractState}
    {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hok : StmtOKAE X A gas ans keepE cap cap' noAlias [] S0 S' ft false (.entry rets) ms post)
    (hd : declsOf post = []) (hR : SRelEA X A gas cap noAlias [] S0 dM dM rM)
    (hloc : rM.locals = ozHoistLocals c id1 fr0) (hend : EndN S' ft cfn es tys rets)
    (hretNm : ∀ b ∈ cfn.returns, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
  refine ⟨r, hr, ?_⟩; rw [execStmtList_append]; rw [hd] at ho
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    obtain ⟨hft, hR', hSh⟩ := ho; obtain ⟨mws, cws, hws, hm, hn⟩ := namedLinks_sound hR' (hend.2 hft)
    have hSh' : Shape [] (ozHoistLocals c id1 fr0) rt'.locals := hloc ▸ hSh
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.returnValues es]) = _
      rw [execStmtList_singleton, exec_returnValues hws, wordNormalize_fit hend.1 hm]; simp [finishFrame]
    · change ResultAgreesE X.P (cfn.returns.map (·.ty)) _ (some (cfn.callBodyResult cs (.normal rt'.popScope.popScope.popScope)))
      rw [callBodyResult_named hend.1 hm (namedVals_popScope3 hSh' hn hretNm)]; exact ⟨rfl, encodeValues_match hend.1 hm, hR'.storage⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, _⟩ := ho
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    change ResultAgreesE X.P (cfn.returns.map (·.ty)) _ (some (cfn.callBodyResult cs (.returned rt'.popScope.popScope.popScope (cws.map Value.word))))
    rw [callBodyResult_ret hend.1 hm]; exact ⟨rfl, encodeValues_match hend.1 hm, hsto⟩
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩; rw [callBodyResult_popScope3_reverted]; exact ⟨rfl, ho, storageAgrees_begin hS0⟩

theorem directCertAN_void_sound {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest : List Bytes.MStmt} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hpreE : c.preRets = []) (hret : cfn.returns = []) (hnd : (cfn.params.map (·.name)).Nodup)
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true)
    (hdEq : declsOfM post = declsOf post)
    (hchk : ((chkStN { st with checked := true } c.assume c.noAlias
      { locals := c.params, smallArr := c.assume.smallArraySlots } [] []
      (yulMemoryCallRangeLimit - headroom) [] (.entry []) y ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hr : c.rest body = rest := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left]
  have hmod := postPrologue_modAgreesY (ls := c.params) (bs1 := bindings) E
    (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
  rw [body_splitAE hp hpreE hk hl]
  refine restricted_agrees_postE E.T.modT hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd) hAcc hFrame hmod ?_ E.hS
  intro dM rM id1 hsl hM hExt hts hloc
  have hB := chkStN_sound_AE (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE
    (fun nm hnm => hEI nm hnm) (modeOK_entry _ _) hdEq ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      A gas ans o.keepE (yulMemoryCallRangeLimit - headroom) o.cap c.noAlias []
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (c.post body) post := by
    simpa only [DFnCertAE.post, hr, hpreE, List.length_nil, List.drop_zero] using hB
  have hR0 := midSRel (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) (cb := false) hM hloc (fun l hl => (hnm l hl).1)
    (fun ht => by rw [hts]; exact hT ht) (fun h => by cases h) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  have hna : NoStorageAliasIn (fun x => c.noAlias.contains x = true) rM.locals := by
    rw [hloc]; exact noAlias_ozHoist (noAlias := c.noAlias) (rets := cfn.returns) (by simp [hret])
  have hEA := midSRelEA_headroom (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 hna) (ozModSlice_fmp_of_envAY E hRangeH hsl)
  exact postBody_agreesE_void_cap hB' hEA hret E.hS

theorem directCertAN_ret_sound {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest rest1 : List Bytes.MStmt} {es : List Bytes.MExpr} {cfn : FunctionDef} {amSlot gas : Nat}
    {rawField nAM nAuth nCC : String} {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State}
    {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl} {o : OutN}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
    (hp : chkPrologue (some c.guards) true body = some rest) (hpr : chkPreRets c.preRets rest = some rest1)
    (hl : (rest1.getLast? >>= MSV.returnValues?) = some es) (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm) (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hk : c.slLen < rest1.length) (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpreAll : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false) (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets)
    (ho : chkStN { st with checked := true } c.assume c.noAlias { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } [] []
      (yulMemoryCallRangeLimit - headroom) [] (.entry (c.rets.map retSpec)) y ((rest1.drop c.slLen).dropLast) post = some o)
    (hrv : o.rv = false) (hdM : declsOfM post = []) (hft : o.ft = true → namedLinksB o.S cfn.returns es (c.rets.map retSpec) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have hd : declsOf post = [] := declsOf_nil_of_declsOfM_nil hdM
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinksE_ok hpar E.hArgs hRets hnd hretAll hpreAll hdisjP (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true := List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (c.rest body).drop c.preRets.length = rest1 := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts]
  rw [body_splitRetAE hp hpr hk hl]
  refine restricted_agrees_postE E.T.modT hpro' hbody
    (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1) hAcc hFrame (postPrologue_modAgreesY (ls := preRetLinksE c) (bs1 := bs1) E hLks) ?_ E.hS
  intro dM rM id1 hsl hM hExt hts hloc
  have hB := chkStN_sound_AE (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE
    (fun nm hnm => hEI nm hnm) (modeOK_entry _ _) (by rw [hdM, hd]) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE
      (yulMemoryCallRangeLimit - headroom) o.cap c.noAlias []
      { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry (c.rets.map retSpec)) (c.post body) post := by
    simpa only [DFnCertAE.post, hr] using hB
  have hR0 := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) hM hloc hnmL (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩)
    (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  have hEA := midSRelEA_headroom (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist (noAlias := c.noAlias) hsr)) (ozModSlice_fmp_of_envAY E hRangeH hsl)
  exact postBody_agreesE_named_cap hB' hd hEA hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS

theorem directCertAN_ret_branch {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest : List Bytes.MStmt} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) = .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hbranch : (match chkPreRets c.preRets rest with
      | none => false
      | some rest1 => match rest1.getLast? >>= MSV.returnValues? with
        | none => false
        | some es =>
          let specs := c.rets.map retSpec
          decide (c.slLen < rest1.length) && retsOKB cfn.returns c.rets &&
          decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
          cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" && b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
          c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
          c.params.all (fun l => !c.preRets.contains l.m) &&
          match chkStN { st with checked := true } c.assume c.noAlias
            { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } [] []
            (yulMemoryCallRangeLimit - headroom) [] (.entry specs) y ((rest1.drop c.slLen).dropLast) post with
          | none => false
          | some o => !o.rv && (declsOfM post).isEmpty && (!o.ft || namedLinksB o.S cfn.returns es specs)) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
  obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
  split at hpostC; · exact absurd hpostC Bool.false_ne_true
  rename_i o ho; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpostC
  exact directCertAN_ret_sound E hRangeH hp hpr hl hbody hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd
    (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩)
    (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2
    (fun h => by rcases hpostC.2 with h' | h' <;> [exact absurd h (by simp [h']); exact h']) hT hSAe hVF hSE hEI

/-- **Soundness of the v8 `restricted` entry checker (`directCertAN_sound`).** -/
theorem directCertAN_sound {st : DStatic} {c : DFnCertAN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAN st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) → ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + c.headroom ≤ yulMemoryCallRangeLimit)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle) (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl) (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h) (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h) (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have E : EnvAY st c.toAE body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hImmL, hArgs, hCdA, hwr, hCorr, hEvA, hTxA, hCode256, hCodeA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, by omega⟩
  unfold chkFnAN at hc; rw [Bool.and_eq_true] at hc; obtain ⟨hSAb, hc⟩ := hc
  have hSAe : c.assume.smallArraySlots = [] := List.isEmpty_iff.mp hSAb
  unfold chkFnANCore at hc; split at hc; swap; cases hc; rename_i rest cls nMS nMD nCheck post hp hmodB
  simp only [Bool.and_eq_true, chkFnAEBase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun ib hib => by rw [show c.assume.imms = [] from List.isEmpty_iff.mp himm] at hib; cases hib), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨⟨hpreE, hret⟩, hnd⟩, hk⟩, hl⟩, hdEq⟩, hchk⟩ := hbranch
            exact directCertAN_void_sound E hRange hp (ozModBody?_eq hmodB) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hdEq hchk hT hSAe hVF hSE hEI
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch
             exact directCertAN_ret_branch E hRange hp (ozModBody?_eq hmodB) hcl hpar hpro hAcc hFrame hnm hConf hbranch hT hSAe hVF hSE hEI

/-- **Soundness of `chkFnANW`** (`errWidthsOKN` + `chkFnAN`). -/
theorem directCertANW_sound {st : DStatic} {c : DFnCertAN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnANW st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) → ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + c.headroom ≤ yulMemoryCallRangeLimit)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans :=
  directCertAN_sound (Bool.and_eq_true _ _ |>.mp hc).2 T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr
    hCorr hEvA hTxA hCode256 hCodeA hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange
    hK hE hErr hEv hSub hT hWK hAK hVF hSE hEI

end VscExt
