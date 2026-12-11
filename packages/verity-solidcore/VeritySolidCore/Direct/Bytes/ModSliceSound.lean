import VeritySolidCore.Direct.Bytes.ModSliceBridge
import VeritySolidCore.Direct.Bytes.ModEntry

/-!
# Generic 6-branch soundness of `ozModSlice` (`ModSliceSound`)

Proves `ozModSlice_modAgrees`: for any contract with `OzFullTable` (the 6 OpenZeppelin 5
`AccessManaged` internal callees) and `RawField fields rawField`, the canonical 60-statement
model modifier slice `ozModSlice amSlot rawField` agrees with SolidCore's `_checkCanCall`
across all 6 reachable branches (`ModAgrees`), without any per-function modifier proof.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_append_continue execStmtList_cons)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
  (lookupValue_bindValue_other lookupValue_bindValue_same)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation

/-- Complete OpenZeppelin 5 `AccessManaged` callee table bundle (modifier + `_checkCanCall` callees). -/
structure OzFullTable (table : FunctionTable) (amSlot : Nat)
    (nMS nMD nCheck nAM nAuth nCC : String) where
  modT : OzModTable table nMS nMD nCheck
  amT : OzAMTable table amSlot nAM nAuth nCC
  hbodyCheck : modT.fnCheck.body = ozCheckCanCallBody nAM nAuth nCC
  hamLt : amSlot < 2 ^ 256

/-- Callee external calls do not inject Verity-level contract events on `self`. -/
def AdversaryPreservesEvents (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) : Prop :=
  ∀ req w, (A.respond req w).succeeded = true → ((A.respond req w).commit w).events = w.events

/-- Shared static-call context after `ozModel_to_staticcall` for Branches 2–6. -/
private structure PostStaticCtx (oracle : DenoteOracle) (fields : List Field) (errs : List ErrorDef)
    (P : Contract) (ans : Answerer) (table : FunctionTable) (ctx : Context) (amSlot : Nat)
    (rawField : String) (nAM nAuth nCC : String) (ls : List LocalLink)
    (d1 : DenoteState) (rt0 : Runtime) (fr0 : Frame) where
  A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey
  gas : Nat
  m2 : Memory
  bs5 : Env
  obs : ByteExternalCall.Observation Verity.ContractState Verity.StorageKey
  resp : CallResponse
  stPostSC : State
  hA : d1.byteCallAdversary = some A
  hG : d1.byteCallGas = some gas
  hEnv : EnvCorr ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hraw : RawField fields rawField
  hamT : OzAMTable table amSlot nAM nAuth nCC
  hamLt : amSlot < 2 ^ 256
  hrawAM : rt0.state.loadSlot amSlot < 2 ^ 256
  hcLt : ctx.sender < 2 ^ 160
  hselfLt : ctx.self < 2 ^ 160
  hcdNorm : ctx.calldata.map normByte = ctx.calldata
  hlen4 : 4 ≤ ctx.calldata.length
  hrtRd : rt0.returnData = []
  hmemLim : ctx.memoryAllocationLimit? = none
  hns : ctx.selfDispatch? = none
  hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit
  hE : EnvAgrees d1.world ctx
  hEv0 : d1.world.events = []
  hErrEq : d1.errors = errs
  hParams : ∀ l ∈ ls, Frame.lookup? fr0 l.c = some (l.val (lookupValue d1.bindings l.m)) ∧
    lookupValue d1.bindings l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false
  hobs_succ : obs.success = resp.success
  hobs_rd : obs.returndata.map UInt8.toNat = resp.returnData.data.toList.map UInt8.toNat
  hobs_fk : obs.success = true → FrameKept (((d1.world.installPhysicalMemory m2).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0) obs.world
  hobs_wr : obs.success = true → WorldRel ctx.self obs.world resp.postWorld
  hobs_ev : obs.success = true → obs.world.events = []
  hobs_code : obs.success = true → ∃ req W, W.accountWorld = d1.world.accountWorld ∧
    obs.world.accountWorld = ((A.respond req W).commit W).accountWorld
  hobs_fail : obs.success = false → obs.world = (((d1.world.installPhysicalMemory m2).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0)
  himm0_iff : (if obs.success then (({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 0).val else 0) = 0 ↔ (ozCanCallOutcome resp.success resp.returnData).1 = 0
  himm1_iff : (if obs.success then (({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 0).val else 0) ≠ 0 ↔ (ozCanCallOutcome resp.success resp.returnData).1 = 1
  hdel_eq : ((if obs.success then ((({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 32).val * Denote.boolWord (decide ((({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 32).val >>> 32 = 0))) % 2 ^ 256 else 0) &&& 4294967295) = (ozCanCallOutcome resp.success resp.returnData).2
  hmodStatic : execStmtList oracle fields d1 (ozModCdCopy ++ ozModAuthRead amSlot rawField ++ ozModSelStmts ++ ozModCanCallPayload ++ ozModCanCallStatic) =
    .continue { d1 with world := { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata }, bindings := bs5, byteCallAccesses := d1.byteCallAccesses ++ obs.touched }
  hinv2 : MemAllocInv m2 (384 + 32 * ((ctx.calldata.length + 31) / 32))
  hobs2 : BytesObs m2 128 ctx.calldata
  hdata5 : lookupValue bs5 "data" = 128
  hlen5 : lookupValue bs5 "_verity_slice_tmp_3" = ctx.calldata.length
  hslot5 : lookupValue bs5 "raw_slot" = amSlot
  hkeep5 : ∀ x, isOzModTemp x = false → lookupValue bs5 x = lookupValue d1.bindings x
  himm5 : lookupValue bs5 "immediate_1" = (if obs.success then (({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 0).val else 0)
  hdel5 : lookupValue bs5 "delay_1" = (if obs.success then ((({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 32).val * Denote.boolWord (decide ((({ obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata } : Verity.ContractState).memory 32).val >>> 32 = 0))) % 2 ^ 256 else 0)
  hscQ : ∀ mem nm nmb, ans (scCallQuery { ctx with checked := true } (mkRt rt0.state mem nm nmb) .staticcall (normWord (laneOf ((mkRt rt0.state mem nm nmb).state.loadSlot amSlot) 0 20)) (canCallPayloadBytes ctx.sender ctx.self (bytesToWordBE (((ctx.calldata.map normByte).take 4).map normByte)))) = resp
  hPostStEq : ∀ mem nm nmb, ozCheckPostStaticState ans { ctx with checked := true } (mkRt rt0.state mem nm nmb) amSlot ctx.sender (ctx.calldata.map normByte) = (stPostSC, resp)
  hstPostSC_eq : stPostSC = ((mkRt (adoptWorld resp.postWorld { ctx with checked := true } rt0.state) default 0 0).recordExternalInteraction (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord (laneOf (rt0.state.loadSlot amSlot) 0 20)) (canCallPayloadBytes ctx.sender ctx.self (bytesToWordBE (ctx.calldata.take 4))) 0 none))).state

/-! ## Branch 1: Short calldata (`< 4` bytes) -/

private theorem modAgrees_short {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    (amT : OzAMTable table amSlot nAM nAuth nCC) (hamLt : amSlot < 2 ^ 256)
    (hraw : RawField fields rawField) (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d1.world)
    (hinv : MemAllocInv d1.world.byteMemory 128) (hcd : CalldataAgrees d1.world ctx)
    (hsel : d1.selector = d1.world.selector) (hrawAM : rt0.state.loadSlot amSlot < 2 ^ 256)
    (hselfLt : ctx.self < 2 ^ 160) (hrtRd : rt0.returnData = []) (hshort : ctx.calldata.length < 4) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  refine Or.inl ⟨[], RevertData.empty, rt0.state,
    ozModel_short d1 ctx hamLt hraw hcoh hinv hcd hsel hshort, rfl, fun mem nm nmb => ?_⟩
  refine ⟨mem, nm, nmb, [], ?_⟩
  have hlenShort : (ctx.calldata.map normByte).length < 4 := by simpa using hshort
  rw [hrtRd]
  exact ozCheckCanCall_short (ans := ans) (ctx := { ctx with checked := true })
    (rt := mkRt rt0.state mem nm nmb) (c := ctx.sender) amT hamLt hrawAM hselfLt hlenShort

/-! ## Branch 2: Immediate authorization (`immediate = 1`) -/

private theorem fmp_of_memAllocInv {w : Verity.ContractState} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w)
    (hinv : MemAllocInv w.byteMemory fp) : (w.memory 64).val = fp := by
  have h1 := congrArg Verity.Core.Uint256.val (hcoh 64); exact h1.trans hinv.fp_word

private theorem midExtOK_immediate {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    (C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0)
    (hobsSucc : C.obs.success = true) :
    let wPost : Verity.ContractState :=
      { C.obs.world.copyPhysicalMemory (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length) with
        rawReturndata := some C.obs.returndata }
    MidExtOK ctx d1 ({ d1 with world := wPost, bindings := bindValue C.bs5 "_verity_slice_tmp_30" 0, byteCallAccesses := d1.byteCallAccesses ++ C.obs.touched } : DenoteState) C.stPostSC := by
  intro wPost
  have hfk := C.hobs_fk hobsSucc
  have hwrPost0 : WorldRel ctx.self wPost C.resp.postWorld := worldRel_copyAndReturndata (C.hobs_wr hobsSucc)
  have hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent wPost := fun off => coherent_install C.obs.world _ off
  have hmemGe64 : ∀ x, 64 ≤ x → wPost.byteMemory.readByte x = C.m2.readByte x := fun x hx => by
    change (C.obs.world.byteMemory.copyFrom (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length)).readByte x = _
    rw [readByte_copyFrom, if_neg (by omega), hfk.byteMemory]; exact readByte_wSc0_ge64 d1.world C.m2 x hx
  have hfmp : (wPost.memory 64).val = 384 + 32 * ((ctx.calldata.length + 31) / 32) :=
    fmp_of_memAllocInv hcoh (memAllocInv_of_agree_ge64 C.hinv2 hmemGe64)
  refine ⟨by rw [C.hstPostSC_eq]; exact worldRel_after_adopt_record hwrPost0,
    by rw [C.hstPostSC_eq]; simp [mkRt, Runtime.recordExternalInteraction, adoptWorld],
    rfl, rfl, hcoh, by rw [hfmp]; have := C.hRange; omega, fun A0 hA0 hCodeA hInit a => ?_⟩
  have hEqA : A0 = C.A := Option.some.inj (hA0.symm.trans C.hA); subst hEqA
  obtain ⟨req, W, hWaw, hObsAw⟩ := C.hobs_code hobsSucc
  change (C.obs.world.accountWorld a).code.length < 2 ^ 256
  rw [hObsAw]; exact hCodeA req W (fun b => by rw [hWaw]; exact hInit b) a

private theorem modAgrees_immediate {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    (C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0)
    (himm1 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 1) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  set wPost : Verity.ContractState :=
    { C.obs.world.copyPhysicalMemory (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length) with
      rawReturndata := some C.obs.returndata }
  set stPost : DenoteState := { d1 with world := wPost, bindings := C.bs5, byteCallAccesses := d1.byteCallAccesses ++ C.obs.touched }
  have hrespSucc : C.resp.success = true := by cases hs : C.resp.success <;> simp_all [ozCanCallOutcome]
  have hobsSucc : C.obs.success = true := by rw [C.hobs_succ, hrespSucc]
  have hfk := C.hobs_fk hobsSucc
  have hwrPost0 : WorldRel ctx.self wPost C.resp.postWorld := worldRel_copyAndReturndata (C.hobs_wr hobsSucc)
  have hSmid : StorageAgrees wPost C.stPostSC := by rw [C.hstPostSC_eq]; exact storageAgrees_after_adopt_record _ hwrPost0
  have hWFmid : StorageMap.WF C.stPostSC.storage := by rw [C.hstPostSC_eq]; exact wf_adoptWorld C.resp.postWorld _ rt0.state
  have hbr2 := ozModel_branch_immediate (oracle := oracle) (fields := fields) (amSlot := amSlot) (rawField := rawField)
    stPost (by rw [C.himm5]; exact C.himm1_iff.mpr himm1)
  refine Or.inr ⟨{ stPost with bindings := bindValue C.bs5 "_verity_slice_tmp_30" 0 }, C.stPostSC,
    by unfold ozModSlice; rw [execStmtList_append_continue _ C.hmodStatic, hbr2],
    ⟨hSmid, hWFmid, C.hobs_ev hobsSucc, C.hErrEq, fun l hl => ?_, ?_, ?_⟩,
    midExtOK_immediate C hobsSucc, ?_, fun mem nm nmb => ?_⟩
  · obtain ⟨hfl, hlt, hnt⟩ := C.hParams l hl
    rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hnt), C.hkeep5 l.m hnt]; exact ⟨hfl, hlt⟩
  · have h1 := congrArg Verity.Core.Address.val hfk.env.1
    simpa [stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory,
      Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.sender] using h1.symm
  · have h1 := congrArg Verity.Core.Address.val hfk.env.2.1
    simpa [stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory,
      Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.self] using h1.symm
  · simpa [stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory,
      Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord] using hfk.env.2.2.2
  · obtain ⟨mem', nm', nmb', hcc'⟩ := ozCheckCanCall_immediate (ans := ans) (table := table)
      (ctx := { ctx with checked := true }) (rt := mkRt rt0.state mem nm nmb) (cd := ctx.calldata.map normByte)
      C.hamT C.hmemLim C.hamLt C.hrawAM C.hcLt C.hselfLt (by simpa using C.hlen4) (by rw [C.hscQ mem nm nmb]; exact himm1)
    refine ⟨mem', nm', nmb', byteArrayToBytes C.resp.returnData, ?_⟩
    rw [C.hscQ mem nm nmb] at hcc'; rw [C.hrtRd]
    simpa [mkRt, C.hstPostSC_eq, Runtime.recordExternalInteraction, C.hcdNorm, List.map_take] using hcc'

/-! ## Branch 3: Unauthorized (`immediate = 0, delay = 0`) -/

private theorem modAgrees_unauth {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    (C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0)
    {decl : ErrorDecl}
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? P "AccessManagedUnauthorized" =
      some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : errs.filter (·.name == "AccessManagedUnauthorized") =
      [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (himm0 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 0)
    (hdel0 : (ozCanCallOutcome C.resp.success C.resp.returnData).2 = 0) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  set wPost : Verity.ContractState :=
    { C.obs.world.copyPhysicalMemory (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length) with
      rawReturndata := some C.obs.returndata }
  set stPost : DenoteState := { d1 with world := wPost, bindings := C.bs5, byteCallAccesses := d1.byteCallAccesses ++ C.obs.touched }
  have hbr3 := ozModel_branch_unauth (oracle := oracle) (fields := fields) (amSlot := amSlot) (rawField := rawField)
    stPost (by rw [C.himm5]; exact C.himm0_iff.mpr himm0) (by rw [C.hdel5, C.hdel_eq, hdel0]) (by rw [C.hErrEq]; exact hUnauthModel)
  have hsenderPost : stPost.world.sender.val = ctx.sender := by
    cases hs : C.obs.success with
    | true =>
      have h1 := congrArg Verity.Core.Address.val (C.hobs_fk hs).env.1
      simpa [stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory,
        Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.sender] using h1
    | false =>
      have hwf := C.hobs_fail hs
      simp [stPost, wPost, hwf, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory,
        Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.sender]
  refine Or.inl ⟨_, RevertData.custom "AccessManagedUnauthorized" [Value.word ctx.sender], C.stPostSC,
    by unfold ozModSlice; rw [execStmtList_append_continue _ C.hmodStatic, hbr3],
    by rw [hsenderPost]; simpa [RevertData.untagFixedBytes, Value.untagFixedBytes] using
      encodeRevertData_unauth hUnauthCore C.hcLt hErrSel, fun mem nm nmb => ?_⟩
  obtain ⟨mem', nm', nmb', hcc'⟩ := ozCheckCanCall_unauth (ans := ans) (table := table)
    (ctx := { ctx with checked := true }) (rt := mkRt rt0.state mem nm nmb) (cd := ctx.calldata.map normByte)
    C.hamT C.hmemLim C.hamLt C.hrawAM C.hcLt C.hselfLt (by simpa using C.hlen4) hedecl hefields
    (by rw [C.hscQ mem nm nmb]; exact himm0) (by rw [C.hscQ mem nm nmb]; exact hdel0)
  refine ⟨mem', nm', nmb', byteArrayToBytes C.resp.returnData, ?_⟩
  rw [C.hscQ mem nm nmb] at hcc'; rw [C.hrtRd]
  simpa [mkRt, C.hstPostSC_eq, Runtime.recordExternalInteraction, C.hcdNorm, List.map_take] using hcc'

/-! ## Branches 4–6: Delayed execution (`immediate = 0, 0 < delay`) -/

private theorem ozBranch_delayed_step {oracle : DenoteOracle} {fields : List Field}
    {amSlot : Nat} {rawField : String} {stPost : DenoteState} {d : Nat}
    (himm : lookupValue stPost.bindings "immediate_1" = 0)
    (hdel : lookupValue stPost.bindings "delay_1" &&& 4294967295 = d)
    (hdPos : 0 < d) (hdLt : d < 2 ^ 32) :
    execStmtList oracle fields stPost (ozModBranchStmts amSlot rawField) =
      execStmtList oracle fields
        { stPost with bindings := bindValue (bindValue stPost.bindings "_verity_slice_tmp_30" 1) "_verity_slice_tmp_31" 1 }
        (ozModDelayedStmts amSlot rawField) := by
  unfold ozModBranchStmts
  have hnot1 : evalExpr oracle fields stPost (.logicalNot (.localVar "immediate_1")) = some 1 := by
    simp [evalExpr, himm, Denote.boolWord]
  set stB1 : DenoteState := { stPost with bindings := bindValue stPost.bindings "_verity_slice_tmp_30" 1 }
  have hgt1 : evalExpr oracle fields stB1 (.gt (.bitAnd (.localVar "delay_1") (.literal 4294967295)) (.literal 0)) = some 1 := by
    have hdl : evalExpr oracle fields stB1 (.localVar "delay_1") = some (lookupValue stPost.bindings "delay_1") := by
      rw [eval_localVar]; simp only [stB1]; rw [lookupValue_bindValue_other _ _ (by decide)]
    have hand : evalExpr oracle fields stB1 (.bitAnd (.localVar "delay_1") (.literal 4294967295)) = some d := by
      rw [eval_bitAnd hdl (lit_small (by decide))]; congr 1
      simp only [Verity.Core.Uint256.and, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
      have hdvd : 2 ^ 32 ∣ 2 ^ 256 := ⟨2 ^ 224, by norm_num⟩
      change ((lookupValue stPost.bindings "delay_1" % 2 ^ 256) &&& (4294967295 % 2 ^ 256)) % 2 ^ 256 = d
      rw [show 4294967295 % 2 ^ 256 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        ← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 32 - 1 = 4294967295 by decide, hdel]
    rw [eval_gt hand (lit_small (by decide))]
    have : d < 2 ^ 256 := Nat.lt_trans hdLt (by decide)
    simp [Denote.boolWord, hdPos, Nat.mod_eq_of_lt this]
  rw [execStmtList_cons, exec_letVar hnot1]; dsimp only
  rw [execStmtList_cons, exec_ite (by rw [eval_localVar, lookupValue_bindValue_same]), if_pos (by decide)]
  rw [execStmtList_cons, exec_letVar hgt1]; dsimp only
  rw [execStmtList_cons, exec_ite (by rw [eval_localVar, lookupValue_bindValue_same]), if_pos (by decide)]
  cases execStmtList oracle fields _ (ozModDelayedStmts amSlot rawField) <;> rfl

/-- Shared delayed-execution prefix context before the `extcodesize` / `call` split. -/
private structure DelayedCtx (oracle : DenoteOracle) (fields : List Field) (errs : List ErrorDef)
    (P : Contract) (ans : Answerer) (table : FunctionTable) (ctx : Context) (amSlot : Nat)
    (rawField nAM nAuth nCC : String) (ls : List LocalLink)
    (d1 : DenoteState) (rt0 : Runtime) (fr0 : Frame)
    (C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0) where
  stDel : DenoteState
  st1SC : State
  mDel : Memory
  auth2 : Nat
  ptr : Nat
  len : Nat
  himm0 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 0
  hdelPos : 0 < (ozCanCallOutcome C.resp.success C.resp.returnData).2
  hA_del : stDel.byteCallAdversary = some C.A
  hG_del : stDel.byteCallGas = some C.gas
  hErr_del : stDel.errors = errs
  hEv_del : stDel.world.events = []
  hself_del : stDel.world.thisAddress.val = ctx.self
  hsender_del : stDel.world.sender.val = ctx.sender
  hts_del : stDel.world.blockTimestamp = d1.world.blockTimestamp
  hmDel : stDel.world.byteMemory = mDel
  hauth2Eq : auth2 = laneOf (st1SC.loadSlot amSlot) 0 20
  hst1SC_eq : st1SC = C.stPostSC.storeSlot amSlot (wordReplaceBitRange 160 8 (C.stPostSC.loadSlot amSlot) 1)
  hwrDel : WorldRel ctx.self stDel.world (snapshotWorld { ctx with checked := true } st1SC)
  hcodeLenEq : (st1SC.envAccountCode { ctx with checked := true } (laneOf (st1SC.loadSlot amSlot) 0 20)).length =
    (stDel.world.accountWorld (Verity.Core.Address.ofNat auth2)).code.length
  hauthDel : lookupValue stDel.bindings "_verity_slice_tmp_35" = auth2
  hptrDel : lookupValue stDel.bindings "_verity_slice_tmp_51" = ptr
  hlenDel : lookupValue stDel.bindings "_verity_slice_tmp_52" = len
  hslotDel : lookupValue stDel.bindings "raw_slot" = amSlot
  hkeepDel : ∀ x, isOzModTemp x = false → lookupValue stDel.bindings x = lookupValue d1.bindings x
  hobsDel : BytesObs mDel ptr (consumePayloadBytes ctx.sender ctx.calldata)
  hlenEq : (consumePayloadBytes ctx.sender ctx.calldata).length = len
  hlimDel : ptr + len ≤ yulMemoryCallRangeLimit
  hinvDel : MemAllocInv mDel (608 + 96 * ((ctx.calldata.length + 31) / 32))
  hdel_code : ∀ a, (stDel.world.accountWorld a).code = (C.obs.world.accountWorld a).code
  hdel_obsSucc : C.obs.success = true
  hmodToCall : execStmtList oracle fields d1 (ozModSlice amSlot rawField) =
    execStmtList oracle fields stDel (ozModDelCallStmts ++ ozModDelClear0 rawField)

private theorem modAgrees_delayed_noCode {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0}
    (D : DelayedCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0 C)
    (hnoCode : D.st1SC.envAccountHasCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) = false) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  have hemptyCode : (D.stDel.world.accountWorld (Verity.Core.Address.ofNat D.auth2)).code.length = 0 := by
    rw [← D.hcodeLenEq]; unfold State.envAccountHasCode at hnoCode
    cases hcl : D.st1SC.envAccountCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) with
    | nil => rfl | cons _ _ => simp [hcl] at hnoCode
  have hcallEmpty := exec_amConsumeCall_emptyCode (oracle := oracle) (fields := fields) (st := D.stDel)
    (authVar := "_verity_slice_tmp_35") (v53 := "_verity_slice_tmp_53") D.hauthDel hemptyCode
  have hcallSplit : ozModDelCallStmts =
      [.ecm (Compiler.ECM.SolidityExtCodeSize.module "_verity_slice_tmp_53") [.localVar "_verity_slice_tmp_35"],
       .ite (.eq (.localVar "_verity_slice_tmp_53") (.literal 0)) [.revertEmpty] []] ++
      [.ecm (Compiler.ECM.YulMemoryCall.module false "_verity_slice_tmp_54")
        [.localVar "_verity_slice_tmp_35", .localVar "_verity_slice_tmp_51", .localVar "_verity_slice_tmp_52", .literal 0, .literal 0],
       .ite (.eq (.localVar "_verity_slice_tmp_54") (.literal 0)) [.revertReturndata] []] := rfl
  refine Or.inl ⟨[], RevertData.empty, D.st1SC, ?_, rfl, fun mem nm nmb => ?_⟩
  · rw [D.hmodToCall, hcallSplit, List.append_assoc]; exact execStmtList_append_revert hcallEmpty
  · obtain ⟨mem', nm', nmb', hcc'⟩ := ozCheckCanCall_delayed_noCode (ans := ans) (table := table)
      (ctx := { ctx with checked := true }) (rt := mkRt rt0.state mem nm nmb) (cd := ctx.calldata.map normByte)
      C.hamT C.hmemLim C.hns C.hamLt C.hrawAM C.hcLt C.hselfLt (by simpa using C.hlen4) (by simp [C.hcdNorm])
      (by rw [C.hPostStEq mem nm nmb]; exact D.himm0) (by rw [C.hPostStEq mem nm nmb]; exact D.hdelPos)
      (by rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq]; exact hnoCode)
    refine ⟨mem', nm', nmb', byteArrayToBytes C.resp.returnData, ?_⟩
    rw [C.hPostStEq mem nm nmb] at hcc'; rw [C.hrtRd]; simpa [mkRt, D.hst1SC_eq] using hcc'

private theorem midExtOK_delayed {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0}
    (D : DelayedCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0 C)
    {req2 : ByteExternalCall.Request} {resp2 : CallResponse} {bsClear : Env} {st2SC : State}
    (hwr2 : WorldRel ctx.self ((C.A.respond req2 D.stDel.world).commit D.stDel.world) resp2.postWorld)
    (hfk2 : FrameKept D.stDel.world ((C.A.respond req2 D.stDel.world).commit D.stDel.world))
    (hst2 : st2SC = ((mkRt (adoptWorld resp2.postWorld { ctx with checked := true } D.st1SC) default 0 0).recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp2 .call (laneOf (D.st1SC.loadSlot amSlot) 0 20) (consumePayloadBytes ctx.sender (ctx.calldata.map normByte)) 0 none))).state)
    (hS2 : StorageAgrees { ((ByteExternalCall.execute C.A req2 D.stDel.world).world.copyPhysicalMemory (rawPhysicalByte (ByteExternalCall.execute C.A req2 D.stDel.world).returndata) 0 0 0) with rawReturndata := some (ByteExternalCall.execute C.A req2 D.stDel.world).returndata } st2SC)
    (hs2' : (C.A.respond req2 D.stDel.world).succeeded = true) :
    let obs2 := ByteExternalCall.execute C.A req2 D.stDel.world
    let w2Mod : Verity.ContractState := { obs2.world.copyPhysicalMemory (rawPhysicalByte obs2.returndata) 0 0 0 with rawReturndata := some obs2.returndata }
    MidExtOK ctx d1
      ({ D.stDel with bindings := bsClear, world := w2Mod.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (w2Mod.storageWords (.slot amSlot)).val 0)), byteCallAccesses := D.stDel.byteCallAccesses ++ obs2.touched } : DenoteState)
      (st2SC.storeSlot amSlot (wordReplaceBitRange 160 8 (st2SC.loadSlot amSlot) 0)) := by
  intro obs2 w2Mod
  have hwr2Mod : WorldRel ctx.self w2Mod (snapshotWorld ctx st2SC) := by
    rw [hst2]; exact worldRel_after_adopt_record (worldRel_copyAndReturndata (by simpa [obs2, ByteExternalCall.execute] using hwr2))
  have hWF2 : StorageMap.WF st2SC.storage := by rw [hst2]; exact wf_adoptWorld resp2.postWorld _ D.st1SC
  have hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent (w2Mod.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (w2Mod.storageWords (.slot amSlot)).val 0))) :=
    fun off => coherent_install obs2.world _ off
  have hmemEq : ∀ x, 64 ≤ x → (w2Mod.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (w2Mod.storageWords (.slot amSlot)).val 0))).byteMemory.readByte x = D.mDel.readByte x := fun x hx => by
    change (obs2.world.byteMemory.copyFrom (rawPhysicalByte obs2.returndata) 0 0 0).readByte x = _
    rw [readByte_copyFrom, if_neg (by omega)]; have := hfk2.byteMemory; simp [obs2, ByteExternalCall.execute, this, D.hmDel]
  have hfmp := fmp_of_memAllocInv hcoh (memAllocInv_of_agree_ge64 D.hinvDel hmemEq)
  refine ⟨by rw [← hS2 amSlot C.hamLt]; exact worldRel_storeSlot_snapshot hwr2Mod hS2 hWF2 C.hamLt (wordReplaceBitRange_lt 160 8 (st2SC.loadSlot amSlot) 0),
    by rw [hst2]; simp [State.storeSlot, mkRt, Runtime.recordExternalInteraction, adoptWorld],
    D.hA_del.trans C.hA.symm, D.hG_del.trans C.hG.symm, hcoh, by rw [hfmp]; have := C.hRange; omega, fun A0 hA0 hCodeA hInit a => ?_⟩
  have hEqA : A0 = C.A := Option.some.inj (hA0.symm.trans C.hA); subst hEqA
  obtain ⟨req1, W1, hW1aw, hObs1Aw⟩ := C.hobs_code D.hdel_obsSucc
  have hDelCode : ∀ b, (D.stDel.world.accountWorld b).code.length < 2 ^ 256 := fun b => by
    rw [D.hdel_code b, hObs1Aw]; exact hCodeA req1 W1 (fun c => by rw [hW1aw]; exact hInit c) b
  rw [writePhysicalSlots_code]; change (((C.A.respond req2 D.stDel.world).commit D.stDel.world).accountWorld a).code.length < 2 ^ 256
  exact hCodeA req2 D.stDel.world hDelCode a

private theorem modAgrees_delayed_ok {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0}
    (D : DelayedCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0 C)
    (hhasCode : D.st1SC.envAccountHasCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) = true)
    (hcodeLen : 0 < (D.stDel.world.accountWorld (Verity.Core.Address.ofNat D.auth2)).code.length)
    {req2 : ByteExternalCall.Request} {cr2 : CallRequest}
    (hreq2Def : req2 = { kind := .call, caller := D.stDel.world.thisAddress.val, target := D.auth2 % 2 ^ 160, value := 0, gas := C.gas, calldata := (List.range D.len).map fun i => UInt8.ofNat (D.stDel.world.physicalByte (D.ptr + i)).val })
    (hcr2Def : cr2 = buildCallRequest { ctx with checked := true } .call (laneOf (D.st1SC.loadSlot amSlot) 0 20)
      (consumePayloadBytes ctx.sender (ctx.calldata.map normByte)) 0 none)
    (hEnv2 : let r := C.A.respond req2 D.stDel.world; let a := ans (.external (snapshotWorld { ctx with checked := true } D.st1SC) (.call cr2))
      C.A.accepts req2 D.stDel.world = true ∧ r.succeeded = a.success ∧ r.returndata.map UInt8.toNat = a.returnData.data.toList.map UInt8.toNat ∧
      (r.succeeded = true → WorldRel ctx.self (r.commit D.stDel.world) a.postWorld ∧ FrameKept D.stDel.world (r.commit D.stDel.world)) ∧
      (r.succeeded = false → a.postWorld = snapshotWorld { ctx with checked := true } D.st1SC))
    (hsucc2 : (ans (.external (snapshotWorld { ctx with checked := true } D.st1SC) (.call cr2))).success = true) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  set resp2 := ans (.external (snapshotWorld { ctx with checked := true } D.st1SC) (.call cr2)); set obs2 := ByteExternalCall.execute C.A req2 D.stDel.world
  have hs2' : (C.A.respond req2 D.stDel.world).succeeded = true := by rw [hEnv2.2.1, hsucc2]
  set w2Mod : Verity.ContractState := { obs2.world.copyPhysicalMemory (rawPhysicalByte obs2.returndata) 0 0 0 with rawReturndata := some obs2.returndata }
  set stAfterCall : DenoteState := { D.stDel with world := w2Mod, bindings := bindValue (bindValue D.stDel.bindings "_verity_slice_tmp_53" (D.stDel.world.accountWorld (Verity.Core.Address.ofNat D.auth2)).code.length) "_verity_slice_tmp_54" 1, byteCallAccesses := D.stDel.byteCallAccesses ++ obs2.touched }
  have hcallOk := exec_amConsumeCall_ok (oracle := oracle) (fields := fields) (st := D.stDel) (authVar := "_verity_slice_tmp_35")
    (ptrVar := "_verity_slice_tmp_51") (lenVar := "_verity_slice_tmp_52") (v53 := "_verity_slice_tmp_53") (v54 := "_verity_slice_tmp_54")
    (req := req2) D.hA_del D.hG_del D.hauthDel D.hptrDel D.hlenDel hcodeLen (Or.inr D.hlimDel) hreq2Def hEnv2.1 (by simp [ByteExternalCall.execute, hs2']) (by decide)
  obtain ⟨bsClear, hclear, hkpClear⟩ := ozModel_delClear0 (oracle := oracle) (fields := fields) stAfterCall C.hamLt C.hraw
    (by simp only [stAfterCall]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide), D.hslotDel])
  set st2SC : State := ((mkRt (adoptWorld resp2.postWorld { ctx with checked := true } D.st1SC) default 0 0).recordExternalInteraction
    (ExternalInteraction.lowLevelCall (decodeCallResponse resp2 .call (laneOf (D.st1SC.loadSlot amSlot) 0 20) (consumePayloadBytes ctx.sender (ctx.calldata.map normByte)) 0 none))).state
  set st3SC : State := st2SC.storeSlot amSlot (wordReplaceBitRange 160 8 (st2SC.loadSlot amSlot) 0)
  have hS2 : StorageAgrees w2Mod st2SC := storageAgrees_after_adopt_record _ (worldRel_copyAndReturndata (by simpa [obs2, ByteExternalCall.execute] using (hEnv2.2.2.2.1 hs2').1))
  have hSW3 := storageAgrees_and_wf_storeSlot hS2 (wf_adoptWorld resp2.postWorld _ D.st1SC) C.hamLt (wordReplaceBitRange_lt 160 8 (st2SC.loadSlot amSlot) 0)
  have hfk2 : FrameKept D.stDel.world obs2.world := by simpa [obs2, ByteExternalCall.execute] using (hEnv2.2.2.2.1 hs2').2
  refine Or.inr ⟨{ stAfterCall with bindings := bsClear, world := w2Mod.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (w2Mod.storageWords (.slot amSlot)).val 0)) },
    st3SC, by rw [D.hmodToCall]; unfold ozModDelCallStmts; rw [execStmtList_append_continue _ hcallOk, hclear],
    ⟨by rw [(hS2 amSlot C.hamLt).symm]; exact hSW3.1, hSW3.2,
     by have he := C.hEvA req2 D.stDel.world hs2'; simpa [obs2, ByteExternalCall.execute, w2Mod, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, D.hEv_del] using he,
     D.hErr_del, fun l hl => by obtain ⟨hfl, hlt, hnt⟩ := C.hParams l hl; rw [hkpClear l.m hnt]; simp only [stAfterCall]; rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hnt), lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hnt), D.hkeepDel l.m hnt]; exact ⟨hfl, hlt⟩,
     by have h1 := congrArg Verity.Core.Address.val hfk2.env.1; simpa [w2Mod, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, D.hsender_del] using h1.symm,
     by have h1 := congrArg Verity.Core.Address.val hfk2.env.2.1; simpa [w2Mod, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, D.hself_del] using h1.symm⟩,
    midExtOK_delayed D (hEnv2.2.2.2.1 hs2').1 (hEnv2.2.2.2.1 hs2').2 rfl hS2 hs2',
    by simpa [w2Mod, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, D.hts_del] using hfk2.env.2.2.2,
    fun mem nm nmb => by
      obtain ⟨mem', nm', nmb', hcc'⟩ := ozCheckCanCall_delayed_ok (ans := ans) (table := table) (ctx := { ctx with checked := true })
        (rt := mkRt rt0.state mem nm nmb) (cd := ctx.calldata.map normByte) C.hamT C.hmemLim C.hns C.hamLt C.hrawAM C.hcLt C.hselfLt
        (by simpa using C.hlen4) (by simp [C.hcdNorm]) (by rw [C.hPostStEq mem nm nmb]; exact D.himm0) (by rw [C.hPostStEq mem nm nmb]; exact D.hdelPos)
        (by rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq]; exact hhasCode) (by rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq, ← hcr2Def]; exact hsucc2)
      refine ⟨mem', nm', nmb', byteArrayToBytes resp2.returnData, ?_⟩
      rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq, ← hcr2Def] at hcc'; rw [C.hrtRd]; simpa [mkRt, st2SC, st3SC, resp2, Runtime.recordExternalInteraction] using hcc'⟩

private theorem modAgrees_delayed_call {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0}
    (D : DelayedCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0 C)
    (hhasCode : D.st1SC.envAccountHasCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) = true) :
    ModAgrees oracle fields errs P ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  have hcodeLen : 0 < (D.stDel.world.accountWorld (Verity.Core.Address.ofNat D.auth2)).code.length := by
    rw [← D.hcodeLenEq]; unfold State.envAccountHasCode at hhasCode
    cases hcl : D.st1SC.envAccountCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) with
    | nil => simp [hcl] at hhasCode | cons _ _ => simp
  set req2 : ByteExternalCall.Request :=
    { kind := .call, caller := D.stDel.world.thisAddress.val, target := D.auth2 % 2 ^ 160, value := 0,
      gas := C.gas, calldata := (List.range D.len).map fun i => UInt8.ofNat (D.stDel.world.physicalByte (D.ptr + i)).val }
  set cr2 : CallRequest := buildCallRequest { ctx with checked := true } .call (laneOf (D.st1SC.loadSlot amSlot) 0 20)
    (consumePayloadBytes ctx.sender (ctx.calldata.map normByte)) 0 none
  have hreq2 : ReqImage req2 (.external (snapshotWorld { ctx with checked := true } D.st1SC) (.call cr2)) := by
    refine ⟨rfl, by simp only [req2, cr2, buildCallRequest, D.hauth2Eq, Nat.mod_eq_of_lt (laneOf_lt _ 0 20)],
      by simp only [req2, cr2, buildCallRequest, D.hself_del], rfl, ?_⟩
    simp only [req2, cr2, buildCallRequest, C.hcdNorm]
    rw [bytesToByteArray_data_toList, ← D.hlenEq]; exact (list_range_physicalByte_eq_of_bytesObs D.hmDel D.hobsDel).symm
  have hEnv2 := C.hEnv D.stDel.world (snapshotWorld { ctx with checked := true } D.st1SC) req2 cr2 D.hwrDel hreq2
  set resp2 := ans (.external (snapshotWorld { ctx with checked := true } D.st1SC) (.call cr2))
  set obs2 := ByteExternalCall.execute C.A req2 D.stDel.world
  cases hsucc2 : resp2.success with
  | true => exact modAgrees_delayed_ok D hhasCode hcodeLen rfl rfl hEnv2 hsucc2
  | false =>
    set st2SC : State := ((mkRt (adoptWorld resp2.postWorld { ctx with checked := true } D.st1SC) default 0 0).recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp2 .call (laneOf (D.st1SC.loadSlot amSlot) 0 20) (consumePayloadBytes ctx.sender (ctx.calldata.map normByte)) 0 none))).state
    have hcallRev := exec_amConsumeCall_revert (oracle := oracle) (fields := fields) (st := D.stDel)
      (authVar := "_verity_slice_tmp_35") (ptrVar := "_verity_slice_tmp_51") (lenVar := "_verity_slice_tmp_52")
      (v53 := "_verity_slice_tmp_53") (v54 := "_verity_slice_tmp_54") (req := req2)
      D.hA_del D.hG_del D.hauthDel D.hptrDel D.hlenDel hcodeLen (Or.inr D.hlimDel) rfl hEnv2.1 (by simp [ByteExternalCall.execute, hEnv2.2.1, hsucc2]) (by decide)
    refine Or.inl ⟨obs2.returndata, RevertData.fromRawBytes (byteArrayToBytes resp2.returnData), st2SC,
      by rw [D.hmodToCall]; exact execStmtList_append_revert hcallRev,
      by simp only [obs2, ByteExternalCall.execute, hEnv2.2.2.1]; exact encodeRevertData_fromRawBytes_ba P resp2.returnData, fun mem nm nmb => ?_⟩
    obtain ⟨mem', nm', nmb', hcc'⟩ := ozCheckCanCall_delayed_revert (ans := ans) (table := table)
      (ctx := { ctx with checked := true }) (rt := mkRt rt0.state mem nm nmb) (cd := ctx.calldata.map normByte)
      C.hamT C.hmemLim C.hns C.hamLt C.hrawAM C.hcLt C.hselfLt (by simpa using C.hlen4) (by simp [C.hcdNorm])
      (by rw [C.hPostStEq mem nm nmb]; exact D.himm0) (by rw [C.hPostStEq mem nm nmb]; exact D.hdelPos)
      (by rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq]; exact hhasCode) (by rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq]; exact hsucc2)
    refine ⟨mem', nm', nmb', byteArrayToBytes resp2.returnData, ?_⟩
    rw [C.hPostStEq mem nm nmb, ← D.hst1SC_eq] at hcc'; rw [C.hrtRd]
    simpa [mkRt, st2SC, resp2, cr2, Runtime.recordExternalInteraction] using hcc'

private theorem build_delayedCtx {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    (C : PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0)
    (himm0 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 0)
    (hdelPos : 0 < (ozCanCallOutcome C.resp.success C.resp.returnData).2) :
    Nonempty (DelayedCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0 C) := by
  have hrespSucc : C.resp.success = true := by cases hs : C.resp.success <;> simp_all [ozCanCallOutcome]
  have hobsSucc : C.obs.success = true := by rw [C.hobs_succ, hrespSucc]
  have hfk1 := C.hobs_fk hobsSucc
  set wPost : Verity.ContractState := { C.obs.world.copyPhysicalMemory (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length) with rawReturndata := some C.obs.returndata }
  set stPost : DenoteState := { d1 with world := wPost, bindings := C.bs5, byteCallAccesses := d1.byteCallAccesses ++ C.obs.touched }
  have hwrPost0 : WorldRel ctx.self wPost C.resp.postWorld := worldRel_copyAndReturndata (C.hobs_wr hobsSucc)
  have hwrPost : WorldRel ctx.self wPost (snapshotWorld { ctx with checked := true } C.stPostSC) := by rw [C.hstPostSC_eq]; exact worldRel_after_adopt_record hwrPost0
  have hSpost : StorageAgrees wPost C.stPostSC := by rw [C.hstPostSC_eq]; exact storageAgrees_after_adopt_record _ hwrPost0
  have hWFmid : StorageMap.WF C.stPostSC.storage := by rw [C.hstPostSC_eq]; exact wf_adoptWorld C.resp.postWorld _ rt0.state
  have hdelLt32 : (ozCanCallOutcome C.resp.success C.resp.returnData).2 < 2 ^ 32 := by simp only [ozCanCallOutcome, ozCanCallDelayWord, hrespSucc, ↓reduceIte]; split; exact Nat.mod_lt _ (by decide); decide
  set stB2 : DenoteState := { stPost with bindings := bindValue (bindValue C.bs5 "_verity_slice_tmp_30" 1) "_verity_slice_tmp_31" 1 }
  have hBranchStep := ozBranch_delayed_step (oracle := oracle) (fields := fields) (amSlot := amSlot) (rawField := rawField) (stPost := stPost) (by rw [C.himm5]; exact C.himm0_iff.mpr himm0) (by rw [C.hdel5, C.hdel_eq]) hdelPos hdelLt32
  have hmemGe64 : ∀ x, 64 ≤ x → wPost.byteMemory.readByte x = C.m2.readByte x := fun x hx => by
    change (C.obs.world.byteMemory.copyFrom (rawPhysicalByte C.obs.returndata) 0 0 (min 64 C.obs.returndata.length)).readByte x = _
    rw [readByte_copyFrom, if_neg (by omega), hfk1.byteMemory]; exact readByte_wSc0_ge64 d1.world C.m2 x hx
  have hsenderB2 : stB2.world.sender.val = ctx.sender := by
    have h1 := congrArg Verity.Core.Address.val hfk1.env.1; simpa [stB2, stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.sender] using h1
  have hselfB2 : stB2.world.thisAddress.val = ctx.self := by
    have h1 := congrArg Verity.Core.Address.val hfk1.env.2.1; simpa [stB2, stPost, wPost, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.installPhysicalMemory, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, C.hE.self] using h1
  obtain ⟨bsDel, mDel, hdelPre, hauthDel, hptrDel, hlenDel, hslotDel, hkpDel, hobsDel, hlimDel, hinvDel⟩ :=
    ozModel_delayedPrefix (oracle := oracle) (fields := fields) stB2 ctx (fp := 384 + 32 * ((ctx.calldata.length + 31) / 32)) C.hamLt C.hraw (fun off => coherent_install C.obs.world _ off) (memAllocInv_of_agree_ge64 C.hinv2 hmemGe64) (bytesObs_of_agree_ge64 C.hobs2 (by decide) hmemGe64)
      (by simp only [stB2]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide), C.hdata5])
      (by simp only [stB2]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide), C.hlen5])
      (by simp only [stB2]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide), C.hslot5]) (by omega) (by have := C.hRange; omega)
  set w1 := stB2.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (stB2.world.storageWords (.slot amSlot)).val 1))
  set st1SC := C.stPostSC.storeSlot amSlot (wordReplaceBitRange 160 8 (C.stPostSC.loadSlot amSlot) 1)
  have hw1Eq : (stB2.world.storageWords (.slot amSlot)).val = C.stPostSC.loadSlot amSlot := (hSpost amSlot C.hamLt).symm
  have hSW1 := storageAgrees_and_wf_storeSlot hSpost hWFmid C.hamLt (wordReplaceBitRange_lt 160 8 (C.stPostSC.loadSlot amSlot) 1)
  have hS1 : StorageAgrees w1 st1SC := by change StorageAgrees (stB2.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (stB2.world.storageWords (.slot amSlot)).val 1))) st1SC; rw [hw1Eq]; exact hSW1.1
  have hwr1 : WorldRel ctx.self w1 (snapshotWorld { ctx with checked := true } st1SC) := by change WorldRel ctx.self (stB2.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (stB2.world.storageWords (.slot amSlot)).val 1))) (snapshotWorld { ctx with checked := true } st1SC); rw [hw1Eq]; exact worldRel_storeSlot_snapshot hwrPost hSpost hWFmid C.hamLt (wordReplaceBitRange_lt 160 8 (C.stPostSC.loadSlot amSlot) 1)
  set auth2 := laneOf (w1.storageWords (.slot amSlot)).val 0 20
  have hauth2Eq : auth2 = laneOf (st1SC.loadSlot amSlot) 0 20 := by simp only [auth2, hS1 amSlot C.hamLt]
  have hcodeLenEq : (st1SC.envAccountCode { ctx with checked := true } (laneOf (st1SC.loadSlot amSlot) 0 20)).length = ((w1.installPhysicalMemory mDel).accountWorld (Verity.Core.Address.ofNat auth2)).code.length := by
    have h1 := envAccountCode_length_adoptWorld C.resp.postWorld { ctx with checked := true } rt0.state (ExternalInteraction.lowLevelCall (decodeCallResponse C.resp .staticcall (normWord (laneOf (rt0.state.loadSlot amSlot) 0 20)) (canCallPayloadBytes ctx.sender ctx.self (bytesToWordBE (ctx.calldata.take 4))) 0 none)) amSlot (wordReplaceBitRange 160 8 (C.stPostSC.loadSlot amSlot) 1) (laneOf (st1SC.loadSlot amSlot) 0 20)
    rw [← C.hstPostSC_eq] at h1; have h2 := code_length_eq_of_worldRel hwrPost0 (show auth2 < 2 ^ 160 from laneOf_lt _ 0 20)
    have h3 : ((w1.installPhysicalMemory mDel).accountWorld (Verity.Core.Address.ofNat auth2)).code = (wPost.accountWorld (Verity.Core.Address.ofNat auth2)).code := by simp only [w1, stB2, stPost, Verity.ContractState.installPhysicalMemory, writePhysicalSlots_code]
    rw [h3, ← h2, hauth2Eq]; exact h1
  have hmodToCall : execStmtList oracle fields d1 (ozModSlice amSlot rawField) = execStmtList oracle fields { stB2 with world := w1.installPhysicalMemory mDel, bindings := bsDel } (ozModDelCallStmts ++ ozModDelClear0 rawField) := by
    unfold ozModSlice; rw [execStmtList_append_continue _ C.hmodStatic, hBranchStep]; unfold ozModDelayedStmts
    have ha : ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap ++ ozModDelCallStmts ++ ozModDelClear0 rawField = (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap) ++ (ozModDelCallStmts ++ ozModDelClear0 rawField) := by simp only [List.append_assoc]
    rw [ha, execStmtList_append_continue _ hdelPre]
  exact ⟨⟨{ stB2 with world := w1.installPhysicalMemory mDel, bindings := bsDel }, st1SC, mDel, auth2, _, _, himm0, hdelPos, C.hA, C.hG, C.hErrEq, by simp only [w1, stB2, stPost, wPost, Verity.ContractState.installPhysicalMemory, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory]; exact C.hobs_ev hobsSucc, by simp only [w1, Verity.ContractState.installPhysicalMemory, writePhysicalSlots_frame]; exact hselfB2, by simp only [w1, Verity.ContractState.installPhysicalMemory, writePhysicalSlots_frame]; exact hsenderB2, by simpa [w1, stB2, stPost, wPost, Verity.ContractState.installPhysicalMemory, Verity.ContractState.writePhysicalSlots, Verity.ContractState.copyPhysicalMemory, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord] using hfk1.env.2.2.2, rfl, hauth2Eq, rfl, worldRel_installPhysicalMemory hwr1, hcodeLenEq, hauthDel, hptrDel, hlenDel, hslotDel, fun x hx => by rw [hkpDel x hx]; simp only [stB2]; rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx), lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx), C.hkeep5 x hx], by rw [hsenderB2] at hobsDel; exact hobsDel, length_consumePayloadBytes ctx.sender ctx.calldata, hlimDel, by simpa [show 384 + 32 * ((ctx.calldata.length + 31) / 32) + 224 + 64 * ((ctx.calldata.length + 31) / 32) = 608 + 96 * ((ctx.calldata.length + 31) / 32) by omega] using hinvDel, fun a => by simp only [w1, stB2, stPost, wPost, Verity.ContractState.installPhysicalMemory, writePhysicalSlots_code, Verity.ContractState.copyPhysicalMemory], hobsSucc, hmodToCall⟩⟩

/-! ## Top-level `ozModSlice_modAgrees` -/

private theorem build_postStaticCtx {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot gas : Nat}
    {rawField nAM nAuth nCC : String} {ls : List LocalLink} {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    (amT : OzAMTable table amSlot nAM nAuth nCC) (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d1.world) (hinv : MemAllocInv d1.world.byteMemory 128)
    (hA : d1.byteCallAdversary = some A) (hG : d1.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hS : StorageAgrees d1.world rt0.state) (hwr0 : WorldRel ctx.self d1.world (snapshotWorld ctx rt0.state))
    (hcd : CalldataAgrees d1.world ctx) (hsel : d1.selector = d1.world.selector)
    (hE : EnvAgrees d1.world ctx) (hEv0 : d1.world.events = []) (hErrEq : d1.errors = errs)
    (hParams : ∀ l ∈ ls, Frame.lookup? fr0 l.c = some (l.val (lookupValue d1.bindings l.m)) ∧ lookupValue d1.bindings l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none) (hrtRd : rt0.returnData = [])
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) (hlen4 : 4 ≤ ctx.calldata.length) :
    Nonempty (PostStaticCtx oracle fields errs P ans table ctx amSlot rawField nAM nAuth nCC ls d1 rt0 fr0) := by
  set auth := laneOf (d1.world.storageWords (.slot amSlot)).val 0 20; set sel := bytesToWordBE (ctx.calldata.take 4); set payload := canCallPayloadBytes ctx.sender ctx.self sel
  have hauthEq : auth = laneOf (rt0.state.loadSlot amSlot) 0 20 := by simp [auth, hS amSlot hamLt]
  have hauthNorm : normWord auth = auth := VeritySolidCore.Core.norm_of_lt (Nat.lt_trans (laneOf_lt _ 0 20) (by decide : 2 ^ 160 < 2 ^ 256))
  have hcdNorm := cd_map_normByte hcd
  set cr1 := buildCallRequest { ctx with checked := true } .staticcall (normWord auth) payload 0 none
  set req1 : ByteExternalCall.Request := { kind := .staticcall, caller := d1.world.thisAddress.val, target := auth, value := 0, gas := gas, calldata := (canCallPayloadBytes d1.world.sender.val d1.world.thisAddress.val sel).map UInt8.ofNat }
  have hreq1 : ReqImage req1 (.external (snapshotWorld { ctx with checked := true } rt0.state) (.call cr1)) :=
    ⟨rfl, by simp only [req1, cr1, buildCallRequest, hauthNorm], by simp [req1, cr1, buildCallRequest, hE.self], rfl, by simp [req1, cr1, buildCallRequest, payload, hE.sender, hE.self, bytesToByteArray_data_toList]⟩
  have hacc1 : ∀ w0, w0.storageWords = d1.world.storageWords → w0.accountWorld = d1.world.accountWorld → A.accepts req1 w0 = true := fun w0 hsw haw => by
    obtain ⟨hs0, hc0⟩ := hwr0; exact (hEnv w0 (snapshotWorld { ctx with checked := true } rt0.state) req1 cr1 ⟨fun s hs => by rw [hsw]; exact hs0 s hs, fun a ha => by rw [haw]; exact hc0 a ha⟩ hreq1).1
  obtain ⟨m2, bs5, obs, hobsEq, hmodStatic, hinv2, hobs2, hdata5, hlen5, hslot5, hkeep5, himm5, hdel5⟩ := ozModel_to_staticcall (oracle := oracle) (fields := fields) d1 ctx hamLt hraw hcoh hinv hA hG hcd hsel hlen4 hRange hacc1
  set wSc0 := ((d1.world.installPhysicalMemory m2).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0
  have hobsEq' : obs = ByteExternalCall.execute A req1 wSc0 := hobsEq
  have hEnv1 := hEnv wSc0 (snapshotWorld { ctx with checked := true } rt0.state) req1 cr1 (worldRel_writePhysicalMemoryValue (worldRel_writePhysicalMemoryValue (worldRel_installPhysicalMemory hwr0))) hreq1
  set resp := ans (.external (snapshotWorld { ctx with checked := true } rt0.state) (.call cr1))
  have hobs_succ : obs.success = resp.success := by rw [hobsEq']; simp [ByteExternalCall.execute, hEnv1.2.1]
  have hobs_rd : obs.returndata.map UInt8.toNat = resp.returnData.data.toList.map UInt8.toNat := by rw [hobsEq']; simp [ByteExternalCall.execute, hEnv1.2.2.1]
  have hobs_fk : obs.success = true → FrameKept wSc0 obs.world := fun hs => by
    have hs' : (A.respond req1 wSc0).succeeded = true := by rw [hobsEq'] at hs; simpa [ByteExternalCall.execute] using hs
    rw [hobsEq']; simpa [ByteExternalCall.execute] using (hEnv1.2.2.2.1 hs').2
  obtain ⟨himm0_iff, himm1_iff, hdel_eq⟩ := ozCanCall_decode_rel hobs_succ hobs_rd hobs_fk (fun x hx => readByte_wSc0_lt64 d1.world m2 x hx)
  have hcrEq : buildCallRequest { ctx with checked := true } .staticcall (normWord (laneOf (rt0.state.loadSlot amSlot) 0 20)) (canCallPayloadBytes ctx.sender ctx.self (bytesToWordBE (((ctx.calldata.map normByte).take 4).map normByte))) 0 none = cr1 := by simp only [cr1, payload, sel, ← hauthEq, hcdNorm, bytesToWordBE_take4_norm hcd]
  set stPostSC : State := ((mkRt (adoptWorld resp.postWorld { ctx with checked := true } rt0.state) default 0 0).recordExternalInteraction (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord (laneOf (rt0.state.loadSlot amSlot) 0 20)) (canCallPayloadBytes ctx.sender ctx.self (bytesToWordBE (ctx.calldata.take 4))) 0 none))).state
  refine ⟨⟨A, gas, m2, bs5, obs, resp, stPostSC, hA, hG, hEnv, hEvA, hraw, amT, hamLt, world_loadSlot_lt hS hamLt, by rw [hE.sender]; exact d1.world.sender.isLt, by rw [hE.self]; exact d1.world.thisAddress.isLt, hcdNorm, hlen4, hrtRd, hmemLim, hns, hRange, hE, hEv0, hErrEq, hParams, hobs_succ, hobs_rd, hobs_fk,
    fun hs => by have hs' : (A.respond req1 wSc0).succeeded = true := (by rw [hobsEq'] at hs; simpa [ByteExternalCall.execute] using hs); rw [hobsEq']; simpa [ByteExternalCall.execute] using (hEnv1.2.2.2.1 hs').1,
    fun hs => by have hs' : (A.respond req1 wSc0).succeeded = true := (by rw [hobsEq'] at hs; simpa [ByteExternalCall.execute] using hs); rw [hobsEq']; simpa [ByteExternalCall.execute, wSc0, Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, hEv0] using hEvA req1 wSc0 hs',
    fun _ => ⟨req1, wSc0, rfl, by rw [hobsEq']; rfl⟩,
    fun hs => by rw [hobsEq'] at hs ⊢; simp only [ByteExternalCall.execute, ByteExternalCall.Response.commit] at hs ⊢; cases hr : A.respond req1 wSc0 <;> simp [ByteExternalCall.Response.succeeded, hr] at hs ⊢ <;> rfl,
    himm0_iff, himm1_iff, hdel_eq, hmodStatic, hinv2, hobs2, hdata5, hlen5, hslot5, hkeep5, himm5, hdel5,
    fun mem nm nmb => by unfold scCallQuery; dsimp only [mkRt]; rw [hcrEq],
    fun mem nm nmb => by unfold ozCheckPostStaticState; dsimp only [mkRt]; rw [hcrEq]; simp only [stPostSC, resp, mkRt, Runtime.recordExternalInteraction, hcdNorm, bytesToWordBE_take4_norm hcd], rfl⟩⟩

/-- **Generic 6-branch modifier soundness (`ozModSlice_modAgrees`).** -/
theorem ozModSlice_modAgrees {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ans : Answerer} {table : FunctionTable} {ctx : Context} {amSlot gas : Nat}
    {rawField nMS nMD nCheck nAM nAuth nCC : String} {ls : List LocalLink}
    {d1 : DenoteState} {rt0 : Runtime} {fr0 : Frame}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {decl : ErrorDecl}
    (T : OzFullTable table amSlot nMS nMD nCheck nAM nAuth nCC)
    (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d1.world)
    (hinv : MemAllocInv d1.world.byteMemory 128)
    (hA : d1.byteCallAdversary = some A) (hG : d1.byteCallGas = some gas)
    (hEnv : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hS : StorageAgrees d1.world rt0.state)
    (hwr0 : WorldRel ctx.self d1.world (snapshotWorld ctx rt0.state))
    (hcd : CalldataAgrees d1.world ctx) (hsel : d1.selector = d1.world.selector)
    (hE : EnvAgrees d1.world ctx) (hEv0 : d1.world.events = []) (hErrEq : d1.errors = errs)
    (hParams : ∀ l ∈ ls, Frame.lookup? fr0 l.c = some (l.val (lookupValue d1.bindings l.m)) ∧
      lookupValue d1.bindings l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? P "AccessManagedUnauthorized" =
      some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : errs.filter (·.name == "AccessManagedUnauthorized") =
      [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hrtRd : rt0.returnData = [])
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    ModAgrees oracle fields errs P ans table ctx T.modT.fnCheck.body
      (ozModSlice amSlot rawField) ls d1 rt0 fr0 := by
  rw [T.hbodyCheck]
  by_cases hshort : ctx.calldata.length < 4
  · exact modAgrees_short T.amT T.hamLt hraw hcoh hinv hcd hsel (world_loadSlot_lt hS T.hamLt)
      (by rw [hE.self]; exact d1.world.thisAddress.isLt) hrtRd hshort
  · obtain ⟨C⟩ := build_postStaticCtx (oracle := oracle) (fields := fields) (errs := errs) (P := P)
      T.amT T.hamLt hraw hcoh hinv hA hG hEnv hEvA hS hwr0 hcd hsel hE hEv0 hErrEq hParams hmemLim hns hrtRd hRange (by omega)
    by_cases himm1 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 1
    · exact modAgrees_immediate C himm1
    · have himm0 : (ozCanCallOutcome C.resp.success C.resp.returnData).1 = 0 := by
        unfold ozCanCallOutcome ozCanCallImmWord at himm1 ⊢; split at himm1 <;> simp_all
      by_cases hdel0 : (ozCanCallOutcome C.resp.success C.resp.returnData).2 = 0
      · exact modAgrees_unauth C hedecl hefields hUnauthCore hUnauthModel hErrSel himm0 hdel0
      · obtain ⟨D⟩ := build_delayedCtx C himm0 (by omega)
        cases hhas : D.st1SC.envAccountHasCode { ctx with checked := true } (laneOf (D.st1SC.loadSlot amSlot) 0 20) with
        | false => exact modAgrees_delayed_noCode D hhas
        | true => exact modAgrees_delayed_call D hhas

end VeritySolidCore.Direct.Bytes
