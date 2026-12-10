import Compiler.Proofs.SolidityImport.SolAST.CallLayer

set_option autoImplicit false

/-!
# Functions with external calls: certificate and soundness

`SegFnCert` certifies an imported function whose body contains typed external calls: the
ordinary function-level checks of `FnCert` (call value, entry prologue, parameters) and a
segmented body (`CallLayer`). Its soundness theorem has the shape of `verifyFnCert_sound`
with one more hypothesis, the environment agreement `ExtCallEnvAgrees`.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CallFn

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CallFrames
open Compiler.Proofs.SolidityImport.SolAST.ExtCall
open Compiler.Proofs.SolidityImport.SolAST.CallLayer
open Compiler.CompilationModel.PhysicalMemory (Coherent)

/-! ## Entry with the free-memory-pointer prologue -/

/-- What the parameter checks give. -/
structure SegParamFacts (fc : FnCert) (fn : SolFunction) (fnSpec : FunctionSpec) : Prop where
  len : fnSpec.bindingParams.length = fn.params.length
  scalar : ∀ p ∈ fnSpec.bindingParams, DynamicAbi.ScalarHeadParamType p.ty
  retsUnnamed : ∀ r ∈ fn.returns, r.name.isEmpty = true
  verNoDup : ∀ i (hi : i < fnSpec.bindingParams.length) j (hj : j < i),
    fnSpec.bindingParams[j].name ≠ fnSpec.bindingParams[i].name
  solNoDup : ∀ i (hi : i < fn.params.length), fn.params[i].name.isEmpty = false →
    ∀ j (hj : j < i), fn.params[j].name.isEmpty = false → fn.params[j].name ≠ fn.params[i].name
  mapEq : LocalBindings.toLocalMap fc.paramBindings =
    paramsLocalMap LocalMap.empty fn.params (fnSpec.bindingParams.map (·.name))

/-- The SolAST state of a function frame at entry (`evalEntry`). -/
def entryState (sState : SolState) (fn : SolFunction) (argWords : List Word) : SolState :=
  { exec := bindParams (initNamedReturns { sState.exec with locals := fun _ => none } fn.returns)
      fn.params argWords
    txEnv := sState.txEnv, inUnchecked := false }


/-- `evalEntry_refines_executeBody` for a body that starts with `mstore(64, 128)` and the
    parameter range checks, with a body refinement that may use what the entry state is: the
    call configuration, a coherent memory and the free-memory pointer at `128`. -/
theorem evalEntry_refines_executeBody_fmp
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {errs : List ErrorDef} {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {rest : List Stmt} {localMapEnd : LocalMap}
    {fc : FnCert} (hInit : InitialWorldAligned sState world immutables)
    (hP : SegParamFacts fc fn fnSpec) (hDecoded : DecodedCall fnSpec world bindings)
    (hNonpayable : NonpayableAligned fn world fnSpec.body (.mstore (.literal 64) (.literal 128) :: rest))
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hMods : fn.modifiers = [])
    (hBody : ∀ dState : DenoteState, (world.msgValue.val = 0 ∨ fn.isPayable = true) →
      SolStateRefinesDenote (LocalBindings.toLocalMap fc.paramBindings) errs
        (entryState sState fn argWords) dState (beginTransaction world) →
      dState.byteCallAdversary = byteCalls.adversary → dState.byteCallGas = byteCalls.gas →
      Coherent dState.world → (dState.world.memory 64).val = 128 →
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapEnd errs
        (beginTransaction world)
        (normalizeEntryOutcome fn (evalStmtList fuel c oracle assumed none
          (entryState sState fn argWords) fn.body))
        (Denote.execStmtList oracle fields dState (stripParamRangeChecks fn.params rest))) :
    ∃ frameRes,
      executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
        .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fuel c oracle assumed fn argWords sState)
        frameRes := by
  have hPrep : prepareModifiedBody c fn.modifiers fn.body = some (fn.body, none) := by
    rw [hMods]; rfl
  refine evalEntry_refines_executeBody_of_scalar_decodedCall (localMapEnd := localMapEnd) hInit
    hP.scalar hDecoded hP.retsUnnamed hNonpayable hRange hP.len hArgsEq hP.verNoDup hP.solNoDup
    hPrep (fun hPay hEntryRef => ?_)
  rw [← hP.mapEq] at hEntryRef
  have hM := mstore_preserves_refines (oracle := oracle) (fields := fields) hEntryRef
    (offExpr := .literal 64) (valExpr := .literal 128) (off := 64) (val := 128) rfl rfl
  rw [Proofs.ControlFlow.execStmtList_cons, hM.1]
  dsimp only
  have hCd : CertEntry.CalldataParamsBounded fn.params (beginTransaction world).selector world.calldata :=
    CertEntry.calldataParamsBounded_of_entry hRange hArgsEq
  rw [CertEntry.execStmtList_stripParamRangeChecks (params := fn.params) ?_ rest]
  · exact hBody _ hPay hM.2 rfl rfl (PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _)
      (by rw [PhysicalMemory.writePhysicalMemoryValue_at]; rfl)
  · exact hCd

/-! ## Exit normalisation -/

/-- A body that always exits: its outcome normalises like `evalEntry` does. -/
theorem normalize_exits {fn : SolFunction}
    {addr : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {sOut : SolOutcome}
    {dOut : Denote.StmtOutcome}
    (hRef : SolOutcomeRefinesStmtOutcome addr lm errs w0 sOut dOut)
    (hNoCont : ∀ st, sOut ≠ .cont st)
    (hRet : ∀ vals st, sOut = .ret vals st →
      vals.length = (fn.returns.map (·.ty)).length ∧
        List.zipWith SolType.clean (fn.returns.map (·.ty)) vals = vals) :
    SolOutcomeRefinesStmtOutcome addr lm errs w0 (normalizeEntryOutcome fn sOut) dOut := by
  cases sOut with
  | cont st => exact absurd rfl (hNoCont st)
  | rev bytes cp => simpa [normalizeEntryOutcome] using hRef
  | outOfFuel => exact hRef.elim
  | ret vals stEnd =>
      obtain ⟨hLenV, hZipV⟩ := hRet vals stEnd rfl
      rw [List.length_map] at hLenV
      have hBne : (vals.length != fn.returns.length) = false := bne_eq_false_iff_eq.mpr hLenV
      have hIsEmpty : (vals.isEmpty && !fn.returns.isEmpty) = false := by
        cases hE : vals.isEmpty with
        | false => rfl
        | true =>
            rw [List.isEmpty_iff] at hE; subst hE
            have hRNil : fn.returns = [] := List.eq_nil_of_length_eq_zero hLenV.symm
            simp [hRNil]
      simpa [normalizeEntryOutcome, hIsEmpty, hBne, hZipV] using hRef

/-- A void body falling through to a trailing model `stop`. -/
theorem normalize_void_stop {fn : SolFunction}
    {addr : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address} {lm : LocalMap}
    {errs : List ErrorDef} {w0 : Verity.ContractState} {oracle : DenoteOracle}
    {fields : List Field} {sOut : SolOutcome} {dState : DenoteState} {vCore : List Stmt}
    (hRetsNil : fn.returns = [])
    (hRef : SolOutcomeRefinesStmtOutcome addr lm errs w0 sOut
      (Denote.execStmtList oracle fields dState vCore))
    (hRet : ∀ vals st, sOut = .ret vals st → vals = []) :
    SolOutcomeRefinesStmtOutcome addr lm errs w0 (normalizeEntryOutcome fn sOut)
      (Denote.execStmtList oracle fields dState (vCore ++ [.stop])) := by
  rw [Proofs.ControlFlow.execStmtList_append]
  cases sOut with
  | cont stEnd =>
      obtain ⟨dEnd, hExecC, hRefEnd⟩ := hRef
      rw [hExecC]; dsimp only
      rw [Proofs.ControlFlow.execStmtList_singleton]
      have hStop : Denote.execStmt oracle fields dEnd .stop =
          .stop { dEnd with observedStop := true } := rfl
      rw [hStop]
      simp only [normalizeEntryOutcome, hRetsNil, List.map_nil, List.zipWith_nil_left]
      exact ⟨{ dEnd with observedStop := true }, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
        hRefEnd.worldMatches,
        hRefEnd.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  | ret vals stEnd =>
      have hV := hRet vals stEnd rfl
      subst hV
      simp only [normalizeEntryOutcome, hRetsNil, List.isEmpty_nil, Bool.not_true,
        Bool.and_false, ↓reduceIte, List.map_nil, List.length_nil, bne_self_eq_false,
        List.zipWith_nil_left, Bool.false_eq_true]
      obtain ⟨dEnd, hTerm, hWorld, hTx⟩ := hRef
      refine ⟨dEnd, ?_, hWorld, hTx⟩
      rcases hTerm with ⟨w, hW, hExec⟩ | ⟨hExec, hStop⟩
      · cases hW
      · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
  | rev bytes cp => rw [hRef.1]; exact ⟨rfl, hRef.2⟩
  | outOfFuel => exact hRef.elim

/-! ## The certificate -/

/-- Certificate of a function with typed external calls: the function-level fields of
    `FnCert` (its `bodyCert` is unused) and the body's segments. -/
structure SegFnCert where
  base : FnCert
  segs : List CallSeg
  deriving Repr

/-- No assumed leaves anywhere in the segments. -/
def segsNoLeaves : List CallSeg → Bool
  | [] => true
  | .plain _ _ cert :: rest => (collectAssumedTagsStmt cert).isEmpty && segsNoLeaves rest
  | .staticWord _ cc :: rest =>
      (collectAssumedTagsExprList cc.argCerts).isEmpty && segsNoLeaves rest

/-- The raw-storage carrier exists wherever a segment uses it. -/
def segsRawBool (fields : List Field) (rawField : String) : List CallSeg → Bool
  | [] => true
  | .plain _ _ cert :: rest =>
      (!certUsesRawStorageStmt cert || hasRawStorageFieldBool fields rawField) &&
        segsRawBool fields rawField rest
  | .staticWord _ cc :: rest =>
      (!certUsesRawStorageExprList cc.argCerts || hasRawStorageFieldBool fields rawField) &&
        segsRawBool fields rawField rest

theorem segsAssumedOk_of_noLeaves {assumed : AssumedSemantics} {c : SolContract}
    {errs : List ErrorDef} {oracle : DenoteOracle} {fields : List Field}
    {w0 : Verity.ContractState} :
    ∀ {segs : List CallSeg}, segsNoLeaves segs = true →
      segsAssumedOk assumed c errs oracle fields w0 segs
  | [], _ => trivial
  | .plain _ _ cert :: rest, h => by
      simp only [segsNoLeaves, Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨assumedConsistentStmt_of_empty assumed c oracle fields w0 cert h.1,
        segsAssumedOk_of_noLeaves h.2⟩
  | .staticWord _ cc :: rest, h => by
      simp only [segsNoLeaves, Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨assumedConsistentExprList_of_empty assumed c oracle fields w0 cc.argCerts h.1,
        segsAssumedOk_of_noLeaves h.2⟩

theorem segsRawOk_of_bool {fields : List Field} {rawField : String} :
    ∀ {segs : List CallSeg}, segsRawBool fields rawField segs = true →
      segsRawOk fields rawField segs
  | [], _ => trivial
  | .plain _ _ cert :: rest, h | .staticWord _ cert :: rest, h => by
      simp only [segsRawBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
      refine ⟨fun hU => ?_, segsRawOk_of_bool h.2⟩
      rcases h.1 with hF | hHas
      · rw [hU] at hF; cases hF
      · exact hasRawStorageFieldBool_sound hHas

/-- The parameter and binding checks of `verifyFnCertCore`. -/
def segParamsOk (fc : FnCert) (fn : SolFunction) (fnSpec : FunctionSpec) : Bool :=
  let vParams := fnSpec.bindingParams
  let vParamNames := vParams.map (·.name)
  vParams.length == fn.params.length &&
    vParams.all (fun p => scalarHeadParamTypeBool p.ty) &&
    listNoDupStrings vParamNames &&
    noDupNonEmptySolParams fn.params &&
    fn.returns.all (·.name.isEmpty) &&
    (fc.paramBindings == expectedParamBindings fn.params vParamNames ||
      fc.paramBindings == LocalBindings.buildParamsBindings [] fn.params vParamNames)

/-- The model body ends with `stop`. -/
def endsWithStop (vs : List Stmt) : Bool :=
  match vs.getLast? with
  | some .stop => true
  | _ => false

theorem endsWithStop_eq {vs : List Stmt} (h : endsWithStop vs = true) :
    vs = vs.dropLast ++ [.stop] := by
  unfold endsWithStop at h
  split at h
  · rename_i hL
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hL
    simp
  · cases h

/-- The segmented body check: a body that always exits, or a void body falling through to a
    trailing model `stop`. -/
def segBodyOk (fields : List Field) (c : SolContract) (errs : List ErrorDef) (fc : FnCert)
    (segs : List CallSeg) (fn : SolFunction) (core : List Stmt) : Bool :=
  stmtListReturnArityAndCleanOk (fn.returns.map (·.ty)) fn.body &&
    ((stmtListAlwaysExits fn.body &&
        (verifySegs fields c errs fc.rawStorageField fc.fuel fc.paramBindings segs fn.body
          core).isSome) ||
      (fn.returns.isEmpty && endsWithStop core &&
        (verifySegs fields c errs fc.rawStorageField fc.fuel fc.paramBindings segs fn.body
          core.dropLast).isSome))

/-- Function-level checks of a certificate with external calls. -/
def verifySegFnCertCore (c : SolContract) (model : CompilationModel) (sfc : SegFnCert)
    (fn : SolFunction) (fnSpec : FunctionSpec) : Bool :=
  let fc := sfc.base
  let fields := Denote.effectiveFields model
  fn.modifiers.isEmpty && decide (0 < fc.fuel) && segsNoLeaves sfc.segs &&
    segsRawBool fields fc.rawStorageField sfc.segs && decide (segCalls sfc.segs ≤ 2 ^ 16) &&
    segParamsOk fc fn fnSpec &&
    match entryCoreBody { fc with entryPrologue := false } fn fnSpec with
    | some (s :: rest) =>
        isFreePointerInit s &&
          segBodyOk fields c model.errors fc sfc.segs fn (stripParamRangeChecks fn.params rest)
    | _ => false

/-- `verifySegFnCertCore` on the functions named by the certificate. -/
def verifySegFnCert (c : SolContract) (model : CompilationModel) (sfc : SegFnCert) : Bool :=
  match c.findFn? sfc.base.fnName, model.functions.find? (·.name == sfc.base.fnName) with
  | some fn, some fnSpec => verifySegFnCertCore c model sfc fn fnSpec
  | _, _ => false

/-! ## Soundness -/

theorem listNoDupStrings_getElem_ne' :
    ∀ (xs : List String), listNoDupStrings xs = true →
      ∀ i (hi : i < xs.length) j (hj : j < i), xs[j] ≠ xs[i]
  | [], _, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | x :: rest, h, i, hi, j, hj => by
      simp only [listNoDupStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases i with
      | zero => exact absurd hj (Nat.not_lt_zero j)
      | succ i' =>
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              intro hEq
              have hMem : x ∈ rest := hEq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
              have hC : rest.contains x = true := List.contains_iff_mem.mpr hMem
              rw [hC] at h; cases h.1
          | succ j' =>
              simp only [List.getElem_cons_succ]
              exact listNoDupStrings_getElem_ne' rest h.2 i' (Nat.lt_of_succ_lt_succ hi) j'
                (Nat.lt_of_succ_lt_succ hj)

theorem segParamsOk_spec {fc : FnCert} {fn : SolFunction} {fnSpec : FunctionSpec}
    (h : segParamsOk fc fn fnSpec = true) : SegParamFacts fc fn fnSpec := by
  unfold segParamsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hLen, hScalarB⟩, hVerNoDupB⟩, hSolNoDupB⟩, hRetsB⟩, hBindsOr⟩ := h
  refine ⟨hLen, fun p hp => ?_, fun r hr => ?_, fun i hi j hj => ?_,
    noDupNonEmptySolParams_sound hSolNoDupB, ?_⟩
  · rw [List.all_eq_true] at hScalarB; exact scalarHeadParamTypeBool_sound p.ty (hScalarB p hp)
  · rw [List.all_eq_true] at hRetsB; exact hRetsB r hr
  · have h := listNoDupStrings_getElem_ne' (fnSpec.bindingParams.map (·.name)) hVerNoDupB i
      (by simpa using hi) j hj
    simpa using h
  · simp only [Bool.or_eq_true, beq_iff_eq] at hBindsOr
    rcases hBindsOr with hP | hP
    · rw [hP]
      exact expectedParamBindings_toLocalMap fn.params (fnSpec.bindingParams.map (·.name))
        hSolNoDupB
    · rw [hP]
      simp only [LocalBindings.toLocalMap_buildParamsBindings, LocalBindings.toLocalMap_empty]

/-- The body obligation of the entry lemma, from the segments. -/
theorem segBody_refines {fields : List Field} {c : SolContract} {errs : List ErrorDef}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas : Nat}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAgree : AdversaryAgrees assumed.ext A gas) {fc : FnCert} {segs : List CallSeg}
    {fn : SolFunction} {core : List Stmt}
    (hBody : segBodyOk fields c errs fc segs fn core = true)
    (hNoLeaves : segsNoLeaves segs = true) (hRawB : segsRawBool fields fc.rawStorageField segs = true)
    (hCalls : segCalls segs ≤ 2 ^ 16) (w0 : Verity.ContractState) :
    ∃ lmEnd : LocalMap, ∀ (entrySt : SolState) (dState : DenoteState),
      entrySt.inUnchecked = false →
      SolStateRefinesDenote (LocalBindings.toLocalMap fc.paramBindings) errs entrySt dState w0 →
      CallInv A gas 0 dState →
      SolOutcomeRefinesStmtOutcome entrySt.exec.contractAddress lmEnd errs w0
        (normalizeEntryOutcome fn (evalStmtList fc.fuel c oracle assumed none entrySt fn.body))
        (Denote.execStmtList oracle fields dState core) := by
  unfold segBodyOk at hBody
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists, List.isEmpty_iff]
    at hBody
  obtain ⟨hRetOk, hDirect | hVoid⟩ := hBody
  · obtain ⟨hEx, lmapOut, hV⟩ := hDirect
    have hS := verifySegs_sound (w0 := w0) (A := A) (gas := gas) hK hM hAgree segs
      fc.paramBindings lmapOut fn.body core 0 (by omega) (segsRawOk_of_bool hRawB)
      (segsAssumedOk_of_noLeaves hNoLeaves) hV
    refine ⟨lmapOut.toLocalMap, fun entrySt dState hIn hRef hInv => ?_⟩
    obtain ⟨r1, _, _, c1⟩ := hS entrySt dState hIn hRef hInv
    exact normalize_exits r1 (evalStmtList_alwaysExits_no_cont fc.fuel none entrySt fn.body hEx)
      (fun vals st h => c1 _ hRetOk vals st h)
  · obtain ⟨⟨hRetsNil, hStop⟩, lmapOut, hV⟩ := hVoid
    have hS := verifySegs_sound (w0 := w0) (A := A) (gas := gas) hK hM hAgree segs
      fc.paramBindings lmapOut fn.body core.dropLast 0 (by omega) (segsRawOk_of_bool hRawB)
      (segsAssumedOk_of_noLeaves hNoLeaves) hV
    refine ⟨lmapOut.toLocalMap, fun entrySt dState hIn hRef hInv => ?_⟩
    obtain ⟨r1, _, _, c1⟩ := hS entrySt dState hIn hRef hInv
    rw [endsWithStop_eq hStop]
    refine normalize_void_stop hRetsNil r1 (fun vals st h => ?_)
    have hL := (c1 _ hRetOk vals st h).1
    rw [hRetsNil] at hL
    exact List.eq_nil_of_length_eq_zero hL

/-- **Functions with external calls, soundness.** As `verifyFnCertCore_sound`, with the
    environment agreement as the one additional hypothesis. -/
theorem verifySegFnCertCore_sound
    {c : SolContract} {model : CompilationModel} {sfc : SegFnCert}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hVer : verifySegFnCertCore c model sfc fn fnSpec = true)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hEnv : ExtCallEnvAgrees assumed.ext byteCalls)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : sfc.base.callvalueInDispatcher = true → world.msgValue.val = 0) :
    ∃ frameRes,
      executeBody oracle (Denote.effectiveFields model) world bindings
        fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry sfc.base.fuel c oracle assumed fn argWords sState)
        frameRes := by
  obtain ⟨A, gas, hAdv, hGas, hAgree⟩ := hEnv
  unfold verifySegFnCertCore at hVer
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hVer
  obtain ⟨⟨⟨⟨⟨⟨hMods, _⟩, hNoLeaves⟩, hRawB⟩, hCalls⟩, hParamsB⟩, hRest⟩ := hVer
  split at hRest
  · rename_i s rest hCore
    simp only [Bool.and_eq_true] at hRest
    obtain ⟨hFmp, hBodyB⟩ := hRest
    have hS := CertEntry.isFreePointerInit_eq hFmp
    subst hS
    obtain ⟨bAG, hNP, hEq⟩ := CertEntry.entryCoreBody_aligned hCore hCallvalue
    simp only [Bool.false_eq_true, ↓reduceIte] at hEq
    subst hEq
    have hP := segParamsOk_spec hParamsB
    obtain ⟨lmEnd, hBody⟩ := segBody_refines (w0 := beginTransaction world) hK hM hAgree hBodyB
      hNoLeaves hRawB hCalls
    refine evalEntry_refines_executeBody_fmp (localMapEnd := lmEnd) hInit hP hDecoded hNP hRange
      hArgsEq hMods (fun dState _ hRef hA hG hC hPtr => ?_)
    have hInv : CallInv A gas 0 dState := ⟨hA.trans hAdv, hG.trans hGas, hC, by omega, by omega⟩
    have hR := hBody _ dState (rfl : (false : Bool) = false) hRef hInv
    rwa [entryState, bindParams_contractAddress, initNamedReturns_contractAddress] at hR
  · cases hRest

/-! ## Contract level -/

/-- A contract certificate with call-free functions (`ContractCert`) and functions with
    external calls. -/
structure ContractCertX where
  base : ContractCert
  segCerts : List SegFnCert := []
  deriving Repr

/-- The contract-level check: the ordinary certificate and every function with calls. -/
def verifySolAstCertX (c : SolContract) (model : CompilationModel) (cert : ContractCertX) :
    Bool :=
  verifySolAstCert c model cert.base && cert.segCerts.all (verifySegFnCert c model)

/-- **Soundness, contract level.** Call-free functions: exactly `verifySolAstCert_sound`.
    Functions with external calls: the same conclusion under `ExtCallEnvAgrees`. -/
theorem verifySolAstCertX_sound {c : SolContract} {model : CompilationModel}
    {cert : ContractCertX} (hVer : verifySolAstCertX c model cert = true) :
    verifySolAstCert c model cert.base = true ∧
    ∀ sfc ∈ cert.segCerts,
      ∀ {oracle : DenoteOracle} {assumed : AssumedSemantics}
        {fn : SolFunction} {fnSpec : FunctionSpec}
        {argWords : List Word} {sState : SolState}
        {world : Verity.ContractState} {bindings : Env}
        {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256},
        c.findFn? sfc.base.fnName = some fn →
        model.functions.find? (·.name == sfc.base.fnName) = some fnSpec →
        KeccakLocal oracle →
        MappingSlotConsistent oracle →
        ExtCallEnvAgrees assumed.ext byteCalls →
        InitialWorldAligned sState world immutables →
        DecodedCall fnSpec world bindings →
        paramsInRange fn.params argWords = true →
        (∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
          argWords[i].val = Denote.wordNormalize world.calldata[i]) →
        (sfc.base.callvalueInDispatcher = true → world.msgValue.val = 0) →
        ∃ frameRes,
          executeBody oracle (Denote.effectiveFields model) world bindings
            fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
          SolOutcomeRefinesFrameResult sState.exec.contractAddress
            (evalEntry sfc.base.fuel c oracle assumed fn argWords sState)
            frameRes := by
  unfold verifySolAstCertX at hVer
  simp only [Bool.and_eq_true, List.all_eq_true] at hVer
  refine ⟨hVer.1, ?_⟩
  intro sfc hMem _ _ _ _ _ _ _ _ _ _ hFn hSpec hK hM hEnv hInit hDecoded hRange hArgsEq hCv
  have hS := hVer.2 sfc hMem
  unfold verifySegFnCert at hS
  rw [hFn, hSpec] at hS
  exact verifySegFnCertCore_sound hS hK hM hEnv hInit hDecoded hRange hArgsEq hCv

/-- For a certificate without functions with calls, the new check is the old one. -/
theorem verifySolAstCertX_of_base {c : SolContract} {model : CompilationModel}
    {base : ContractCert} (h : verifySolAstCert c model base = true) :
    verifySolAstCertX c model { base } = true := by
  simp [verifySolAstCertX, h]

end Compiler.Proofs.SolidityImport.SolAST.CallFn
