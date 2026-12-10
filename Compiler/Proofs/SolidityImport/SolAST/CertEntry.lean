import Compiler.Proofs.SolidityImport.SolAST.CertChecker

set_option autoImplicit false

/-!
# Entry alignment of imported model bodies (`CertEntry`)

Soundness of the entry clauses of `CertChecker.verifyFnCert` that let a certificate check a
body emitted by `solidity_import`:

* the call-value check may live in the model's dispatcher instead of the body
  (`FnCert.callvalueInDispatcher`); the soundness theorem then assumes `msg.value = 0`;
* the body may start with the importer's entry prologue (`FnCert.entryPrologue`):
  `mstore(64, 128)` and calldata range checks of narrow parameters. Under `paramsInRange` and the
  argument/calldata alignment every check passes and the store only writes memory, so the body
  runs exactly as `stripEntryPrologue` of it from a state with the same refinement.

`evalEntry_refines_executeBody_entryCore` packages both for `CertSound.verifyFnCert_sound`.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CertEntry

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

variable {errs : List ErrorDef}

/-- Every parameter's calldata word is below every bound that `rangeBoundOk` accepts for its
    type. -/
def CalldataParamsBounded (params : List SolParam) (selector : Nat) (calldata : List Nat) :
    Prop :=
  ∀ i p, params[i]? = some p → ∀ bound, rangeBoundOk p.ty bound = true →
    Denote.calldataloadWord selector calldata (4 + 32 * i) < bound

theorem calldataloadWord_param (selector : Nat) (calldata : List Nat) (i : Nat) :
    Denote.calldataloadWord selector calldata (4 + 32 * i) =
      calldata.getD i 0 % Compiler.Constants.evmModulus := by
  unfold Denote.calldataloadWord
  have h1 : 4 + 32 * i ≠ 0 := by omega
  have h2 : ¬ 4 + 32 * i < 4 := by omega
  have h3 : (4 + 32 * i - 4) % 32 = 0 := by omega
  have h4 : (4 + 32 * i - 4) / 32 = i := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]

theorem paramsInRange_getElem? :
    ∀ {params : List SolParam} {argWords : List Word}, paramsInRange params argWords = true →
      ∀ (i : Nat) (p : SolParam), params[i]? = some p →
        ∃ w, argWords[i]? = some w ∧ p.ty.inRange w = true
  | [], [], _, i, p, h => by simp at h
  | q :: qs, w :: ws, hR, i, p, h => by
      rw [paramsInRange_cons, Bool.and_eq_true] at hR
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst h
          exact ⟨w, rfl, hR.1⟩
      | succ j =>
          simp only [List.getElem?_cons_succ] at h ⊢
          exact paramsInRange_getElem? hR.2 j p h
  | [], _ :: _, hR, _, _, _ => by simp [paramsInRange] at hR
  | _ :: _, [], hR, _, _, _ => by simp [paramsInRange] at hR

/-- The entry hypotheses of the soundness theorem bound every parameter's calldata word. -/
theorem calldataParamsBounded_of_entry {params : List SolParam} {argWords : List Word}
    {selector : Nat} {calldata : List Nat}
    (hRange : paramsInRange params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < calldata.length),
      argWords[i].val = Denote.wordNormalize calldata[i]) :
    CalldataParamsBounded params selector calldata := by
  intro i p hp bound hB
  rw [calldataloadWord_param]
  rcases paramsInRange_getElem? hRange i p hp with ⟨w, hw, hIn⟩
  have hi : i < argWords.length := (List.getElem?_eq_some_iff.mp hw).1
  by_cases hc : i < calldata.length
  · have hEq := hArgsEq i hi hc
    have hwi : argWords[i] = w := (List.getElem?_eq_some_iff.mp hw).2
    have hGet : calldata.getD i 0 = calldata[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
    rw [hGet]
    have hNorm : Denote.wordNormalize calldata[i] =
        calldata[i] % Compiler.Constants.evmModulus := rfl
    rw [← hNorm, ← hEq, hwi]
    exact rangeBoundOk_sound hB hIn
  · have hGet : calldata.getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : calldata.length ≤ i)]
    rw [hGet, Nat.zero_mod]
    exact rangeBoundOk_pos hB

theorem wordNormalize_of_lt {n : Nat} (h : n < 2 ^ 256) : Denote.wordNormalize n = n :=
  Nat.mod_eq_of_lt h

/-- A recognised range check continues without changing the state. -/
theorem execStmt_paramRangeCheck {oracle : DenoteOracle} {fields : List Field}
    {params : List SolParam} {d : DenoteState} {s : Stmt}
    (hChk : isParamRangeCheck params s = true)
    (hCd : CalldataParamsBounded params d.selector d.world.calldata) :
    Denote.execStmt oracle fields d s = .continue d := by
  unfold isParamRangeCheck at hChk
  split at hChk
  · rename_i off bound
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hChk
    obtain ⟨⟨⟨⟨h4, hOffLt⟩, hMod⟩, hBnd⟩, hP⟩ := hChk
    split at hP
    · rename_i p hp
      have hOff : 4 + 32 * ((off - 4) / 32) = off := by omega
      have hLt := hCd _ p hp bound hP
      rw [hOff] at hLt
      have hEval : Denote.evalExpr oracle fields d
          (.lt (.calldataload (.literal off)) (.literal bound)) = some 1 := by
        simp [Denote.evalExpr, wordNormalize_of_lt hOffLt, wordNormalize_of_lt hBnd, hLt,
          Denote.boolWord]
      rw [Denote.execStmt, hEval]
      rfl
    · cases hP
  · cases hChk

theorem execStmtList_stripParamRangeChecks {oracle : DenoteOracle} {fields : List Field}
    {params : List SolParam} {d : DenoteState}
    (hCd : CalldataParamsBounded params d.selector d.world.calldata) :
    ∀ body, Denote.execStmtList oracle fields d body =
      Denote.execStmtList oracle fields d (stripParamRangeChecks params body)
  | [] => rfl
  | s :: rest => by
      unfold stripParamRangeChecks
      split
      · rename_i hChk
        rw [Denote.execStmtList, execStmt_paramRangeCheck hChk hCd]
        exact execStmtList_stripParamRangeChecks hCd rest
      · rfl

theorem isFreePointerInit_eq {s : Stmt} (h : isFreePointerInit s = true) :
    s = .mstore (.literal 64) (.literal 128) := by
  unfold isFreePointerInit at h
  split at h
  · rfl
  · cases h

/-- Running a body equals running its stripped entry prologue from a state that refines the
    same `SolState`. -/
theorem entryPrologue_reduces {oracle : DenoteOracle} {fields : List Field}
    {params : List SolParam} {localMap : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {d : DenoteState} {initialWorld : Verity.ContractState}
    {selector : Nat} {calldata : List Nat}
    (hRef : SolStateRefinesDenote localMap errors sState d initialWorld)
    (hCd : CalldataParamsBounded params selector calldata)
    (hSel : d.selector = selector) (hCdEq : d.world.calldata = calldata) (body : List Stmt) :
    ∃ d', SolStateRefinesDenote localMap errors sState d' initialWorld ∧
      Denote.execStmtList oracle fields d body =
        Denote.execStmtList oracle fields d' (stripEntryPrologue params body) := by
  subst hSel hCdEq
  cases body with
  | nil => exact ⟨d, hRef, rfl⟩
  | cons s rest =>
      simp only [stripEntryPrologue]
      by_cases hFmp : isFreePointerInit s = true
      · rw [if_pos hFmp, isFreePointerInit_eq hFmp]
        have hM := mstore_preserves_refines (oracle := oracle) (fields := fields) hRef
          (offExpr := .literal 64) (valExpr := .literal 128) (off := 64) (val := 128) rfl rfl
        refine ⟨_, hM.2, ?_⟩
        rw [Denote.execStmtList, hM.1]
        exact execStmtList_stripParamRangeChecks (d := { d with
          world := d.world.writePhysicalMemoryValue 64 128 }) hCd rest
      · rw [if_neg hFmp]
        exact ⟨d, hRef, execStmtList_stripParamRangeChecks hCd (s :: rest)⟩

theorem beginTransaction_calldata (world : Verity.ContractState) :
    (beginTransaction world).calldata = world.calldata := rfl

/-- `entryCoreBody` splits into a call-value alignment and an optional prologue strip. -/
theorem entryCoreBody_aligned {fc : FnCert} {fn : SolFunction} {fnSpec : FunctionSpec}
    {world : Verity.ContractState} {coreBody : List Stmt}
    (hCore : entryCoreBody fc fn fnSpec = some coreBody)
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0) :
    ∃ bodyAfterGuard, NonpayableAligned fn world fnSpec.body bodyAfterGuard ∧
      coreBody = (if fc.entryPrologue then stripEntryPrologue fn.params bodyAfterGuard
        else bodyAfterGuard) := by
  unfold entryCoreBody at hCore
  rcases Option.map_eq_some_iff.mp hCore with ⟨body, hAG, hEq⟩
  refine ⟨body, ?_, hEq.symm⟩
  cases hNG : fc.hasNonpayableGuard <;> cases hPay : fn.isPayable <;>
    simp only [hNG, hPay, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
      reduceCtorEq] at hAG
  · split at hAG
    · rename_i hDisp
      cases hAG
      simp only [Bool.and_eq_true] at hDisp
      exact NonpayableAligned.passOrPayable _ (Or.inr (hCallvalue hDisp.1))
    · cases hAG
  · cases hAG
    exact NonpayableAligned.passOrPayable _ (Or.inl hPay)
  · cases hB : fnSpec.body with
    | nil => rw [hB] at hAG; cases hAG
    | cons g rest =>
        rw [hB] at hAG
        dsimp only at hAG
        split at hAG
        · rename_i hG
          cases hAG
          rw [stmtEq_eq g hG]
          exact NonpayableAligned.guardedBody body hPay
        · cases hAG

/-- `evalEntry_refines_executeBody_of_scalar_decodedCall` for the body that `entryCoreBody`
    leaves, with a body refinement that holds from every state refining the entry state. -/
theorem evalEntry_refines_executeBody_entryCore
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {fc : FnCert} {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {coreBody : List Stmt} {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {localMapEnd : LocalMap}
    (hInit : InitialWorldAligned sState world immutables)
    (hScalar : ∀ param ∈ fnSpec.bindingParams, DynamicAbi.ScalarHeadParamType param.ty)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hReturnsUnnamed : ∀ r ∈ fn.returns, r.name.isEmpty = true)
    (hCore : entryCoreBody fc fn fnSpec = some coreBody)
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0)
    (hRange : paramsInRange fn.params argWords = true)
    (hParamLen : fnSpec.bindingParams.length = fn.params.length)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hVerNoDup : ∀ i (hi : i < fnSpec.bindingParams.length) j (hj : j < i),
      fnSpec.bindingParams[j].name ≠ fnSpec.bindingParams[i].name)
    (hSolNoDup : ∀ i (hi : i < fn.params.length),
      fn.params[i].name.isEmpty = false →
      ∀ j (hj : j < i), fn.params[j].name.isEmpty = false →
        fn.params[j].name ≠ fn.params[i].name)
    (hPrep : prepareModifiedBody c fn.modifiers fn.body = some (outerStmts, innerBody?))
    (hBody : ∀ dState : DenoteState,
      (world.msgValue.val = 0 ∨ fn.isPayable = true) →
      SolStateRefinesDenote
        (paramsLocalMap LocalMap.empty fn.params (fnSpec.bindingParams.map (·.name)))
        errs
        { exec := bindParams (initNamedReturns { sState.exec with locals := fun _ => none }
            fn.returns) fn.params argWords
          txEnv := sState.txEnv, inUnchecked := false }
        dState (beginTransaction world) →
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapEnd errs
        (beginTransaction world)
        (normalizeEntryOutcome fn (evalStmtList fuel c oracle assumed innerBody?
          { exec := bindParams (initNamedReturns { sState.exec with locals := fun _ => none }
              fn.returns) fn.params argWords
            txEnv := sState.txEnv, inUnchecked := false } outerStmts))
        (Denote.execStmtList oracle fields dState coreBody)) :
    ∃ frameRes,
      executeBody oracle fields world bindings fnSpec.body errs byteCalls immutables =
        .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fuel c oracle assumed fn argWords sState)
        frameRes := by
  rcases entryCoreBody_aligned hCore hCallvalue with ⟨bodyAfterGuard, hNonpayable, hEq⟩
  refine evalEntry_refines_executeBody_of_scalar_decodedCall (localMapEnd := localMapEnd) hInit hScalar hDecoded
    hReturnsUnnamed hNonpayable hRange hParamLen hArgsEq hVerNoDup hSolNoDup hPrep
    (fun hPay hEntryRef => ?_)
  cases hPro : fc.entryPrologue with
  | false =>
      rw [hPro] at hEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hEq
      subst hEq
      exact hBody _ hPay hEntryRef
  | true =>
      rw [hPro] at hEq
      simp only [↓reduceIte] at hEq
      subst hEq
      have hCd : CalldataParamsBounded fn.params (beginTransaction world).selector
          world.calldata :=
        calldataParamsBounded_of_entry hRange hArgsEq
      rcases entryPrologue_reduces (oracle := oracle) (fields := fields) hEntryRef hCd
          rfl (beginTransaction_calldata world) bodyAfterGuard with ⟨d', hRef', hExecEq⟩
      rw [hExecEq]
      exact hBody d' hPay hRef'

end Compiler.Proofs.SolidityImport.SolAST.CertEntry
