import Compiler.Proofs.SolidityImport.SolAST.ExtCall

set_option autoImplicit false

/-!
# Bodies with external calls: the segment layer

A body containing typed external calls is certified as a list of segments: call-free segments
checked by the ordinary certificate checker (`verifyStmtCertWithFields`, whose model part must
stay in the `plainSafe` fragment), and call segments checked by `checkStaticWordCall`. The
layer threads, besides the state relation, the call-boundary invariant `CallInv` (the model's
byte-call configuration, a coherent memory, and the free-memory pointer bound with the number
of calls made so far), which the call rule needs and the ordinary judgements do not carry.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.CallLayer

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote (DenoteOracle DenoteState)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.CallFrames
open Compiler.Proofs.SolidityImport.SolAST.ExtCall

/-- A segment of a body with external calls. -/
inductive CallSeg where
  /-- `nSol` SolAST statements against `nModel` model statements, by the ordinary checker. -/
  | plain (nSol nModel : Nat) (cert : StmtCert)
  /-- One `SolStmt.extCall` (one-word `view` call) against `nModel` model statements. -/
  | staticWord (nModel : Nat) (cc : StaticCallCert)
  deriving Repr

/-- Number of call segments. -/
def segCalls : List CallSeg → Nat
  | [] => 0
  | .plain .. :: rest => segCalls rest
  | .staticWord .. :: rest => segCalls rest + 1

/-- Assumed-leaf obligations of the plain segments (none for leaf-free certificates). -/
def segsAssumedOk (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle) (fields : List Field) (w0 : Verity.ContractState) :
    List CallSeg → Prop
  | [] => True
  | .plain _ _ cert :: rest =>
      AssumedConsistentStmt assumed c errs oracle fields w0 cert ∧
        segsAssumedOk assumed c errs oracle fields w0 rest
  | .staticWord _ cc :: rest =>
      AssumedConsistentExprList assumed c errs oracle fields w0 cc.argCerts ∧
        segsAssumedOk assumed c errs oracle fields w0 rest

/-- Raw-storage obligations of the segments. -/
def segsRawOk (fields : List Field) (rawField : String) : List CallSeg → Prop
  | [] => True
  | .plain _ _ cert :: rest =>
      (certUsesRawStorageStmt cert = true → HasRawStorageField fields rawField) ∧
        segsRawOk fields rawField rest
  | .staticWord _ cc :: rest =>
      (certUsesRawStorageExprList cc.argCerts = true → HasRawStorageField fields rawField) ∧
        segsRawOk fields rawField rest

/-- Check a segmented body (top level: checked arithmetic, no modifier placeholder). -/
def verifySegs (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (rawField : String) (fuel : Nat) :
    LocalBindings → List CallSeg → List SolStmt → List Stmt → Option LocalBindings
  | lmap, [], [], [] => some lmap
  | lmap, .plain nS nM cert :: rest, ss, vs =>
      if plainSafeList (vs.take nM) then
        match verifyStmtCertWithFields fields c errs rawField false none lmap fuel (ss.take nS)
            (vs.take nM) cert with
        | some lmap' => verifySegs fields c errs rawField fuel lmap' rest (ss.drop nS) (vs.drop nM)
        | none => none
      else none
  | lmap, .staticWord nM cc :: rest, s :: ss, vs =>
      match checkStaticWordCall fields c errs rawField false lmap fuel s (vs.take nM) cc with
      | some lmap' => verifySegs fields c errs rawField fuel lmap' rest ss (vs.drop nM)
      | none => none
  | _, _, _, _ => none

/-- What a segment (or a run of segments) guarantees. -/
def SegOk (addr : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address)
    (lmapOut : LocalMap) (errs : List ErrorDef) (w0 : Verity.ContractState)
    (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) (gas k' : Nat)
    (sState : SolState) (ss : List SolStmt) (sOut : SolOutcome) (dOut : Denote.StmtOutcome) :
    Prop :=
  SolOutcomeRefinesStmtOutcome addr lmapOut errs w0 sOut dOut ∧
    SolOutcomePreservesMeta sState sOut ∧
    (∀ d', dOut = .continue d' → CallInv A gas k' d') ∧
    (∀ retTys, stmtListReturnArityAndCleanOk retTys ss = true →
      ∀ vals st, sOut = .ret vals st →
        vals.length = retTys.length ∧ List.zipWith SolType.clean retTys vals = vals)

/-- The judgement of a run of segments, from call count `k`. -/
def SegsSound (fields : List Field) (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) (gas : Nat)
    (lmapIn lmapOut : LocalMap) (fuel : Nat) (w0 : Verity.ContractState) (k k' : Nat)
    (ss : List SolStmt) (vs : List Stmt) : Prop :=
  ∀ sState dState, sState.inUnchecked = false →
    SolStateRefinesDenote lmapIn errs sState dState w0 → CallInv A gas k dState →
    SegOk sState.exec.contractAddress lmapOut errs w0 A gas k' sState ss
      (evalStmtList fuel c oracle assumed none sState ss)
      (Denote.execStmtList oracle fields dState vs)

/-! ## Segment soundness -/

section Sound

variable {fields : List Field} {c : SolContract} {errs : List ErrorDef} {oracle : DenoteOracle}
  {assumed : AssumedSemantics} {rawField : String} {w0 : Verity.ContractState}
  {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {gas : Nat} {fuel : Nat}

theorem segsSound_nil (lm : LocalMap) (k : Nat) :
    SegsSound fields c errs oracle assumed A gas lm lm fuel w0 k k [] [] := by
  intro sState dState _ hRef hInv
  rw [evalStmtList_nil, Proofs.ControlFlow.execStmtList_nil]
  exact ⟨⟨dState, rfl, hRef⟩, ⟨rfl, rfl, rfl⟩, fun d' h => by cases h; exact hInv,
    fun _ _ _ _ h => by cases h⟩

theorem segsSound_plain (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    {lmapIn lmapOut : LocalBindings} {k k' : Nat} {ss : List SolStmt} {vs : List Stmt}
    {cert : StmtCert} (hkk : k ≤ k')
    (hRaw : certUsesRawStorageStmt cert = true → HasRawStorageField fields rawField)
    (hAss : AssumedConsistentStmt assumed c errs oracle fields w0 cert)
    (hSafe : plainSafeList vs = true)
    (hVer : verifyStmtCertWithFields fields c errs rawField false none lmapIn fuel ss vs cert =
      some lmapOut) :
    SegsSound fields c errs oracle assumed A gas lmapIn.toLocalMap lmapOut.toLocalMap fuel w0 k k'
      ss vs := by
  intro sState dState hIn hRef hInv
  obtain ⟨h1, h2, _, h4⟩ := verifyStmtCertWithFields_sound fields c oracle assumed rawField w0
    hK hM cert false none lmapIn lmapOut fuel ss vs hRaw hAss hVer sState dState hIn hRef
  exact ⟨h1, h2, fun d' hd' =>
    (hInv.of_plainFrame (execStmtList_plainFrame oracle fields dState vs d' hSafe hd')).mono hkk,
    fun retTys hR vals st hRet => h4 retTys hR trivial vals st hRet⟩

theorem segsSound_call (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAgree : AdversaryAgrees assumed.ext A gas)
    {lmapIn lmapOut : LocalBindings} {k : Nat} {s : SolStmt} {vs : List Stmt}
    {cc : StaticCallCert} (hk : k < 2 ^ 16)
    (hRaw : certUsesRawStorageExprList cc.argCerts = true → HasRawStorageField fields rawField)
    (hAss : AssumedConsistentExprList assumed c errs oracle fields w0 cc.argCerts)
    (hChk : checkStaticWordCall fields c errs rawField false lmapIn fuel s vs cc = some lmapOut) :
    SegsSound fields c errs oracle assumed A gas lmapIn.toLocalMap lmapOut.toLocalMap fuel w0 k
      (k + 1) [s] vs := by
  intro sState dState hIn hRef hInv
  obtain ⟨h1, h2, h3, h4⟩ := staticWordCall_sound hK hM hAgree none hRaw hAss hChk sState dState
    k hk hIn hRef hInv
  exact ⟨h1, h2, h3, fun _ _ vals st h => absurd h (h4 vals st)⟩

theorem segOk_meta_trans {sState s1 : SolState} {out : SolOutcome}
    (h1 : SolOutcomePreservesMeta sState (.cont s1)) (h2 : SolOutcomePreservesMeta s1 out) :
    SolOutcomePreservesMeta sState out := by
  cases out with
  | cont s2 => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  | ret _ s2 => exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  | rev _ _ | outOfFuel => trivial

theorem segsSound_append {lm1 lm2 lm3 : LocalMap} {k k1 k2 : Nat} {ss1 ss2 : List SolStmt}
    {vs1 vs2 : List Stmt}
    (h1 : SegsSound fields c errs oracle assumed A gas lm1 lm2 fuel w0 k k1 ss1 vs1)
    (h2 : SegsSound fields c errs oracle assumed A gas lm2 lm3 fuel w0 k1 k2 ss2 vs2) :
    SegsSound fields c errs oracle assumed A gas lm1 lm3 fuel w0 k k2 (ss1 ++ ss2)
      (vs1 ++ vs2) := by
  intro sState dState hIn hRef hInv
  obtain ⟨r1, m1, i1, c1⟩ := h1 sState dState hIn hRef hInv
  rw [Proofs.ControlFlow.evalStmtList_append, Proofs.ControlFlow.execStmtList_append]
  cases hE1 : evalStmtList fuel c oracle assumed none sState ss1 with
  | cont s1 =>
      rw [hE1] at r1 m1
      obtain ⟨d1, hD1, hRef1⟩ := r1
      rw [hD1]
      obtain ⟨r2, m2, i2, c2⟩ := h2 s1 d1 (m1.2.2.trans hIn) hRef1 (i1 d1 hD1)
      refine ⟨m1.1 ▸ r2, segOk_meta_trans m1 m2, i2, fun retTys hR vals st hRet => ?_⟩
      rw [stmtListReturnArityAndCleanOk_append, Bool.and_eq_true] at hR
      exact c2 retTys hR.2 vals st hRet
  | ret vals s1 =>
      rw [hE1] at r1 m1 c1
      obtain ⟨dSt, hExit, hW, hTx⟩ := r1
      refine ⟨?_, m1, fun d' hd' => ?_, fun retTys hR vs' st hRet => ?_⟩
      · rcases hExit with ⟨w, rfl, hD⟩ | ⟨hD, hStop⟩ <;> rw [hD]
        · exact ⟨dSt, Or.inl ⟨w, rfl, rfl⟩, hW, hTx⟩
        · exact ⟨dSt, Or.inr ⟨rfl, hStop⟩, hW, hTx⟩
      · rcases hExit with ⟨w, rfl, hD⟩ | ⟨hD, _⟩ <;> rw [hD] at hd' <;> cases hd'
      · rw [stmtListReturnArityAndCleanOk_append, Bool.and_eq_true] at hR
        exact c1 retTys hR.1 vs' st hRet
  | rev bytes cp =>
      rw [hE1] at r1
      obtain ⟨hD, hSnap⟩ := r1
      rw [hD]
      exact ⟨⟨rfl, hSnap⟩, trivial, fun d' hd' => Denote.StmtOutcome.noConfusion hd',
        fun _ _ _ _ h => SolOutcome.noConfusion h⟩
  | outOfFuel => rw [hE1] at r1; exact r1.elim

/-- **Segmented bodies, soundness.** -/
theorem verifySegs_sound (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAgree : AdversaryAgrees assumed.ext A gas) :
    ∀ (segs : List CallSeg) (lmapIn lmapOut : LocalBindings) (ss : List SolStmt) (vs : List Stmt)
      (k : Nat), k + segCalls segs ≤ 2 ^ 16 → segsRawOk fields rawField segs →
      segsAssumedOk assumed c errs oracle fields w0 segs →
      verifySegs fields c errs rawField fuel lmapIn segs ss vs = some lmapOut →
      SegsSound fields c errs oracle assumed A gas lmapIn.toLocalMap lmapOut.toLocalMap fuel w0 k
        (k + segCalls segs) ss vs
  | [], lmapIn, lmapOut, ss, vs, k, _, _, _, hV => by
      cases ss <;> cases vs <;> simp only [verifySegs, reduceCtorEq, Option.some.injEq] at hV
      subst hV
      exact segsSound_nil _ k
  | .plain nS nM cert :: rest, lmapIn, lmapOut, ss, vs, k, hk, hRaw, hAss, hV => by
      simp only [verifySegs] at hV
      split at hV
      · rename_i hSafe
        split at hV
        · rename_i lmap' hVer
          have hIH := verifySegs_sound hK hM hAgree rest lmap' lmapOut (ss.drop nS) (vs.drop nM) k
            (by simpa [segCalls] using hk) hRaw.2 hAss.2 hV
          have hP := segsSound_plain (A := A) (gas := gas) (k' := k) hK hM (Nat.le_refl k) hRaw.1 hAss.1 hSafe hVer
          rw [← List.take_append_drop nS ss, ← List.take_append_drop nM vs]
          simpa [segCalls] using segsSound_append hP hIH
        · cases hV
      · cases hV
  | .staticWord nM cc :: rest, lmapIn, lmapOut, [], vs, k, _, _, _, hV => by
      simp [verifySegs] at hV
  | .staticWord nM cc :: rest, lmapIn, lmapOut, s :: ss, vs, k, hk, hRaw, hAss, hV => by
      simp only [verifySegs] at hV
      split at hV
      · rename_i lmap' hChk
        simp only [segCalls] at hk ⊢
        have hIH := verifySegs_sound hK hM hAgree rest lmap' lmapOut ss (vs.drop nM) (k + 1)
          (by omega) hRaw.2 hAss.2 hV
        have hC := segsSound_call hK hM hAgree (k := k) (by omega) hRaw.1 hAss.1 hChk
        rw [show s :: ss = [s] ++ ss from rfl, ← List.take_append_drop nM vs]
        have hEq : k + (segCalls rest + 1) = k + 1 + segCalls rest := by omega
        rw [hEq]
        exact segsSound_append hC hIH
      · cases hV

end Sound

end Compiler.Proofs.SolidityImport.SolAST.CallLayer
