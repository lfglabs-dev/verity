import Compiler.Proofs.SolidityImport.SolAST.CertChecker
import Compiler.Proofs.SolidityImport.SolAST.CertEntry
import Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith
import Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout
import Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
import Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.CertSound

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (Address Account WorldState TransactionJournal SolcoreFrameSnapshot SolcoreExecState)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.NarrowArith
open Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls

variable {errs : List ErrorDef}

/-!
# Stage 3 Certificate Soundness Proof (`CertSound`)

Proves end-to-end soundness of `CertChecker` (`verifyExprCoreWithFields`,
`verifyExprCertListWithFields`, `checkExprCertListExplicit`,
`verifyStmtCertWithFields`, `verifyFnCert`, and `verifySolAstCert`) with
respect to `SolAST`'s operational semantics (`Eval.lean`) and Verity's
`CompilationModel.Denote` / `executeBody`:

1. **Leaf-Scoped Assumed Oracle Consistency (`AssumedOracleConsistent`)**:
   Requires `ControlFlow.AssumedStmtRefines` / `ControlFlow.AssumedExprRefines`
   (plus metadata preservation) ONLY at `.assumedStmt` / `.assumedExpr` leaves
   present in `fc.bodyCert`, collapsing unconditionally to `True` when
   `fc.assumedTags = []` (`assumedOracleConsistent_of_empty`).
2. **Modular Per-Constructor Soundness Lemmas**:
   One standalone helper lemma per `ExprCert` and `StmtCert` constructor,
   dispatching to `NarrowArith`, `StorageLayout`, `ControlFlow`, and `ModularCalls`.
3. **Mutual Structural Soundness (`verifyExprCoreWithFields_sound`,
   `verifyExprCertListWithFields_sound`, `checkExprCertListExplicit_sound`,
   `verifyStmtCertWithFields_sound`)**.
4. **Function & Contract Entry-Point Soundness (`verifyFnCert_sound`,
   `verifySolAstCert_sound`, and zero-assumption `verifyFnCert_sound_proved`)**.
5. **Anti-Cheating Theorems** (`verifyStmtCert_rejects_assumed_on_core`,
   `verifyExprCert_rejects_assumed_on_core`).
-/

/-! ## 1. Metadata Preservation & Leaf-Scoped `AssumedOracleConsistent` -/

/-- Preservation of `contractAddress`, `txEnv`, and `inUnchecked` across `SolOutcome`. -/
def SolOutcomePreservesMeta (sState : SolState) : SolOutcome → Prop
  | .cont st1 =>
      st1.exec.contractAddress = sState.exec.contractAddress ∧
      st1.txEnv = sState.txEnv ∧
      st1.inUnchecked = sState.inUnchecked
  | .ret _ st1 =>
      st1.exec.contractAddress = sState.exec.contractAddress ∧
      st1.txEnv = sState.txEnv ∧
      st1.inUnchecked = sState.inUnchecked
  | .rev _ _ => True
  | .outOfFuel => True

theorem SolOutcomePreservesMeta.toContractAddr {sState : SolState} {out : SolOutcome}
    (h : SolOutcomePreservesMeta sState out) :
    SolOutcomePreservesContractAddr sState.exec.contractAddress out := by
  cases out with
  | cont st1 => exact h.1
  | ret _ st1 => exact h.1
  | rev _ _ => trivial
  | outOfFuel => trivial

set_option maxHeartbeats 800000 in
mutual

/-- Leaf-scoped assumed oracle consistency for `ExprCert`.
    Trivially `True` whenever `collectAssumedTagsExpr cert = []`. -/
def AssumedConsistentExpr (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) : ExprCert → Prop
  | .lit | .var _ _ | .immutable _ | .env | .erc7201Root | .topSlot
  | .directStorageRead _ => True
  | .structFieldSlot b _ | .storageReadUnpacked b _ | .storageReadPacked b _
  | .unOpPure b | .unOpCheckedNeg b _ | .castScalar b | .castEnum b _
  | .withDeadTempLet _ _ b | .inlinedCall b | .cleaned _ b =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld b
  | .mapIndex b k _ _ | .binOpPure b k | .binOpCheckedArith b k _ _ | .binOpShortCircuit b k _ =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld b ∧
      AssumedConsistentExpr assumed c errs oracle fields initialWorld k
  | .condPure cd t e | .condBranch cd t e _ =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld cd ∧
      AssumedConsistentExpr assumed c errs oracle fields initialWorld t ∧
      AssumedConsistentExpr assumed c errs oracle fields initialWorld e
  | .internalCall args _ _ body =>
      AssumedConsistentExprList assumed c errs oracle fields initialWorld args ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld body
  | .assumedExpr tag args certPre certExprs =>
      AssumedConsistentExprList assumed c errs oracle fields initialWorld args ∧
      ∀ (lmap : LocalMap) (retTys : List SolType),
        certExprs.length = retTys.length →
        AssumedExprRefines assumed c errs oracle fields lmap initialWorld tag retTys certPre certExprs ∧
        ∀ (argWords : List Word) (sState : SolState) (retWords : List Word) (stPost : SolState),
          assumed.evalExpr tag argWords sState = .inl (retWords, stPost) →
          stPost.txEnv = sState.txEnv ∧ stPost.inUnchecked = sState.inUnchecked

/-- Leaf-scoped assumed oracle consistency for `ExprCertList`. -/
def AssumedConsistentExprList (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) : ExprCertList → Prop
  | .nil => True
  | .cons hd tl =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld hd ∧
      AssumedConsistentExprList assumed c errs oracle fields initialWorld tl

/-- Leaf-scoped assumed oracle consistency for `StmtCert`.
    Trivially `True` whenever `collectAssumedTagsStmt cert = []`. -/
def AssumedConsistentStmt (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) : StmtCert → Prop
  | .nil | .skip | .declLocalNone _ | .returnEmptyStop | .returnEmptyValues | .revertEmpty => True
  | .seq a b =>
      AssumedConsistentStmt assumed c errs oracle fields initialWorld a ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld b
  | .block i | .uncheckedBlock i | .deadTempLet _ _ i | .deadTempAssign _ _ i
  | .inlinedVoidCall i =>
      AssumedConsistentStmt assumed c errs oracle fields initialWorld i
  | .declLocalSome _ e | .assignLocal _ e | .assignTuple _ e
  | .reqString e | .reqEmptyIte e | .assertStmt e | .exprStmt e
  | .returnSingle e | .returnSingleValues e | .directStorageWrite _ e =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld e
  | .storageWriteUnpacked s v | .storageWritePacked s v _ _ _ =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld s ∧
      AssumedConsistentExpr assumed c errs oracle fields initialWorld v
  | .ifStmt cd t e =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld cd ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld t ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld e
  | .reqErrorIte cd args | .reqErrorDirect cd args =>
      AssumedConsistentExpr assumed c errs oracle fields initialWorld cd ∧
      AssumedConsistentExprList assumed c errs oracle fields initialWorld args
  | .revertError args | .emitEvent args | .returnMultiValues args =>
      AssumedConsistentExprList assumed c errs oracle fields initialWorld args
  | .modifierWrap p i s =>
      AssumedConsistentStmt assumed c errs oracle fields initialWorld p ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld i ∧
      AssumedConsistentStmt assumed c errs oracle fields initialWorld s
  | .assumedStmt tag args outLocalMap vBody =>
      AssumedConsistentExprList assumed c errs oracle fields initialWorld args ∧
      ∀ (lmapIn : LocalMap) (outLocals : List String),
        AssumedStmtRefines assumed c errs oracle fields lmapIn (LocalBindings.toLocalMap outLocalMap)
          initialWorld tag outLocals vBody ∧
        ∀ (argWords : List Word) (sState : SolState),
          SolOutcomePreservesMeta sState (assumed.evalStmt tag argWords outLocals sState) ∧
          ∀ vals st1, assumed.evalStmt tag argWords outLocals sState ≠ .ret vals st1

end

/-- Function-level assumed-oracle consistency bundling ONLY the `.assumedStmt` /
    `.assumedExpr` leaf obligations occurring in `fc.bodyCert`. -/
def AssumedOracleConsistent (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef)
    (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) (fc : FnCert) : Prop :=
  AssumedConsistentStmt assumed c errs oracle fields initialWorld fc.bodyCert

private theorem foldl_dedup_nonempty (xs acc : List AssumedTag) (hAcc : acc ≠ []) :
    xs.foldl (fun a t => if a.contains t then a else a ++ [t]) acc ≠ [] := by
  induction xs generalizing acc with
  | nil => exact hAcc
  | cons x rest ih =>
      dsimp only [List.foldl]
      by_cases hC : acc.contains x
      · simp only [hC, ↓reduceIte]
        exact ih acc hAcc
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        exact ih (acc ++ [x]) (by simp)

theorem collectAssumedTags_eq_nil_of_dedup_nil {tags : List AssumedTag}
    (h : dedupAssumedTags tags = []) : tags = [] := by
  cases tags with
  | nil => rfl
  | cons t rest =>
      unfold dedupAssumedTags at h
      simp only [List.foldl, List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
      exact False.elim (foldl_dedup_nonempty rest [t] (by simp) h)

set_option maxHeartbeats 800000 in
mutual

theorem assumedConsistentExpr_of_empty (assumed : AssumedSemantics) (c : SolContract)
    (oracle : DenoteOracle) (fields : List Field) (initialWorld : Verity.ContractState)
    (cert : ExprCert) (hEmpty : collectAssumedTagsExpr cert = []) :
    AssumedConsistentExpr assumed c errs oracle fields initialWorld cert := by
  cases cert with
  | lit | var _ _ | immutable _ | env | erc7201Root | topSlot | directStorageRead _ =>
      trivial
  | structFieldSlot b _ | storageReadUnpacked b _ | storageReadPacked b _
  | unOpPure b | unOpCheckedNeg b _ | castScalar b | castEnum b _
  | withDeadTempLet _ _ b | inlinedCall b | cleaned _ b =>
      exact assumedConsistentExpr_of_empty assumed c oracle fields initialWorld b hEmpty
  | mapIndex b k _ _ | binOpPure b k | binOpCheckedArith b k _ _ | binOpShortCircuit b k _ =>
      simp only [collectAssumedTagsExpr, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld b hEmpty.1,
             assumedConsistentExpr_of_empty assumed c oracle fields initialWorld k hEmpty.2⟩
  | condPure cd t e | condBranch cd t e _ =>
      simp only [collectAssumedTagsExpr, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld cd hEmpty.1.1,
             assumedConsistentExpr_of_empty assumed c oracle fields initialWorld t hEmpty.1.2,
             assumedConsistentExpr_of_empty assumed c oracle fields initialWorld e hEmpty.2⟩
  | internalCall args _ _ body =>
      simp only [collectAssumedTagsExpr, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExprList_of_empty assumed c oracle fields initialWorld args hEmpty.1,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld body hEmpty.2⟩
  | assumedExpr _ _ _ _ =>
      simp [collectAssumedTagsExpr] at hEmpty

theorem assumedConsistentExprList_of_empty (assumed : AssumedSemantics) (c : SolContract)
    (oracle : DenoteOracle) (fields : List Field) (initialWorld : Verity.ContractState)
    (certs : ExprCertList) (hEmpty : collectAssumedTagsExprList certs = []) :
    AssumedConsistentExprList assumed c errs oracle fields initialWorld certs := by
  cases certs with
  | nil => trivial
  | cons hd tl =>
      simp only [collectAssumedTagsExprList, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld hd hEmpty.1,
             assumedConsistentExprList_of_empty assumed c oracle fields initialWorld tl hEmpty.2⟩

theorem assumedConsistentStmt_of_empty (assumed : AssumedSemantics) (c : SolContract)
    (oracle : DenoteOracle) (fields : List Field) (initialWorld : Verity.ContractState)
    (cert : StmtCert) (hEmpty : collectAssumedTagsStmt cert = []) :
    AssumedConsistentStmt assumed c errs oracle fields initialWorld cert := by
  cases cert with
  | nil | skip | declLocalNone _ | returnEmptyStop | returnEmptyValues | revertEmpty =>
      trivial
  | seq a b =>
      simp only [collectAssumedTagsStmt, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentStmt_of_empty assumed c oracle fields initialWorld a hEmpty.1,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld b hEmpty.2⟩
  | block i | uncheckedBlock i | deadTempLet _ _ i | deadTempAssign _ _ i | inlinedVoidCall i =>
      exact assumedConsistentStmt_of_empty assumed c oracle fields initialWorld i hEmpty
  | declLocalSome _ e | assignLocal _ e | assignTuple _ e
  | reqString e | reqEmptyIte e | assertStmt e | exprStmt e
  | returnSingle e | returnSingleValues e | directStorageWrite _ e =>
      exact assumedConsistentExpr_of_empty assumed c oracle fields initialWorld e hEmpty
  | storageWriteUnpacked s v | storageWritePacked s v _ _ _ =>
      simp only [collectAssumedTagsStmt, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld s hEmpty.1,
             assumedConsistentExpr_of_empty assumed c oracle fields initialWorld v hEmpty.2⟩
  | ifStmt cd t e =>
      simp only [collectAssumedTagsStmt, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld cd hEmpty.1.1,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld t hEmpty.1.2,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld e hEmpty.2⟩
  | reqErrorIte cd args | reqErrorDirect cd args =>
      simp only [collectAssumedTagsStmt, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentExpr_of_empty assumed c oracle fields initialWorld cd hEmpty.1,
             assumedConsistentExprList_of_empty assumed c oracle fields initialWorld args hEmpty.2⟩
  | revertError args | emitEvent args | returnMultiValues args =>
      exact assumedConsistentExprList_of_empty assumed c oracle fields initialWorld args hEmpty
  | modifierWrap p i s =>
      simp only [collectAssumedTagsStmt, List.append_eq_nil_iff] at hEmpty
      exact ⟨assumedConsistentStmt_of_empty assumed c oracle fields initialWorld p hEmpty.1.1,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld i hEmpty.1.2,
             assumedConsistentStmt_of_empty assumed c oracle fields initialWorld s hEmpty.2⟩
  | assumedStmt _ _ _ _ =>
      simp [collectAssumedTagsStmt] at hEmpty

end

@[simp] theorem assumedOracleConsistent_of_empty
    (assumed : AssumedSemantics) (c : SolContract) (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) (fc : FnCert)
    (h : fc.assumedTags = [])
    (hMatch : fc.assumedTags = collectAssumedTagsStmt fc.bodyCert) :
    AssumedOracleConsistent assumed c errs oracle fields initialWorld fc ↔ True := by
  have hBody : collectAssumedTagsStmt fc.bodyCert = [] := hMatch.symm.trans h
  exact iff_true_intro (assumedConsistentStmt_of_empty assumed c oracle fields initialWorld fc.bodyCert hBody)

theorem assumedOracleConsistent_of_body_empty
    (assumed : AssumedSemantics) (c : SolContract) (oracle : DenoteOracle)
    (fields : List Field) (initialWorld : Verity.ContractState) (fc : FnCert)
    (hBody : collectAssumedTagsStmt fc.bodyCert = []) :
    AssumedOracleConsistent assumed c errs oracle fields initialWorld fc :=
  assumedConsistentStmt_of_empty assumed c oracle fields initialWorld fc.bodyCert hBody

/-! ## 2. Unified Soundness Judgments & Syntactic Predicate Soundness -/

/-- Unified expression soundness judgment (works identically for single-word `vExprs = [vExpr]`
    and multi-word `vExprs`). -/
def ExprCoreSound
    (fields : List Field) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState)
    (sExpr : SolExpr) (vPre : List Stmt) (vExprs : List Expr) : Prop :=
  ∀ sState dState,
    sState.inUnchecked = inUnchecked →
    SolStateRefinesDenote lmap errs sState dState initialWorld →
    match evalExpr fuel c oracle assumed sState sExpr with
    | .ok vals sSt1 =>
        sSt1.exec.contractAddress = sState.exec.contractAddress ∧
        sSt1.txEnv = sState.txEnv ∧
        sSt1.inUnchecked = sState.inUnchecked ∧
        ∃ dSt1,
          Denote.execStmtList oracle fields dState vPre = .continue dSt1 ∧
          SolStateRefinesDenote lmap errs sSt1 dSt1 initialWorld ∧
          Denote.evalExprList oracle fields dSt1 vExprs = some (vals.map (·.val))
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Expression-list soundness judgment with `txEnv`/`inUnchecked` preservation. -/
def ExprListSound
    (fields : List Field) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState)
    (es : List SolExpr) (vArgsPre : List Stmt) (vArgExprs : List Expr) : Prop :=
  ∀ sState dState,
    sState.inUnchecked = inUnchecked →
    SolStateRefinesDenote lmap errs sState dState initialWorld →
    match evalExprList fuel c oracle assumed sState es with
    | .ok ws sSt1 =>
        sSt1.exec.contractAddress = sState.exec.contractAddress ∧
        sSt1.txEnv = sState.txEnv ∧
        sSt1.inUnchecked = sState.inUnchecked ∧
        ∃ dSt1,
          Denote.execStmtList oracle fields dState vArgsPre = .continue dSt1 ∧
          SolStateRefinesDenote lmap errs sSt1 dSt1 initialWorld ∧
          Denote.evalExprList oracle fields dSt1 vArgExprs = some (ws.map (·.val))
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vArgsPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Statement-slice soundness judgment with `inUnchecked` context and metadata preservation. -/
def StmtCertSound
    (fields : List Field) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmapIn lmapOut : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState)
    (sStmts : List SolStmt) (vStmts : List Stmt) : Prop :=
  ∀ sState dState,
    sState.inUnchecked = inUnchecked →
    SolStateRefinesDenote lmapIn errs sState dState initialWorld →
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress lmapOut errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)
      (Denote.execStmtList oracle fields dState vStmts) ∧
    SolOutcomePreservesMeta sState
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)

theorem ExprCoreSound.toOne
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (h : ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld sExpr vPre [vExpr]) :
    ∀ sState dState,
      sState.inUnchecked = inUnchecked →
      SolStateRefinesDenote lmap errs sState dState initialWorld →
      match (evalExpr fuel c oracle assumed sState sExpr).toOne with
      | .ok w sSt1 =>
          sSt1.exec.contractAddress = sState.exec.contractAddress ∧
          sSt1.txEnv = sState.txEnv ∧
          sSt1.inUnchecked = sState.inUnchecked ∧
          ∃ dSt1,
            Denote.execStmtList oracle fields dState vPre = .continue dSt1 ∧
            SolStateRefinesDenote lmap errs sSt1 dSt1 initialWorld ∧
            Denote.evalExpr oracle fields dSt1 vExpr = some w.val
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
          SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
      | .outOfFuel => False := by
  intro sState dState hUnchk hRef
  have h0 := h sState dState hUnchk hRef
  cases hEval : evalExpr fuel c oracle assumed sState sExpr with
  | ok vals sSt1 =>
      rw [hEval] at h0
      rcases h0 with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalList⟩
      rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvalList
      cases hV : Denote.evalExpr oracle fields dSt1 vExpr with
      | none => rw [hV] at hEvalList; cases hEvalList
      | some v =>
          rw [hV] at hEvalList
          injection hEvalList with hEq
          cases vals with
          | nil => cases hEq
          | cons w rest =>
              cases rest with
              | cons _ _ => cases hEq
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
                  subst hEq
                  exact ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hV⟩
  | rev bytes cp =>
      rw [hEval] at h0
      exact h0
  | outOfFuel =>
      rw [hEval] at h0
      exact h0

theorem ExprCoreSound.toExprSliceRefines
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (h : ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld sExpr vPre [vExpr])
    {sState : SolState} {dState : DenoteState}
    (hUnchk : sState.inUnchecked = inUnchecked)
    (hRef : SolStateRefinesDenote lmap errs sState dState initialWorld) :
    ExprSliceRefines fuel c errs oracle assumed fields lmap initialWorld sState dState sExpr vPre vExpr := by
  have h1 := h.toOne sState dState hUnchk hRef
  unfold ExprSliceRefines evalExprOne
  cases hEval : (evalExpr fuel c oracle assumed sState sExpr).toOne with
  | ok w sSt1 =>
      rw [hEval] at h1
      exact h1.2.2.2
  | rev bytes cp =>
      rw [hEval] at h1
      exact h1
  | outOfFuel =>
      rw [hEval] at h1
      exact h1

theorem ExprCoreSound.of_singleton
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (h : ∀ sState dState,
      sState.inUnchecked = inUnchecked →
      SolStateRefinesDenote lmap errs sState dState initialWorld →
      match evalExpr fuel c oracle assumed sState sExpr with
      | .ok vals sSt1 =>
          ∃ w, vals = [w] ∧
          sSt1.exec.contractAddress = sState.exec.contractAddress ∧
          sSt1.txEnv = sState.txEnv ∧
          sSt1.inUnchecked = sState.inUnchecked ∧
          ∃ dSt1,
            Denote.execStmtList oracle fields dState vPre = .continue dSt1 ∧
            SolStateRefinesDenote lmap errs sSt1 dSt1 initialWorld ∧
            Denote.evalExpr oracle fields dSt1 vExpr = some w.val
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
          SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
      | .outOfFuel => False) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld sExpr vPre [vExpr] := by
  intro sState dState hUnchk hRef
  have h0 := h sState dState hUnchk hRef
  cases hEval : evalExpr fuel c oracle assumed sState sExpr with
  | ok vals sSt1 =>
      rw [hEval] at h0
      rcases h0 with ⟨w, rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, hV⟩
      refine ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
      rw [denoteEvalExprList_cons, denoteEvalExprList_nil, hV]
      rfl
  | rev bytes cp => rw [hEval] at h0; exact h0
  | outOfFuel => rw [hEval] at h0; exact h0

/-! ### Syntactic Predicate Soundness Helpers -/

theorem solType_beq_eq : ∀ {a b : SolType}, (a == b) = true → a = b
  | .uintN x, .uintN y, h => by change (x == y) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .intN x, .intN y, h => by change (x == y) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .address, .address, _ => rfl
  | .bool, .bool, _ => rfl
  | .bytesN x, .bytesN y, h => by change (x == y) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .enumTy x, .enumTy y, h => by change (x == y) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .udvt n1 u1, .udvt n2 u2, h => by
      change ((n1 == n2) && (u1 == u2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, solType_beq_eq h.2]
  | .storagePtr s1, .storagePtr s2, h => by change (s1 == s2) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .opaqueDynamic s1, .opaqueDynamic s2, h => by change (s1 == s2) = true at h; simp only [beq_iff_eq] at h; rw [h]
  | .uintN _, .intN _, h | .uintN _, .address, h | .uintN _, .bool, h | .uintN _, .bytesN _, h
  | .uintN _, .enumTy _, h | .uintN _, .udvt _ _, h | .uintN _, .storagePtr _, h | .uintN _, .opaqueDynamic _, h
  | .intN _, .uintN _, h | .intN _, .address, h | .intN _, .bool, h | .intN _, .bytesN _, h
  | .intN _, .enumTy _, h | .intN _, .udvt _ _, h | .intN _, .storagePtr _, h | .intN _, .opaqueDynamic _, h
  | .address, .uintN _, h | .address, .intN _, h | .address, .bool, h | .address, .bytesN _, h
  | .address, .enumTy _, h | .address, .udvt _ _, h | .address, .storagePtr _, h | .address, .opaqueDynamic _, h
  | .bool, .uintN _, h | .bool, .intN _, h | .bool, .address, h | .bool, .bytesN _, h
  | .bool, .enumTy _, h | .bool, .udvt _ _, h | .bool, .storagePtr _, h | .bool, .opaqueDynamic _, h
  | .bytesN _, .uintN _, h | .bytesN _, .intN _, h | .bytesN _, .address, h | .bytesN _, .bool, h
  | .bytesN _, .enumTy _, h | .bytesN _, .udvt _ _, h | .bytesN _, .storagePtr _, h | .bytesN _, .opaqueDynamic _, h
  | .enumTy _, .uintN _, h | .enumTy _, .intN _, h | .enumTy _, .address, h | .enumTy _, .bool, h
  | .enumTy _, .bytesN _, h | .enumTy _, .udvt _ _, h | .enumTy _, .storagePtr _, h | .enumTy _, .opaqueDynamic _, h
  | .udvt _ _, .uintN _, h | .udvt _ _, .intN _, h | .udvt _ _, .address, h | .udvt _ _, .bool, h
  | .udvt _ _, .bytesN _, h | .udvt _ _, .enumTy _, h | .udvt _ _, .storagePtr _, h | .udvt _ _, .opaqueDynamic _, h
  | .storagePtr _, .uintN _, h | .storagePtr _, .intN _, h | .storagePtr _, .address, h | .storagePtr _, .bool, h
  | .storagePtr _, .bytesN _, h | .storagePtr _, .enumTy _, h | .storagePtr _, .udvt _ _, h | .storagePtr _, .opaqueDynamic _, h
  | .opaqueDynamic _, .uintN _, h | .opaqueDynamic _, .intN _, h | .opaqueDynamic _, .address, h | .opaqueDynamic _, .bool, h
  | .opaqueDynamic _, .bytesN _, h | .opaqueDynamic _, .enumTy _, h | .opaqueDynamic _, .udvt _ _, h | .opaqueDynamic _, .storagePtr _, h => by
      cases h

theorem solType_clean_idempotent (ty : SolType) (w : Word) :
    ty.clean (ty.clean w) = ty.clean w :=
  SolType.clean_idem ty w

theorem solType_clean_eq_of_base_eq {ty₁ ty₂ : SolType} (h : ty₁.base = ty₂.base) (w : Word) :
    ty₁.clean w = ty₂.clean w := by
  rw [← clean_base_eq ty₁ w, ← clean_base_eq ty₂ w, h]

theorem solType_clean_wordOfBool (b : Bool) :
    SolType.bool.clean (wordOfBool b) = wordOfBool b := by
  cases b
  · rfl
  · unfold wordOfBool SolType.clean
    simp only [↓reduceIte, wordOfNatModulo_one_val]
    rfl

private theorem evalPureBinOp_clean_bool {op : SolBinOp} {eTy : SolType} {checked : Bool}
    {wL wR res : Word}
    (hOp : op = .eq ∨ op = .neq ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (hB : evalPureBinOp op eTy checked wL wR = .ok res) :
    SolType.bool.clean res = res := by
  rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [evalPureBinOp] at hB
  · injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _
  · injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _
  · split at hB <;> (injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _)
  · split at hB <;> (injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _)
  · split at hB <;> (injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _)
  · split at hB <;> (injection hB with hEq; subst hEq; exact solType_clean_wordOfBool _)

private theorem ite_ok_clean {P : Prop} [Decidable P] {ty : SolType}
    {a b : Except (List UInt8) Word} {res : Word}
    (ha : ∀ r, a = .ok r → ty.clean r = r)
    (hb : ∀ r, b = .ok r → ty.clean r = r)
    (h : (if P then a else b) = .ok res) : ty.clean res = res := by
  by_cases hP : P
  · rw [if_pos hP] at h; exact ha res h
  · rw [if_neg hP] at h; exact hb res h

private theorem evalPureBinOp_clean_ty {op : SolBinOp} {eTy : SolType} {checked : Bool}
    {wL wR res : Word}
    (hOp : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div ∨ op = .mod ∨ op = .exp ∨
           op = .bitAnd ∨ op = .bitOr ∨ op = .bitXor ∨ op = .shl ∨ op = .shr)
    (hB : evalPureBinOp op eTy checked wL wR = .ok res) :
    eTy.clean res = res := by
  rw [← clean_base_eq eTy]
  rcases hOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold evalPureBinOp checkedAdd at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    all_goals repeat split at hB
    all_goals first | (cases hB; done) | (injection hB with hEq; subst hEq; exact SolType.clean_idem _ _)
  · unfold evalPureBinOp checkedSub at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    all_goals repeat split at hB
    all_goals first | (cases hB; done) | (injection hB with hEq; subst hEq; exact SolType.clean_idem _ _)
  · unfold evalPureBinOp checkedMul at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    all_goals repeat split at hB
    all_goals first | (cases hB; done) | (injection hB with hEq; subst hEq; exact SolType.clean_idem _ _)
  · unfold evalPureBinOp checkedDiv at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    · split at hB; · cases hB
      split at hB; · cases hB
      injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
    · split at hB; · cases hB
      split at hB
      · split at hB; · cases hB
        injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
      · injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
  · unfold evalPureBinOp checkedMod at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    · split at hB; · cases hB
      split at hB; · cases hB
      injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
    · split at hB; · cases hB
      split at hB; · cases hB
      injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
  · unfold evalPureBinOp checkedExp at hB
    cases hEb : eTy.base <;> simp only [hEb] at hB ⊢
    all_goals try (cases hB; done)
    · rename_i bits
      cases checked with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hB
          subst hB; exact SolType.clean_idem _ _
      | true =>
          simp only [↓reduceIte] at hB
          by_cases h1 : ¬ (0 < bits ∧ bits ≤ 256)
          · rw [if_pos h1] at hB; cases hB
          · rw [if_neg h1] at hB
            by_cases h2 : wR.val = 0 ∨ ((SolType.uintN bits).clean wL).val ≤ 1
            · rw [if_pos h2] at hB; injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
            · rw [if_neg h2] at hB
              by_cases h3 : wR.val < bits ∧ ((SolType.uintN bits).clean wL).val ^ wR.val < 2 ^ bits
              · rw [if_pos h3] at hB; injection hB with hEq; subst hEq; exact SolType.clean_idem _ _
              · rw [if_neg h3] at hB; cases hB
    · rename_i bits
      cases checked with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hB
          subst hB; exact SolType.clean_idem _ _
      | true =>
          simp only [↓reduceIte] at hB
          rcases Decidable.em (¬ (0 < bits ∧ bits ≤ 256)) with h1 | h1
          · simp only [h1, ↓reduceIte] at hB; cases hB
          · simp only [h1, ↓reduceIte] at hB
            rcases Decidable.em (wR.val = 0) with h2 | h2
            · simp only [h2, ↓reduceIte] at hB
              rcases Decidable.em (signedIntFits bits 1) with hf | hf
              · simp only [hf, ↓reduceIte, Except.ok.injEq] at hB; subst hB; exact SolType.clean_idem _ _
              · simp only [hf, ↓reduceIte] at hB; cases hB
            · simp only [h2, ↓reduceIte] at hB
              generalize (((SolType.intN bits).clean wL).toInt256 : Int) = la at hB
              rcases Decidable.em (la = 0 ∨ la = 1) with h3 | h3
              · simp only [h3, ↓reduceIte] at hB
                rcases Decidable.em (signedIntFits bits la) with hf | hf
                · simp only [hf, ↓reduceIte, Except.ok.injEq] at hB; subst hB; exact SolType.clean_idem _ _
                · simp only [hf, ↓reduceIte] at hB; cases hB
              · simp only [h3, ↓reduceIte] at hB
                rcases Decidable.em (la = -1) with h4 | h4
                · simp only [h4, ↓reduceIte] at hB
                  rcases Decidable.em (signedIntFits bits (if wR.val % 2 = 0 then 1 else -1)) with hf | hf
                  · simp only [hf, ↓reduceIte, Except.ok.injEq] at hB; subst hB; exact SolType.clean_idem _ _
                  · simp only [hf, ↓reduceIte] at hB; cases hB
                · simp only [h4, ↓reduceIte] at hB
                  rcases Decidable.em (wR.val < bits ∧ signedIntFits bits (la ^ wR.val)) with h5 | h5
                  · simp only [h5, and_self, ↓reduceIte, Except.ok.injEq] at hB; subst hB; exact SolType.clean_idem _ _
                  · simp only [h5, ↓reduceIte] at hB; cases hB
  · simp only [evalPureBinOp, Except.ok.injEq] at hB; subst hB; rw [clean_base_eq]; exact SolType.clean_idem _ _
  · simp only [evalPureBinOp, Except.ok.injEq] at hB; subst hB; rw [clean_base_eq]; exact SolType.clean_idem _ _
  · simp only [evalPureBinOp, Except.ok.injEq] at hB; subst hB; rw [clean_base_eq]; exact SolType.clean_idem _ _
  · simp only [evalPureBinOp, Except.ok.injEq] at hB; subst hB; rw [clean_base_eq]; exact SolType.clean_idem _ _
  · simp only [evalPureBinOp] at hB
    split at hB <;> (injection hB with hEq; subst hEq; rw [clean_base_eq]; exact SolType.clean_idem _ _)

private theorem evalExpr_binOp_eager
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {sState : SolState} {op : SolBinOp} {ty : SolType} {checked : Bool} {sA sB : SolExpr}
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr) :
    evalExpr fuel c oracle assumed sState (.binOp op ty checked sA sB) =
      match (evalExpr fuel c oracle assumed sState sA).toOne with
      | .ok wL st1 =>
          match (evalExpr fuel c oracle assumed st1 sB).toOne with
          | .ok wR st2 =>
              match evalPureBinOp op ty (checked && !st2.inUnchecked) wL wR with
              | .ok res => .ok [res] st2
              | .error bytes => .rev bytes st2.exec.checkpoint
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  cases op <;> first | exact False.elim (hNotAnd rfl) | exact False.elim (hNotOr rfl) | (rw [evalExpr.eq_def]; rfl)

private theorem uintN_clean_of_val_lt {bits : Nat} {w : Word} (hLt : w.val < 2 ^ bits) :
    (SolType.uintN bits).clean w = w := by
  by_cases h256 : 256 ≤ bits
  · simp [SolType.clean, h256]
  · apply Fin.ext
    have hPowLt : 2 ^ bits < wordModulus := Nat.pow_lt_pow_right (by decide) (by omega)
    have hMaskLt : 2 ^ bits - 1 < wordModulus := by omega
    have hVal : ((SolType.uintN bits).clean w).val = w.val &&& ((2 ^ bits - 1) % wordModulus) := by
      simp [SolType.clean, h256, Word.bitAnd, Word.ofNatModulo]
    rw [hVal, Nat.mod_eq_of_lt hMaskLt, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hLt]

theorem solExprAlwaysCleanFor_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {st st1 : SolState} {ty : SolType} {e : SolExpr} {w : Word}
    (hClean : solExprAlwaysCleanFor ty e = true)
    (hEval : (evalExpr fuel c oracle assumed st e).toOne = .ok w st1) :
    ty.clean w = w := by
  unfold solExprAlwaysCleanFor at hClean
  by_cases hId : tyIsIdentityClean ty = true
  · exact tyIsIdentityClean_sound hId w
  · simp only [hId, Bool.false_eq_true, ↓reduceIte] at hClean
    cases e with
    | lit val eTy =>
        replace hClean := solType_beq_eq hClean
        rw [evalExpr] at hEval
        simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
        rcases hEval with ⟨rfl, _⟩
        rw [solType_clean_eq_of_base_eq hClean.symm, SolType.clean_idem]
    | var name eTy =>
        replace hClean := solType_beq_eq hClean
        rw [evalExpr] at hEval
        simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
        rcases hEval with ⟨rfl, _⟩
        rw [solType_clean_eq_of_base_eq hClean.symm, SolType.clean_idem]
    | immutable name eTy =>
        replace hClean := solType_beq_eq hClean
        rw [evalExpr] at hEval
        simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
        rcases hEval with ⟨rfl, _⟩
        rw [solType_clean_eq_of_base_eq hClean.symm, SolType.clean_idem]
    | storageRead slotExpr packed eTy =>
        replace hClean := solType_beq_eq hClean
        rw [evalExpr] at hEval
        cases hS : (evalExpr fuel c oracle assumed st slotExpr).toOne with
        | ok slotW stS =>
            rw [hS] at hEval
            simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
            rcases hEval with ⟨rfl, _⟩
            rw [solType_clean_eq_of_base_eq hClean.symm, SolType.clean_idem]
        | rev _ _ => rw [hS] at hEval; cases hEval
        | outOfFuel => rw [hS] at hEval; cases hEval
    | cast fromTy eTy arg =>
        replace hClean := solType_beq_eq hClean
        rw [evalExpr] at hEval
        cases hA : (evalExpr fuel c oracle assumed st arg).toOne with
        | ok argW stA =>
            rw [hA] at hEval
            dsimp only at hEval
            cases hC : evalCast fromTy eTy argW with
            | error _ => rw [hC] at hEval; cases hEval
            | ok res =>
                rw [hC] at hEval
                simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                rcases hEval with ⟨rfl, _⟩
                rw [solType_clean_eq_of_base_eq hClean.symm]
                unfold evalCast at hC
                cases hFb : fromTy.base <;> cases hTb : eTy.base <;>
                  simp only [hFb, hTb] at hC
                all_goals
                  first
                  | (injection hC with hEq; subst hEq; exact SolType.clean_idem eTy _)
                  | (split at hC
                     · injection hC with hEq; subst hEq; rw [← clean_base_eq eTy, hTb]; rfl
                     · cases hC)
        | rev _ _ => rw [hA] at hEval; cases hEval
        | outOfFuel => rw [hA] at hEval; cases hEval
    | unOp op eTy checked arg =>
        cases op with
        | neg =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr] at hEval
            cases hA : (evalExpr fuel c oracle assumed st arg).toOne with
            | ok argW stA =>
                rw [hA] at hEval
                dsimp only at hEval
                cases hU : evalPureUnOp .neg eTy (checked && !stA.inUnchecked) argW with
                | error _ => rw [hU] at hEval; cases hEval
                | ok res =>
                    rw [hU] at hEval
                    simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                    rcases hEval with ⟨rfl, _⟩
                    rw [solType_clean_eq_of_base_eq hClean.symm, ← clean_base_eq eTy]
                    unfold evalPureUnOp checkedNeg at hU
                    cases hEb : eTy.base <;> simp only [hEb] at hU ⊢
                    · split at hU
                      · split at hU
                        · injection hU with hEq; subst hEq; exact SolType.clean_zero _
                        · cases hU
                      · injection hU with hEq; subst hEq; exact SolType.clean_idem _ _
                    · split at hU
                      · split at hU
                        · cases hU
                        · injection hU with hEq; subst hEq; exact SolType.clean_idem _ _
                      · injection hU with hEq; subst hEq; exact SolType.clean_idem _ _
                    all_goals cases hU
            | rev _ _ => rw [hA] at hEval; cases hEval
            | outOfFuel => rw [hA] at hEval; cases hEval
        | bitNot =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr] at hEval
            cases hA : (evalExpr fuel c oracle assumed st arg).toOne with
            | ok argW stA =>
                rw [hA] at hEval
                simp only [evalPureUnOp, ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                rcases hEval with ⟨rfl, _⟩
                rw [solType_clean_eq_of_base_eq hClean.symm, SolType.clean_idem]
            | rev _ _ => rw [hA] at hEval; cases hEval
            | outOfFuel => rw [hA] at hEval; cases hEval
        | logNot =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr] at hEval
            cases hA : (evalExpr fuel c oracle assumed st arg).toOne with
            | ok argW stA =>
                rw [hA] at hEval
                simp only [evalPureUnOp, ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                rcases hEval with ⟨rfl, _⟩
                rw [← clean_base_eq ty, hClean]
                exact solType_clean_wordOfBool _
            | rev _ _ => rw [hA] at hEval; cases hEval
            | outOfFuel => rw [hA] at hEval; cases hEval
    | binOp op eTy checked lhs rhs =>
        cases op with
        | logAnd =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr_logAnd] at hEval
            cases hL : (evalExpr fuel c oracle assumed st lhs).toOne with
            | ok wL st1 =>
                rw [hL] at hEval
                dsimp only at hEval
                by_cases hz : wL.val = 0
                · simp only [hz, ↓reduceIte, ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                  rcases hEval with ⟨rfl, _⟩
                  rw [← clean_base_eq ty, hClean]; simp [SolType.clean]
                · simp only [hz, ↓reduceIte] at hEval
                  cases hR : (evalExpr fuel c oracle assumed st1 rhs).toOne with
                  | ok wR st2 =>
                      rw [hR] at hEval
                      simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                      rcases hEval with ⟨rfl, _⟩
                      rw [← clean_base_eq ty, hClean]; exact solType_clean_wordOfBool _
                  | rev _ _ => rw [hR] at hEval; cases hEval
                  | outOfFuel => rw [hR] at hEval; cases hEval
            | rev _ _ => rw [hL] at hEval; cases hEval
            | outOfFuel => rw [hL] at hEval; cases hEval
        | logOr =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr_logOr] at hEval
            cases hL : (evalExpr fuel c oracle assumed st lhs).toOne with
            | ok wL st1 =>
                rw [hL] at hEval
                dsimp only at hEval
                by_cases hnz : wL.val ≠ 0
                · rw [if_pos hnz] at hEval
                  simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                  rcases hEval with ⟨rfl, _⟩
                  rw [← clean_base_eq ty, hClean]
                  exact solType_clean_wordOfBool true
                · rw [if_neg hnz] at hEval
                  cases hR : (evalExpr fuel c oracle assumed st1 rhs).toOne with
                  | ok wR st2 =>
                      rw [hR] at hEval
                      simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                      rcases hEval with ⟨rfl, _⟩
                      rw [← clean_base_eq ty, hClean]; exact solType_clean_wordOfBool _
                  | rev _ _ => rw [hR] at hEval; cases hEval
                  | outOfFuel => rw [hR] at hEval; cases hEval
            | rev _ _ => rw [hL] at hEval; cases hEval
            | outOfFuel => rw [hL] at hEval; cases hEval
        | eq | neq | lt | le | gt | ge =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr_binOp_eager (by decide) (by decide)] at hEval
            cases hL : (evalExpr fuel c oracle assumed st lhs).toOne with
            | ok wL st1 =>
                rw [hL] at hEval; dsimp only at hEval
                cases hR : (evalExpr fuel c oracle assumed st1 rhs).toOne with
                | ok wR st2 =>
                    rw [hR] at hEval; dsimp only at hEval
                    split at hEval
                    · rename_i res hB
                      simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                      rcases hEval with ⟨rfl, _⟩
                      rw [← clean_base_eq ty, hClean]
                      exact evalPureBinOp_clean_bool (by simp) hB
                    · cases hEval
                | rev _ _ => rw [hR] at hEval; cases hEval
                | outOfFuel => rw [hR] at hEval; cases hEval
            | rev _ _ => rw [hL] at hEval; cases hEval
            | outOfFuel => rw [hL] at hEval; cases hEval
        | add | sub | mul | div | mod | exp | bitAnd | bitOr | bitXor | shl | shr =>
            replace hClean := solType_beq_eq hClean
            rw [evalExpr_binOp_eager (by decide) (by decide)] at hEval
            cases hL : (evalExpr fuel c oracle assumed st lhs).toOne with
            | ok wL st1 =>
                rw [hL] at hEval; dsimp only at hEval
                cases hR : (evalExpr fuel c oracle assumed st1 rhs).toOne with
                | ok wR st2 =>
                    rw [hR] at hEval; dsimp only at hEval
                    split at hEval
                    · rename_i res hB
                      simp only [ExprOutcome.toOne_ok_singleton, ExprWordOutcome.ok.injEq] at hEval
                      rcases hEval with ⟨rfl, _⟩
                      rw [solType_clean_eq_of_base_eq hClean.symm]
                      exact evalPureBinOp_clean_ty (by simp) hB
                    · cases hEval
                | rev _ _ => rw [hR] at hEval; cases hEval
                | outOfFuel => rw [hR] at hEval; cases hEval
            | rev _ _ => rw [hL] at hEval; cases hEval
            | outOfFuel => rw [hL] at hEval; cases hEval
    | env _ | erc7201Root _ _ | topSlot _ _ | mapIndex _ _ _ _ | structFieldSlot _ _ _
    | cond _ _ _ | internalCall _ _ _ | assumedExpr _ _ _ =>
        cases hClean

theorem matchCleanedExpr_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {st st1 : SolState} {dSt : DenoteState}
    {ty : SolType} {sExpr : SolExpr} {vRaw cand : Expr} {w : Word}
    (hMatch : matchCleanedExpr ty sExpr vRaw cand = true)
    (hSol : (evalExpr fuel c oracle assumed st sExpr).toOne = .ok w st1)
    (hVer : Denote.evalExpr oracle fields dSt vRaw = some w.val) :
    Denote.evalExpr oracle fields dSt cand = some (ty.clean w).val := by
  unfold matchCleanedExpr at hMatch
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hClean, hEq⟩ | hEq
  · rw [exprEq_eq cand hEq, solExprAlwaysCleanFor_sound hClean hSol]
    exact hVer
  · rw [exprEq_eq cand hEq]
    exact cleanVerityExpr_evalExpr ty hVer

theorem solExprStatePreserving_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ (e : SolExpr), solExprStatePreserving e = true →
      ∀ {st st1 : SolState} {vals : List Word},
        evalExpr fuel c oracle assumed st e = .ok vals st1 → st1 = st
  | .lit _ _, _, st, st1, vals, h | .var _ _, _, st, st1, vals, h
  | .immutable _ _, _, st, st1, vals, h | .env _, _, st, st1, vals, h
  | .erc7201Root _ _, _, st, st1, vals, h | .topSlot _ _, _, st, st1, vals, h => by
      rw [evalExpr] at h; injection h with _ hSt; exact hSt.symm
  | .structFieldSlot b _ _, hPres, st, st1, vals, h => by
      rw [evalExpr] at h
      cases hB : evalExpr fuel c oracle assumed st b with
      | ok ws stB =>
          cases ws with
          | cons w rest =>
              cases rest with
              | nil =>
                  rw [hB, ExprOutcome.toOne_ok_singleton] at h
                  injection h with _ hSt
                  exact hSt.symm.trans (solExprStatePreserving_sound b hPres hB)
              | cons _ _ => rw [hB] at h; cases h
          | nil => rw [hB] at h; cases h
      | rev _ _ => rw [hB] at h; cases h
      | outOfFuel => rw [hB] at h; cases h
  | .storageRead s _ _, hPres, st, st1, vals, h => by
      rw [evalExpr] at h
      cases hS : evalExpr fuel c oracle assumed st s with
      | ok ws stS =>
          cases ws with
          | cons w rest =>
              cases rest with
              | nil =>
                  rw [hS, ExprOutcome.toOne_ok_singleton] at h
                  injection h with _ hSt
                  exact hSt.symm.trans (solExprStatePreserving_sound s hPres hS)
              | cons _ _ => rw [hS] at h; cases h
          | nil => rw [hS] at h; cases h
      | rev _ _ => rw [hS] at h; cases h
      | outOfFuel => rw [hS] at h; cases h
  | .mapIndex b k _ _, hPres, st, st1, vals, h => by
      simp only [solExprStatePreserving, Bool.and_eq_true] at hPres
      rw [evalExpr] at h
      cases hB : evalExpr fuel c oracle assumed st b with
      | ok wsB stB =>
          cases wsB with
          | cons wB restB =>
              cases restB with
              | nil =>
                  rw [hB, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                  cases hK : evalExpr fuel c oracle assumed stB k with
                  | ok wsK stK =>
                      cases wsK with
                      | cons wK restK =>
                          cases restK with
                          | nil =>
                              rw [hK, ExprOutcome.toOne_ok_singleton] at h
                              injection h with _ hSt
                              exact hSt.symm.trans ((solExprStatePreserving_sound k hPres.2 hK).trans
                                (solExprStatePreserving_sound b hPres.1 hB))
                          | cons _ _ => rw [hK] at h; cases h
                      | nil => rw [hK] at h; cases h
                  | rev _ _ => rw [hK] at h; cases h
                  | outOfFuel => rw [hK] at h; cases h
              | cons _ _ => rw [hB] at h; cases h
          | nil => rw [hB] at h; cases h
      | rev _ _ => rw [hB] at h; cases h
      | outOfFuel => rw [hB] at h; cases h
  | .unOp op ty checked a, hPres, st, st1, vals, h => by
      rw [evalExpr] at h
      cases hA : evalExpr fuel c oracle assumed st a with
      | ok ws stA =>
          cases ws with
          | cons w rest =>
              cases rest with
              | nil =>
                  rw [hA, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                  cases hU : evalPureUnOp op ty (checked && !stA.inUnchecked) w with
                  | ok _ =>
                      rw [hU] at h
                      injection h with _ hSt
                      exact hSt.symm.trans (solExprStatePreserving_sound a hPres hA)
                  | error _ => rw [hU] at h; cases h
              | cons _ _ => rw [hA] at h; cases h
          | nil => rw [hA] at h; cases h
      | rev _ _ => rw [hA] at h; cases h
      | outOfFuel => rw [hA] at h; cases h
  | .cast fromTy toTy a, hPres, st, st1, vals, h => by
      rw [evalExpr] at h
      cases hA : evalExpr fuel c oracle assumed st a with
      | ok ws stA =>
          cases ws with
          | cons w rest =>
              cases rest with
              | nil =>
                  rw [hA, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                  cases hC : evalCast fromTy toTy w with
                  | ok _ =>
                      rw [hC] at h
                      injection h with _ hSt
                      exact hSt.symm.trans (solExprStatePreserving_sound a hPres hA)
                  | error _ => rw [hC] at h; cases h
              | cons _ _ => rw [hA] at h; cases h
          | nil => rw [hA] at h; cases h
      | rev _ _ => rw [hA] at h; cases h
      | outOfFuel => rw [hA] at h; cases h
  | .binOp op ty checked l r, hPres, st, st1, vals, h => by
      simp only [solExprStatePreserving, Bool.and_eq_true] at hPres
      cases op with
      | logAnd =>
          rw [evalExpr_logAnd] at h
          cases hL : evalExpr fuel c oracle assumed st l with
          | ok wsL stL =>
              cases wsL with
              | cons wL restL =>
                  cases restL with
                  | nil =>
                      rw [hL, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                      by_cases hz : wL.val = 0
                      · simp only [hz, ↓reduceIte, ExprOutcome.ok.injEq] at h
                        exact h.2.symm.trans (solExprStatePreserving_sound l hPres.1 hL)
                      · simp only [hz, ↓reduceIte] at h
                        cases hR : evalExpr fuel c oracle assumed stL r with
                        | ok wsR stR =>
                            cases wsR with
                            | cons wR restR =>
                                cases restR with
                                | nil =>
                                    rw [hR, ExprOutcome.toOne_ok_singleton] at h
                                    injection h with _ hSt
                                    exact hSt.symm.trans ((solExprStatePreserving_sound r hPres.2 hR).trans
                                      (solExprStatePreserving_sound l hPres.1 hL))
                                | cons _ _ => rw [hR] at h; cases h
                            | nil => rw [hR] at h; cases h
                        | rev _ _ => rw [hR] at h; cases h
                        | outOfFuel => rw [hR] at h; cases h
                  | cons _ _ => rw [hL] at h; cases h
              | nil => rw [hL] at h; cases h
          | rev _ _ => rw [hL] at h; cases h
          | outOfFuel => rw [hL] at h; cases h
      | logOr =>
          rw [evalExpr_logOr] at h
          cases hL : evalExpr fuel c oracle assumed st l with
          | ok wsL stL =>
              cases wsL with
              | cons wL restL =>
                  cases restL with
                  | nil =>
                      rw [hL, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                      by_cases hnz : wL.val ≠ 0
                      · rw [if_pos hnz] at h
                        injection h with _ hSt
                        exact hSt.symm.trans (solExprStatePreserving_sound l hPres.1 hL)
                      · rw [if_neg hnz] at h
                        cases hR : evalExpr fuel c oracle assumed stL r with
                        | ok wsR stR =>
                            cases wsR with
                            | cons wR restR =>
                                cases restR with
                                | nil =>
                                    rw [hR, ExprOutcome.toOne_ok_singleton] at h
                                    injection h with _ hSt
                                    exact hSt.symm.trans ((solExprStatePreserving_sound r hPres.2 hR).trans
                                      (solExprStatePreserving_sound l hPres.1 hL))
                                | cons _ _ => rw [hR] at h; cases h
                            | nil => rw [hR] at h; cases h
                        | rev _ _ => rw [hR] at h; cases h
                        | outOfFuel => rw [hR] at h; cases h
                  | cons _ _ => rw [hL] at h; cases h
              | nil => rw [hL] at h; cases h
          | rev _ _ => rw [hL] at h; cases h
          | outOfFuel => rw [hL] at h; cases h
      | add | sub | mul | div | mod | exp | bitAnd | bitOr | bitXor | shl | shr
      | eq | neq | lt | le | gt | ge =>
          rw [evalExpr_binOp_eager (by decide) (by decide)] at h
          cases hL : evalExpr fuel c oracle assumed st l with
          | ok wsL stL =>
              cases wsL with
              | cons wL restL =>
                  cases restL with
                  | nil =>
                      rw [hL, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                      cases hR : evalExpr fuel c oracle assumed stL r with
                      | ok wsR stR =>
                          cases wsR with
                          | cons wR restR =>
                              cases restR with
                              | nil =>
                                  rw [hR, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                                  split at h
                                  · injection h with _ hSt
                                    exact hSt.symm.trans ((solExprStatePreserving_sound r hPres.2 hR).trans
                                      (solExprStatePreserving_sound l hPres.1 hL))
                                  · cases h
                              | cons _ _ => rw [hR] at h; cases h
                          | nil => rw [hR] at h; cases h
                      | rev _ _ => rw [hR] at h; cases h
                      | outOfFuel => rw [hR] at h; cases h
                  | cons _ _ => rw [hL] at h; cases h
              | nil => rw [hL] at h; cases h
          | rev _ _ => rw [hL] at h; cases h
          | outOfFuel => rw [hL] at h; cases h
  | .cond cd t f, hPres, st, st1, vals, h => by
      simp only [solExprStatePreserving, Bool.and_eq_true] at hPres
      rw [evalExpr_cond] at h
      cases hC : evalExpr fuel c oracle assumed st cd with
      | ok wsC stC =>
          cases wsC with
          | cons wC restC =>
              cases restC with
              | nil =>
                  rw [hC, ExprOutcome.toOne_ok_singleton] at h; dsimp only at h
                  by_cases hnz : wC.val ≠ 0
                  · rw [if_pos hnz] at h
                    exact (solExprStatePreserving_sound t hPres.1.2 h).trans
                      (solExprStatePreserving_sound cd hPres.1.1 hC)
                  · rw [if_neg hnz] at h
                    exact (solExprStatePreserving_sound f hPres.2 h).trans
                      (solExprStatePreserving_sound cd hPres.1.1 hC)
              | cons _ _ => rw [hC] at h; cases h
          | nil => rw [hC] at h; cases h
      | rev _ _ => rw [hC] at h; cases h
      | outOfFuel => rw [hC] at h; cases h
  | .internalCall _ _ _, hPres, _, _, _, _ | .assumedExpr _ _ _, hPres, _, _, _, _ => by
      cases hPres

theorem exprAlwaysEvaluates_sound (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState) :
    ∀ (e : Expr), exprAlwaysEvaluates e = true → ∃ v, Denote.evalExpr oracle fields dState e = some v := by
  intro e h
  cases e with
  | literal _ | param _ | localVar _ | immutable _
  | caller | contractAddress | txOrigin | chainid | msgValue
  | selfBalance | blockTimestamp | blockNumber | blobbasefee
  | baseFee | gasPrice | calldatasize | returndataSize => exact ⟨_, rfl⟩
  | mload a | tload a | calldataload a | extcodesize a
  | bitNot a | logicalNot a =>
      rcases exprAlwaysEvaluates_sound oracle fields dState a h with ⟨va, hva⟩
      exact ⟨_, by unfold Denote.evalExpr; rw [hva]; rfl⟩
  | keccak256 a b | add a b | sub a b | mul a b | div a b | sdiv a b
  | mod a b | smod a b | bitAnd a b | bitOr a b | bitXor a b
  | shl a b | shr a b | sar a b | byte a b | signextend a b
  | eq a b | ge a b | gt a b | sgt a b | lt a b | slt a b | le a b
  | logicalAnd a b | logicalOr a b | min a b | max a b
  | ceilDiv a b | wMulDown a b | wDivUp a b =>
      simp only [exprAlwaysEvaluates, Bool.and_eq_true] at h
      rcases exprAlwaysEvaluates_sound oracle fields dState a h.1 with ⟨va, hva⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState b h.2 with ⟨vb, hvb⟩
      exact ⟨_, by unfold Denote.evalExpr; rw [hva, hvb]; rfl⟩
  | ite a b c =>
      simp only [exprAlwaysEvaluates, Bool.and_eq_true] at h
      rcases exprAlwaysEvaluates_sound oracle fields dState a h.1.1 with ⟨va, hva⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState b h.1.2 with ⟨vb, hvb⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState c h.2 with ⟨vc, hvc⟩
      exact ⟨if va != 0 then vb else vc, by
        unfold Denote.evalExpr; rw [hva, hvb, hvc]; dsimp only [bind, Option.bind]; split <;> rfl⟩
  | mulDivDown a b c | mulDivUp a b c =>
      simp only [exprAlwaysEvaluates, Bool.and_eq_true] at h
      rcases exprAlwaysEvaluates_sound oracle fields dState a h.1.1 with ⟨va, hva⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState b h.1.2 with ⟨vb, hvb⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState c h.2 with ⟨vc, hvc⟩
      exact ⟨_, by unfold Denote.evalExpr; rw [hva, hvb, hvc]; rfl⟩
  | externalCall name args =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases h; done)
      simp only [exprAlwaysEvaluates, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, ha⟩, hb⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState a ha with ⟨va, hva⟩
      rcases exprAlwaysEvaluates_sound oracle fields dState b hb with ⟨vb, hvb⟩
      exact ⟨((Verity.Core.Uint256.ofNat va).powEff (Verity.Core.Uint256.ofNat vb)).val, by
        unfold Denote.evalExpr; simp [hva, hvb]⟩
  | _ => cases h

theorem evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals
    {oracle : DenoteOracle} {fields : List Field} {d1 d2 : DenoteState}
    {writtenVars : List String}
    (hSender : d2.world.sender.val = d1.world.sender.val)
    (hThis : d2.world.thisAddress.val = d1.world.thisAddress.val)
    (hOrigin : d2.world.txOrigin.val = d1.world.txOrigin.val)
    (hChain : d2.world.chainId.val = d1.world.chainId.val)
    (hVal : d2.world.msgValue.val = d1.world.msgValue.val)
    (hTs : d2.world.blockTimestamp.val = d1.world.blockTimestamp.val)
    (hBn : d2.world.blockNumber.val = d1.world.blockNumber.val)
    (hBase : d2.world.baseFee.val = d1.world.baseFee.val)
    (hGas : d2.world.gasPrice.val = d1.world.gasPrice.val)
    (hImm : ∀ name, (d2.immutable name).val = (d1.immutable name).val)
    (hBind : ∀ name, writtenVars.contains name = false →
      Denote.lookupValue d2.bindings name = Denote.lookupValue d1.bindings name) :
    ∀ (e : Expr), exprOnlyEnvAndUnwrittenLocals writtenVars e = true →
      Denote.evalExpr oracle fields d2 e = Denote.evalExpr oracle fields d1 e := by
  intro e h
  cases e with
  | literal _ => rfl
  | immutable name => exact congrArg some (hImm name)
  | caller => exact congrArg some hSender
  | contractAddress => exact congrArg some hThis
  | txOrigin => exact congrArg some hOrigin
  | chainid => exact congrArg some hChain
  | msgValue => exact congrArg some hVal
  | blockTimestamp => exact congrArg some hTs
  | blockNumber => exact congrArg some hBn
  | baseFee => exact congrArg some hBase
  | gasPrice => exact congrArg some hGas
  | localVar name | param name =>
      simp only [exprOnlyEnvAndUnwrittenLocals, Bool.not_eq_true'] at h
      exact congrArg some (hBind name h)
  | bitNot a | logicalNot a =>
      have ihA := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind a h
      conv => lhs; unfold Denote.evalExpr
      conv => rhs; unfold Denote.evalExpr
      rw [ihA]
  | add a b | sub a b | mul a b | div a b | sdiv a b
  | mod a b | smod a b | bitAnd a b | bitOr a b | bitXor a b
  | shl a b | shr a b | sar a b | byte a b | signextend a b
  | eq a b | ge a b | gt a b | sgt a b | lt a b | slt a b | le a b
  | logicalAnd a b | logicalOr a b | min a b | max a b
  | ceilDiv a b | wMulDown a b | wDivUp a b =>
      simp only [exprOnlyEnvAndUnwrittenLocals, Bool.and_eq_true] at h
      have ihA := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind a h.1
      have ihB := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind b h.2
      conv => lhs; unfold Denote.evalExpr
      conv => rhs; unfold Denote.evalExpr
      rw [ihA, ihB]
  | ite a b c | mulDivDown a b c | mulDivUp a b c =>
      simp only [exprOnlyEnvAndUnwrittenLocals, Bool.and_eq_true] at h
      have ihA := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind a h.1.1
      have ihB := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind b h.1.2
      have ihC := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind c h.2
      conv => lhs; unfold Denote.evalExpr
      conv => rhs; unfold Denote.evalExpr
      rw [ihA, ihB, ihC]
  | externalCall name args =>
      rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases h; done)
      simp only [exprOnlyEnvAndUnwrittenLocals, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, ha⟩, hb⟩
      have ihA := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind a ha
      have ihB := evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (oracle := oracle) (fields := fields)
        hSender hThis hOrigin hChain hVal hTs hBn hBase hGas hImm hBind b hb
      unfold Denote.evalExpr; simp [ihA, ihB]
  | _ => cases h

theorem exprPreservedAcrossStmts_sound
    {oracle : DenoteOracle} {fields : List Field} {d1 d2 : DenoteState}
    {txEnv : SolTxEnv} {stmts : List Stmt} {vExpr : Expr}
    (hPres : exprPreservedAcrossStmts stmts vExpr = true)
    (hExec : Denote.execStmtList oracle fields d1 stmts = .continue d2)
    (hTx1 : TxEnvAligned txEnv d1)
    (hTx2 : TxEnvAligned txEnv d2) :
    Denote.evalExpr oracle fields d2 vExpr = Denote.evalExpr oracle fields d1 vExpr := by
  unfold exprPreservedAcrossStmts at hPres
  simp only [Bool.or_eq_true] at hPres
  rcases hPres with hEmpty | hOnly
  · cases stmts with
    | nil =>
        simp only [Proofs.ControlFlow.execStmtList_nil, StmtOutcome.continue.injEq] at hExec
        subst hExec; rfl
    | cons _ _ => cases hEmpty
  · refine evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals
      (hTx2.msgSender_eq.symm.trans hTx1.msgSender_eq)
      (hTx2.thisAddress_eq.symm.trans hTx1.thisAddress_eq)
      (hTx2.txOrigin_eq.symm.trans hTx1.txOrigin_eq)
      (hTx2.chainId_eq.symm.trans hTx1.chainId_eq)
      (hTx2.msgValue_eq.symm.trans hTx1.msgValue_eq)
      (hTx2.blockTimestamp_eq.symm.trans hTx1.blockTimestamp_eq)
      (hTx2.blockNumber_eq.symm.trans hTx1.blockNumber_eq)
      (hTx2.baseFee_eq.symm.trans hTx1.baseFee_eq)
      (hTx2.gasPrice_eq.symm.trans hTx1.gasPrice_eq)
      (fun n => (hTx2.immutables_eq n).symm.trans (hTx1.immutables_eq n))
      (fun name hNotC => ?_) vExpr hOnly
    have hNotMem : name ∉ stmtListAssignedVars stmts := by
      intro hMem
      have := List.contains_iff_mem.mpr hMem
      rw [this] at hNotC; cases hNotC
    exact execStmtList_preserves_unwritten_binding hNotMem hExec

theorem listNoDupStrings_sound :
    ∀ {xs : List String}, listNoDupStrings xs = true →
      ∀ i (hi : i < xs.length) j (hj : j < i), xs[j] ≠ xs[i]
  | [], _, i, hi, _, _ => by cases hi
  | x :: xs, h, i, hi, j, hj => by
      simp only [listNoDupStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
      cases i with
      | zero => cases hj
      | succ i' =>
          cases j with
          | zero =>
              intro hEq
              have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
              have hMem : x ∈ xs := by
                have hm := List.getElem_mem hi'
                change (x :: xs)[0] = (x :: xs)[i' + 1] at hEq
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
                rw [hEq]; exact hm
              have hC := List.contains_iff_mem.mpr hMem
              rw [hC] at h; cases h.1
          | succ j' =>
              exact listNoDupStrings_sound h.2 i' (Nat.lt_of_succ_lt_succ hi) j'
                (Nat.lt_of_succ_lt_succ hj)

theorem noDupNonEmptySolParams_sound :
    ∀ {ps : List SolParam}, noDupNonEmptySolParams ps = true →
      ∀ i (hi : i < ps.length), ps[i].name.isEmpty = false →
        ∀ j (hj : j < i), ps[j].name.isEmpty = false → ps[j].name ≠ ps[i].name
  | [], _, i, hi, _, _, _, _ => by cases hi
  | p :: ps, h, i, hi, hiNe, j, hj, hjNe => by
      simp only [noDupNonEmptySolParams, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
      cases i with
      | zero => cases hj
      | succ i' =>
          cases j with
          | zero =>
              rcases h.1 with hEmp | hAll
              · simp [hEmp] at hjNe
              · have hi' : i' < ps.length := Nat.lt_of_succ_lt_succ hi
                have hQ := hAll ps[i'] (List.getElem_mem hi')
                simp only [Bool.or_eq_true, bne_iff_ne] at hQ
                rcases hQ with hEmpI | hNe
                · simp [hEmpI] at hiNe
                · exact Ne.symm hNe
          | succ j' =>
              exact noDupNonEmptySolParams_sound h.2 i' (Nat.lt_of_succ_lt_succ hi) hiNe
                j' (Nat.lt_of_succ_lt_succ hj) hjNe

theorem expectedParamBindings_toLocalMap :
    ∀ (ps : List SolParam) (vs : List String),
      noDupNonEmptySolParams ps = true →
      (expectedParamBindings ps vs).toLocalMap = paramsLocalMap LocalMap.empty ps vs
  | [], _, _ => rfl
  | p :: ps, [], _ => by
      unfold expectedParamBindings paramsLocalMap
      rfl
  | p :: ps, v :: vs, hNoDup => by
      simp only [noDupNonEmptySolParams, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hNoDup
      unfold expectedParamBindings paramsLocalMap
      by_cases hEmp : p.name.isEmpty
      · simp only [hEmp, ↓reduceIte]
        exact expectedParamBindings_toLocalMap ps vs hNoDup.2
      · simp only [hEmp, Bool.false_eq_true, ↓reduceIte]
        have hNotInTail : ∀ q ∈ ps, q.name ≠ p.name := by
          intro q hq hEq
          rcases hNoDup.1 with hE | hAll
          · exact hEmp hE
          · have hQ := hAll q hq
            simp only [Bool.or_eq_true, bne_iff_ne] at hQ
            rcases hQ with hQE | hNe
            · rw [hEq] at hQE; exact hEmp hQE
            · exact hNe hEq
        funext s
        have hRec := congrFun (expectedParamBindings_toLocalMap ps vs hNoDup.2) s
        simp only [LocalBindings.toLocalMap, LocalBindings.lookup_cons]
        by_cases hEq : s = p.name
        · subst hEq
          simp only [↓reduceIte]
          -- Show `paramsLocalMap (LocalMap.empty.insert p.name v) ps vs p.name = some v`
          suffices ∀ (m : LocalMap) (qs : List SolParam) (ws : List String),
              (∀ q ∈ qs, q.name ≠ p.name) → paramsLocalMap m qs ws p.name = m p.name by
            rw [this _ ps vs hNotInTail, LocalMap.insert_same]
          intro m qs
          induction qs generalizing m with
          | nil => intro ws _; cases ws <;> rfl
          | cons q qs ih =>
              intro ws hN
              cases ws with
              | nil => rfl
              | cons w ws =>
                  unfold paramsLocalMap
                  by_cases hQE : q.name.isEmpty
                  · simp only [hQE, ↓reduceIte]
                    exact ih m ws (fun r hr => hN r (List.Mem.tail q hr))
                  · simp only [hQE, Bool.false_eq_true, ↓reduceIte]
                    rw [ih _ ws (fun r hr => hN r (List.Mem.tail q hr))]
                    exact LocalMap.insert_other m w (Ne.symm (hN q (List.Mem.head qs)))
        · simp only [hEq, ↓reduceIte]
          rw [← LocalBindings.toLocalMap, hRec]
          suffices ∀ (m₁ m₂ : LocalMap) (qs : List SolParam) (ws : List String),
              m₁ s = m₂ s → paramsLocalMap m₁ qs ws s = paramsLocalMap m₂ qs ws s by
            exact this LocalMap.empty (LocalMap.empty.insert p.name v) ps vs
              (by simp [LocalMap.insert_other, hEq])
          intro m₁ m₂ qs
          induction qs generalizing m₁ m₂ with
          | nil => intro ws hM; cases ws <;> exact hM
          | cons q qs ih =>
              intro ws hM
              cases ws with
              | nil => exact hM
              | cons w ws =>
                  unfold paramsLocalMap
                  by_cases hQE : q.name.isEmpty
                  · simp only [hQE, ↓reduceIte]; exact ih m₁ m₂ ws hM
                  · simp only [hQE, Bool.false_eq_true, ↓reduceIte]
                    refine ih _ _ ws ?_
                    by_cases hs : s = q.name
                    · subst hs; simp
                    · simp [hs, hM]

/-! ### Helper for `NarrowArith` literal transfer -/

theorem clean_lit_eval_helper (oracle : DenoteOracle) (fields : List Field) (ty : SolType)
    (w0 : Word) :
    ∀ (w : Word) (dSt : DenoteState),
      Denote.evalExpr oracle fields dSt (.literal (ty.clean w0).val) = some w.val →
      Denote.evalExpr oracle fields dSt (.literal (ty.clean w0).val) = some (ty.clean w).val := by
  intro w dSt hEv
  have hVal : w.val = (ty.clean w0).val := by
    simp only [Denote.evalExpr, Option.some.injEq] at hEv
    rw [wordNormalize_eq_of_lt (ty.clean w0).isLt] at hEv
    exact hEv.symm
  have hW : w = ty.clean w0 := Fin.ext hVal
  rw [hW, solType_clean_idempotent]
  exact evalExpr_literal_of_lt oracle fields dSt (ty.clean w0).isLt

/-! ## 3. Per-Constructor Soundness Lemmas for `ExprCert` -/

theorem verifyExpr_lit_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    (h : (match sExpr, vExprs with
      | .lit val ty, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal (ty.clean val).val)
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case lit val ty =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            rcases h with ⟨rfl, hEq⟩
            rw [exprEq_eq vExpr hEq]
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rw [evalExpr]
            refine ⟨ty.clean val, rfl, rfl, rfl, rfl, dState, rfl, hRef, ?_⟩
            simp [Denote.evalExpr, wordNormalize_eq_of_lt (ty.clean val).isLt]

theorem verifyExpr_var_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    {verName : String} {cleaned : Bool}
    (h : (match sExpr, vExprs with
      | .var solName ty, [vExpr] =>
          vPre.isEmpty && lmap.lookup solName == some verName &&
          if !cleaned then
            tyIsIdentityClean ty &&
            (exprEq vExpr (.localVar verName) || exprEq vExpr (.param verName))
          else
            exprEq vExpr (cleanVerityExpr ty (.localVar verName)) ||
            exprEq vExpr (cleanVerityExpr ty (.param verName))
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case var solName ty =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
            rcases h with ⟨⟨rfl, hLook⟩, hRest⟩
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rw [evalExpr]
            have hLoc : (sState.exec.getLocal solName).val = Denote.lookupValue dState.bindings verName :=
              hRef.locals_eq solName verName hLook
            have hEvalLoc : Denote.evalExpr oracle fields dState (.localVar verName) =
                some (sState.exec.getLocal solName).val := by
              simp [Denote.evalExpr, hLoc]
            have hEvalParam : Denote.evalExpr oracle fields dState (.param verName) =
                some (sState.exec.getLocal solName).val := by
              simp [Denote.evalExpr, hLoc]
            refine ⟨ty.clean (sState.exec.getLocal solName), rfl, rfl, rfl, rfl, dState, rfl, hRef, ?_⟩
            cases cleaned with
            | false =>
                simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hRest
                rw [tyIsIdentityClean_sound hRest.1]
                rcases hRest.2 with hEq | hEq
                · rw [exprEq_eq vExpr hEq]; exact hEvalLoc
                · rw [exprEq_eq vExpr hEq]; exact hEvalParam
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hRest
                rcases hRest with hEq | hEq
                · rw [exprEq_eq vExpr hEq]; exact cleanVerityExpr_evalExpr ty hEvalLoc
                · rw [exprEq_eq vExpr hEq]; exact cleanVerityExpr_evalExpr ty hEvalParam

theorem verifyExpr_immutable_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    {cleaned : Bool}
    (h : (match sExpr, vExprs with
      | .immutable name ty, [vExpr] =>
          vPre.isEmpty &&
          if !cleaned then
            tyIsIdentityClean ty && exprEq vExpr (.immutable name)
          else
            exprEq vExpr (cleanVerityExpr ty (.immutable name))
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case immutable name ty =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            rcases h with ⟨rfl, hRest⟩
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rw [evalExpr]
            have hEv : Denote.evalExpr oracle fields dState (.immutable name) =
                some (sState.txEnv.immutables name).val := by
              simp [Denote.evalExpr, hRef.txEnv_aligned.immutables_eq name]
            refine ⟨ty.clean (sState.txEnv.immutables name), rfl, rfl, rfl, rfl, dState, rfl, hRef, ?_⟩
            cases cleaned with
            | false =>
                simp only [Bool.not_false, ↓reduceIte, Bool.and_eq_true] at hRest
                rw [tyIsIdentityClean_sound hRest.1, exprEq_eq vExpr hRest.2]
                exact hEv
            | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRest
                rw [exprEq_eq vExpr hRest]
                exact cleanVerityExpr_evalExpr ty hEv

theorem verifyExpr_env_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    (h : (match sExpr, vExprs with
      | .env v, [vExpr] => vPre.isEmpty && exprEq vExpr (solEnvVarToVerityExpr v)
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case env v =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            rcases h with ⟨rfl, hEq⟩
            rw [exprEq_eq vExpr hEq]
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rw [evalExpr]
            exact ⟨evalEnvVar sState.txEnv v, rfl, rfl, rfl, rfl, dState, rfl, hRef,
              evalEnvVar_refines_denote_of_txEnvAligned hRef.txEnv_aligned oracle fields v⟩

theorem verifyExpr_erc7201Root_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    (h : (match sExpr, vExprs with
      | .erc7201Root slotConst _, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal slotConst.val)
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case erc7201Root slotConst sName =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            rcases h with ⟨rfl, hEq⟩
            rw [exprEq_eq vExpr hEq]
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rcases erc7201Root_refines fuel c oracle assumed fields sState dState slotConst sName with ⟨hS, hV⟩
            rw [hS]
            exact ⟨slotConst, rfl, rfl, rfl, rfl, dState, rfl, hRef, hV⟩

theorem verifyExpr_topSlot_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    (h : (match sExpr, vExprs with
      | .topSlot slotConst _, [vExpr] => vPre.isEmpty && exprEq vExpr (.literal slotConst.val)
      | _, _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases sExpr <;> try cases h
  case topSlot slotConst ty =>
    cases vExprs with
    | nil => cases h
    | cons vExpr rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h
            rcases h with ⟨rfl, hEq⟩
            rw [exprEq_eq vExpr hEq]
            refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
            rcases topSlot_refines fuel c oracle assumed fields sState dState slotConst ty with ⟨hS, hV⟩
            rw [hS]
            exact ⟨slotConst, rfl, rfl, rfl, rfl, dState, rfl, hRef, hV⟩

theorem verifyExpr_structFieldSlot_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    {baseSol : SolExpr} {wordOffset : Nat} {ty : SolType} {vExpr : Expr}
    {explicitAddZero : Bool}
    (hS : sExpr = .structFieldSlot baseSol wordOffset ty)
    (hV : vExprs = [vExpr])
    (hCase :
      (wordOffset = 0 ∧ explicitAddZero = false ∧
        ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
          baseSol vPre [vExpr]) ∨
      (∃ vBase, vExpr = .add vBase (.literal wordOffset) ∧
        ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
          baseSol vPre [vBase])) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  subst hS hV
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  rcases hCase with ⟨rfl, _, hBase⟩ | ⟨vBase, rfl, hBase⟩
  · have hB := hBase.toOne sState dState hUnchk hRef
    cases hEval : (evalExpr fuel c oracle assumed sState baseSol).toOne with
    | ok slotW sSt1 =>
        rw [hEval] at hB
        rcases hB with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalB⟩
        rcases structFieldSlot_zero_refines ty hEval hEvalB with ⟨hSol, hVer⟩
        rw [hSol]
        refine ⟨slotW, rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalB⟩
    | rev bytes cp =>
        rw [hEval] at hB
        rw [evalExpr, hEval]; exact hB
    | outOfFuel =>
        rw [hEval] at hB; exact False.elim hB
  · have hB := hBase.toOne sState dState hUnchk hRef
    cases hEval : (evalExpr fuel c oracle assumed sState baseSol).toOne with
    | ok slotW sSt1 =>
        rw [hEval] at hB
        rcases hB with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalB⟩
        rcases structFieldSlot_add_refines wordOffset ty hEval hEvalB with ⟨hSol, hVer⟩
        rw [hSol]
        exact ⟨Word.ofNatModulo (slotW.val + wordOffset), rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, hVer⟩
    | rev bytes cp =>
        rw [hEval] at hB
        rw [evalExpr, hEval]; exact hB
    | outOfFuel =>
        rw [hEval] at hB; exact False.elim hB

theorem verifyExpr_mapIndex_none_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {baseSol keySol : SolExpr} {keyTy valTy : SolType}
    {basePre keyPre : List Stmt} {baseSlotExpr keyExpr : Expr} {slotTmp : String}
    (hDisj : lmap.toLocalMap.disjointTarget slotTmp)
    (hIndep : exprIndependentOfMemory baseSlotExpr = true)
    (hPres : exprPreservedAcrossStmts keyPre baseSlotExpr = true)
    (hBase : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      baseSol basePre [baseSlotExpr])
    (hKey : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      keySol keyPre [keyExpr]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.mapIndex baseSol keySol keyTy valTy)
      (basePre ++ keyPre ++ mappingSlotStmts slotTmp keyExpr baseSlotExpr)
      [.localVar slotTmp] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hB := hBase.toOne sState dState hUnchk hRef
  cases hEvalB : (evalExpr fuel c oracle assumed sState baseSol).toOne with
  | ok baseW sSt1 =>
      rw [hEvalB] at hB
      rcases hB with ⟨hAddr1, hTx1, hUn1, dSt1, hPreB, hRef1, hEvalBase⟩
      have hK' := hKey.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEvalK : (evalExpr fuel c oracle assumed sSt1 keySol).toOne with
      | ok keyW sSt2 =>
          rw [hEvalK] at hK'
          rcases hK' with ⟨hAddr2, hTx2, hUn2, dSt2, hPreK, hRef2, hEvalKey⟩
          have hBase2 : Denote.evalExpr oracle fields dSt2 baseSlotExpr = some baseW.val := by
            rw [exprPreservedAcrossStmts_sound hPres hPreK hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact hEvalBase
          rcases mapIndex_mstore_keccak_refines hK hM fields keyTy valTy
            hEvalB hPreB hEvalK hPreK hRef2 hBase2 hIndep hEvalKey hDisj with
            ⟨hSol, dSt', hExec, hRef', hEvalSlot⟩
          rw [hSol]
          exact ⟨Word.ofNatModulo (oracle.mappingSlot baseW.val keyW.val), rfl,
            hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, dSt', hExec, hRef', hEvalSlot⟩
      | rev bytes cp =>
          rw [hEvalK] at hK'
          rcases hK' with ⟨hRevK, hSnap⟩
          rw [evalExpr, hEvalB]; dsimp only; rw [hEvalK]
          rw [hAddr1] at hSnap
          rw [List.append_assoc, execStmtList_append_continue _ hPreB,
              execStmtList_append_revertWithData _ hRevK]
          exact ⟨rfl, hSnap⟩
      | outOfFuel =>
          rw [hEvalK] at hK'; exact False.elim hK'
  | rev bytes cp =>
      rw [hEvalB] at hB
      rcases hB with ⟨hRevB, hSnap⟩
      rw [evalExpr, hEvalB]
      rw [List.append_assoc, execStmtList_append_revertWithData _ hRevB]
      exact ⟨rfl, hSnap⟩
  | outOfFuel =>
      rw [hEvalB] at hB; exact False.elim hB

theorem verifyExpr_mapIndex_captured_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {baseSol keySol : SolExpr} {keyTy valTy : SolType}
    {basePre keyPre : List Stmt} {baseExpr keyExpr : Expr} {baseTmp slotTmp : String}
    (hDisjSlot : lmap.toLocalMap.disjointTarget slotTmp)
    (hDisjBase : lmap.toLocalMap.disjointTarget baseTmp)
    (hNotAssigned : (stmtListAssignedVars keyPre).contains baseTmp = false)
    (hBase : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      baseSol basePre [baseExpr])
    (hKey : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      keySol keyPre [keyExpr]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.mapIndex baseSol keySol keyTy valTy)
      (basePre ++ (.letVar baseTmp baseExpr :: keyPre) ++
        mappingSlotStmts slotTmp keyExpr (.localVar baseTmp))
      [.localVar slotTmp] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hB := hBase.toOne sState dState hUnchk hRef
  cases hEvalB : (evalExpr fuel c oracle assumed sState baseSol).toOne with
  | ok baseW sSt1 =>
      rw [hEvalB] at hB
      rcases hB with ⟨hAddr1, hTx1, hUn1, dSt1, hPreB, hRef1, hEvalBase⟩
      rcases deadTemp_letVar_preserves hRef1 hDisjBase hEvalBase with ⟨hLetBase, hRef1'⟩
      let dSt1' : DenoteState := { dSt1 with bindings := Denote.bindValue dSt1.bindings baseTmp baseW.val }
      have hK' := hKey.toOne sSt1 dSt1' (hUn1.trans hUnchk) hRef1'
      cases hEvalK : (evalExpr fuel c oracle assumed sSt1 keySol).toOne with
      | ok keyW sSt2 =>
          rw [hEvalK] at hK'
          rcases hK' with ⟨hAddr2, hTx2, hUn2, dSt2, hPreK, hRef2, hEvalKey⟩
          have hNotMem : baseTmp ∉ stmtListAssignedVars keyPre := by
            intro hMem
            have := List.contains_iff_mem.mpr hMem
            rw [this] at hNotAssigned; cases hNotAssigned
          have hPresBase : Denote.lookupValue dSt2.bindings baseTmp =
              Denote.lookupValue dSt1'.bindings baseTmp :=
            execStmtList_preserves_unwritten_binding hNotMem hPreK
          have hBaseVal : Denote.evalExpr oracle fields dSt2 (.localVar baseTmp) = some baseW.val := by
            simp only [Denote.evalExpr, hPresBase, dSt1', Proofs.ModularCalls.lookupValue_bindValue_same]
          have hPreB' : Denote.execStmtList oracle fields dState (basePre ++ [.letVar baseTmp baseExpr]) =
              .continue dSt1' := by
            rw [execStmtList_append_continue _ hPreB, Proofs.ControlFlow.execStmtList_singleton, hLetBase]
          have hKeyStmtsEq :
              basePre ++ (.letVar baseTmp baseExpr :: keyPre) ++
                mappingSlotStmts slotTmp keyExpr (.localVar baseTmp) =
              (basePre ++ [.letVar baseTmp baseExpr]) ++ keyPre ++
                mappingSlotStmts slotTmp keyExpr (.localVar baseTmp) := by
            simp [List.append_assoc]
          rw [hKeyStmtsEq]
          rcases mapIndex_mstore_keccak_refines hK hM fields keyTy valTy
            hEvalB hPreB' hEvalK hPreK hRef2 hBaseVal rfl hEvalKey hDisjSlot with
            ⟨hSol, dSt', hExec, hRef', hEvalSlot⟩
          rw [hSol]
          exact ⟨Word.ofNatModulo (oracle.mappingSlot baseW.val keyW.val), rfl,
            hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, dSt', hExec, hRef', hEvalSlot⟩
      | rev bytes cp =>
          rw [hEvalK] at hK'
          rcases hK' with ⟨hRevK, hSnap⟩
          rw [evalExpr, hEvalB]; dsimp only; rw [hEvalK]; dsimp only
          rw [hAddr1] at hSnap
          rw [List.append_assoc, execStmtList_append_continue _ hPreB,
              List.cons_append, Proofs.ControlFlow.execStmtList_cons, hLetBase]
          dsimp only
          rw [execStmtList_append_revertWithData _ hRevK]
          exact ⟨rfl, hSnap⟩
      | outOfFuel =>
          rw [hEvalK] at hK'; exact False.elim hK'
  | rev bytes cp =>
      rw [hEvalB] at hB
      rcases hB with ⟨hRevB, hSnap⟩
      rw [evalExpr, hEvalB]
      rw [List.append_assoc, execStmtList_append_revertWithData _ hRevB]
      exact ⟨rfl, hSnap⟩
  | outOfFuel =>
      rw [hEvalB] at hB; exact False.elim hB

private theorem ite_some_eq_some {α : Type} {b : Bool} {x y : α}
    (h : (if b then some x else none) = some y) : b = true ∧ x = y := by
  cases b
  · cases h
  · exact ⟨rfl, Option.some.inj h⟩

theorem extractStorageReadSlot?_sound
    {oracle : DenoteOracle} {fields : List Field} {rawField : String}
    {localMap : LocalMap} {errors : List ErrorDef}
    {sSt : SolState} {dSt : DenoteState} {initialWorld : Verity.ContractState}
    {ty : SolType} {cleaned : Bool} {vExpr vSlotExpr : Expr} {slotW : Word}
    (hRaw : HasRawStorageField fields rawField)
    (hRef : SolStateRefinesDenote localMap errors sSt dSt initialWorld)
    (hSlotVer : Denote.evalExpr oracle fields dSt vSlotExpr = some slotW.val)
    (hExt : extractStorageReadSlot? rawField ty cleaned vExpr = some vSlotExpr) :
    Denote.evalExpr oracle fields dSt vExpr = some (ty.clean (sSt.exec.sload slotW)).val := by
  have hRead : Denote.evalExpr oracle fields dSt (.storageArrayElement rawField vSlotExpr) =
      some (sSt.exec.sload slotW).val :=
    rawStorageRead_refines hRef hRaw hSlotVer
  unfold extractStorageReadSlot? at hExt
  cases cleaned with
  | false =>
      simp only [Bool.not_false, ↓reduceIte] at hExt
      split at hExt
      · rename_i hId
        cases vExpr <;> try cases hExt
        case storageArrayElement rf vS =>
          rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
          rw [beq_iff_eq.mp hRf, tyIsIdentityClean_sound hId]
          exact hRead
      · cases hExt
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
      rw [← clean_base_eq ty]
      generalize hB : ty.base = b at hExt ⊢
      have hNotUdvt : ∀ nm u, b ≠ .udvt nm u := by
        rw [← hB]; clear hExt hB
        induction ty with
        | udvt _ _ ih => exact ih
        | _ => intro _ _ h; cases h
      cases b with
      | uintN bits =>
          dsimp only at hExt
          by_cases hGe : 256 ≤ bits
          · rw [if_pos hGe] at hExt
            cases vExpr <;> try cases hExt
            case storageArrayElement rf vS =>
              rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
              rw [beq_iff_eq.mp hRf]
              simp [SolType.clean, hGe, hRead]
          · rw [if_neg hGe] at hExt
            cases vExpr <;> try cases hExt
            case bitAnd lhs mask =>
              cases lhs <;> try cases hExt
              case storageArrayElement rf vS =>
                rcases ite_some_eq_some hExt with ⟨hAnd, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
                rw [hAnd.1, exprEq_eq mask hAnd.2]
                exact clean_uintN_narrow_evalExpr (Nat.lt_of_not_ge hGe) hRead
      | intN bits =>
          dsimp only at hExt
          by_cases hR : 0 < bits ∧ bits < 256
          · rw [if_pos hR] at hExt
            cases vExpr <;> try cases hExt
            case signextend idx inner =>
              cases inner <;> try cases hExt
              case storageArrayElement rf vS =>
                rcases ite_some_eq_some hExt with ⟨hAnd, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
                rw [hAnd.1, exprEq_eq idx hAnd.2]
                exact clean_intN_narrow_evalExpr hR.1 hR.2 hRead
          · rw [if_neg hR] at hExt
            cases vExpr <;> try cases hExt
            case storageArrayElement rf vS =>
              rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
              rw [beq_iff_eq.mp hRf]
              simp [SolType.clean, hR, hRead]
      | address =>
          dsimp only at hExt
          cases vExpr <;> try cases hExt
          case bitAnd lhs mask =>
            cases lhs <;> try cases hExt
            case storageArrayElement rf vS =>
              rcases ite_some_eq_some hExt with ⟨hAnd, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
              rw [hAnd.1, exprEq_eq mask hAnd.2]
              exact clean_address_evalExpr hRead
      | bool =>
          dsimp only at hExt
          cases vExpr <;> try cases hExt
          case logicalNot e1 =>
            cases e1 <;> try cases hExt
            case logicalNot e2 =>
              cases e2 <;> try cases hExt
              case storageArrayElement rf vS =>
                rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
                rw [beq_iff_eq.mp hRf]
                exact clean_bool_not_not_evalExpr hRead
      | bytesN n =>
          dsimp only at hExt
          by_cases h32 : n = 32
          · subst h32
            simp only [beq_self_eq_true, ↓reduceIte] at hExt
            cases vExpr <;> try cases hExt
            case storageArrayElement rf vS =>
              rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
              rw [beq_iff_eq.mp hRf]
              simpa using hRead
          · have hB32 : (n == 32) = false := beq_eq_false_iff_ne.mpr h32
            rw [if_neg (by simp [hB32])] at hExt
            cases vExpr <;> try cases hExt
            case bitAnd lhs mask =>
              cases lhs <;> try cases hExt
              case storageArrayElement rf vS =>
                rcases ite_some_eq_some hExt with ⟨hAnd, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
                rw [hAnd.1, exprEq_eq mask hAnd.2]
                exact clean_bytesN_evalExpr hRead
      | udvt nm u => exact False.elim (hNotUdvt nm u rfl)
      | enumTy _ | storagePtr _ | opaqueDynamic _ =>
          dsimp only at hExt
          cases vExpr <;> try cases hExt
          case storageArrayElement rf vS =>
            rcases ite_some_eq_some hExt with ⟨hRf, rfl⟩
            rw [beq_iff_eq.mp hRf]
            simpa [SolType.clean] using hRead

theorem verifyExpr_storageReadUnpacked_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {rawField : String} {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat}
    {initialWorld : Verity.ContractState}
    {slotSol : SolExpr} {ty : SolType} {vPre : List Stmt} {vExpr vSlotExpr : Expr} {cleaned : Bool}
    (hRaw : HasRawStorageField fields rawField)
    (hExt : extractStorageReadSlot? rawField ty cleaned vExpr = some vSlotExpr)
    (hSlot : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      slotSol vPre [vSlotExpr]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.storageRead slotSol none ty) vPre [vExpr] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hS := hSlot.toOne sState dState hUnchk hRef
  cases hEvalS : (evalExpr fuel c oracle assumed sState slotSol).toOne with
  | ok slotW sSt1 =>
      rw [hEvalS] at hS
      rcases hS with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalSlot⟩
      rw [evalExpr, hEvalS]
      exact ⟨ty.clean (sSt1.exec.sload slotW), rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1,
        extractStorageReadSlot?_sound hRaw hRef1 hEvalSlot hExt⟩
  | rev bytes cp =>
      rw [hEvalS] at hS
      rw [evalExpr, hEvalS]; exact hS
  | outOfFuel =>
      rw [hEvalS] at hS; exact False.elim hS

private theorem ite_bool_some_eq {α : Type} {b : Bool} {opt : Option α} {y : α}
    (h : (if b then opt else none) = some y) : b = true ∧ opt = some y := by
  cases b
  · cases h
  · exact ⟨rfl, h⟩

theorem verifyExpr_storageReadPacked_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {rawField : String} {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat}
    {initialWorld : Verity.ContractState}
    {slotSol : SolExpr} {pb : PackedBits} {ty : SolType} {vPre : List Stmt}
    {vExpr vSlotExpr : Expr} {offsetZeroSimplified : Bool}
    (hRaw : HasRawStorageField fields rawField)
    (hExt : extractPackedReadSlot? rawField pb ty offsetZeroSimplified vExpr = some vSlotExpr)
    (hSlot : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      slotSol vPre [vSlotExpr]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.storageRead slotSol (some pb) ty) vPre [vExpr] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hS := hSlot.toOne sState dState hUnchk hRef
  cases hEvalS : (evalExpr fuel c oracle assumed sState slotSol).toOne with
  | ok slotW sSt1 =>
      rw [hEvalS] at hS
      rcases hS with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalSlot⟩
      rw [evalExpr, hEvalS]
      refine ⟨ty.clean (packedReadWord (sSt1.exec.sload slotW) (some pb)), rfl,
        hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
      -- Extract `packedBitsValid`, `offsetZeroSimplified`, and dispatch to `StorageLayout`
      unfold extractPackedReadSlot? at hExt
      split at hExt; · cases hExt
      rename_i hNotInvalid
      have hValid : Denote.packedBitsValid pb = true := by
        cases hV : Denote.packedBitsValid pb
        · exfalso; apply hNotInvalid; simp [hV]
        · rfl
      split at hExt; · cases hExt
      rename_i hNotBadOff
      have hOffZero : offsetZeroSimplified = true → pb.offset = 0 := by
        intro hOZ
        exact Classical.byContradiction fun hNe => by
          apply hNotBadOff
          simp [hOZ, bne_iff_ne, hNe]
      have hCoreEval : ∀ core,
          (if offsetZeroSimplified then
            match core with
            | .storageArrayElement rf vS => if rf == rawField then some vS else none
            | _ => none
          else
            match core with
            | .shr off (.storageArrayElement rf vS) =>
                if rf == rawField && exprEq off (.literal pb.offset) then some vS else none
            | _ => none) = some vSlotExpr →
          pb.width < 256 →
          Denote.evalExpr oracle fields dSt1 (.bitAnd core (.literal (2 ^ pb.width - 1))) =
            some (packedReadWord (sSt1.exec.sload slotW) (some pb)).val := by
        intro core hMC hWlt
        cases offsetZeroSimplified with
        | true =>
            have hOff0 := hOffZero rfl
            simp only [↓reduceIte] at hMC
            cases core <;> try cases hMC
            case storageArrayElement rf vS =>
              rcases ite_some_eq_some hMC with ⟨hRf, rfl⟩
              rw [beq_iff_eq.mp hRf]
              have hU := storageRead_packed_uint_offset_zero_refines
                hRaw hValid hOff0 rfl hWlt hEvalS hRef1 hEvalSlot
              exact hU.2
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hMC
            cases core <;> try cases hMC
            case shr off inner =>
              cases inner <;> try cases hMC
              case storageArrayElement rf vS =>
                rcases ite_some_eq_some hMC with ⟨hAnd, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hAnd
                rw [hAnd.1, exprEq_eq off hAnd.2]
                have hU := storageRead_packed_uint_refines
                  hRaw hValid rfl hWlt hEvalS hRef1 hEvalSlot
                exact hU.2
      rw [← clean_base_eq ty]
      generalize hBase : ty.base = b at hExt ⊢
      cases b with
      | uintN bits =>
          dsimp only at hExt
          rcases ite_bool_some_eq hExt with ⟨hAnd, hExt⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAnd
          rcases hAnd with ⟨hW, hLt⟩
          cases vExpr with
          | bitAnd core mask =>
              rcases ite_bool_some_eq hExt with ⟨hMask, hExt⟩
              rw [exprEq_eq mask hMask]
              have hWlt : pb.width < 256 := hW ▸ hLt
              have hRawP := hCoreEval core hExt hWlt
              rw [hW] at hRawP
              have hLtP := packedReadWord_lt_two_pow (sSt1.exec.sload slotW) pb hValid
              rw [hW] at hLtP
              rw [uintN_clean_of_val_lt hLtP]; exact hRawP
          | _ => cases hExt
      | address =>
          dsimp only at hExt
          rcases ite_bool_some_eq hExt with ⟨hW, hExt⟩
          simp only [beq_iff_eq] at hW
          cases vExpr with
          | bitAnd core mask =>
              rcases ite_bool_some_eq hExt with ⟨hMask, hExt⟩
              rw [exprEq_eq mask hMask]
              have hWlt : pb.width < 256 := by omega
              have hRawP := hCoreEval core hExt hWlt
              rw [hW] at hRawP
              have hLtP := packedReadWord_lt_two_pow (sSt1.exec.sload slotW) pb hValid
              rw [hW] at hLtP
              have hCleanEq : SolType.address.clean (packedReadWord (sSt1.exec.sload slotW) (some pb)) =
                  packedReadWord (sSt1.exec.sload slotW) (some pb) :=
                SolType.clean_eq_self_of_inRange (by simp [SolType.inRange, hLtP])
              rw [hCleanEq]; exact hRawP
          | _ => cases hExt
      | bool =>
          dsimp only at hExt
          rcases ite_bool_some_eq hExt with ⟨hWlt, hExt⟩
          simp only [decide_eq_true_eq] at hWlt
          cases vExpr with
          | logicalNot e1 =>
              cases e1 with
              | logicalNot e2 =>
                  cases e2 with
                  | bitAnd core mask =>
                      rcases ite_bool_some_eq hExt with ⟨hMask, hExt⟩
                      rw [exprEq_eq mask hMask]
                      exact clean_bool_not_not_evalExpr (hCoreEval core hExt hWlt)
                  | _ => cases hExt
              | _ => cases hExt
          | _ => cases hExt
      | intN bits =>
          dsimp only at hExt
          rcases ite_bool_some_eq hExt with ⟨hAnd, hExt⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hAnd
          rcases hAnd with ⟨hW, hPos, hLt⟩
          cases vExpr with
          | signextend idx e1 =>
              cases e1 with
              | bitAnd core mask =>
                  rcases ite_bool_some_eq hExt with ⟨hIM, hExt⟩
                  simp only [Bool.and_eq_true] at hIM
                  rw [exprEq_eq idx hIM.1, exprEq_eq mask hIM.2]
                  have hRawP := hCoreEval core hExt (hW ▸ hLt)
                  rw [hW] at hRawP
                  exact clean_intN_narrow_evalExpr hPos hLt hRawP
              | _ => cases hExt
          | _ => cases hExt
      | bytesN _ | enumTy _ | udvt _ _ | storagePtr _ | opaqueDynamic _ =>
          cases hExt
  | rev bytes cp =>
      rw [hEvalS] at hS
      rw [evalExpr, hEvalS]; exact hS
  | outOfFuel =>
      rw [hEvalS] at hS; exact False.elim hS

theorem verifyExpr_directStorageRead_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExprs : List Expr} {fieldName : String}
    (h : (match vExprs with
      | [vExpr] =>
          vPre.isEmpty && exprEq vExpr (.storage fieldName) &&
          match sExpr with
          | .storageRead (.topSlot slotConst slotTy) none ty =>
              slotTy == ty && tyIsIdentityClean ty &&
              match findFieldWithResolvedSlot fields fieldName with
              | some (field, slot) =>
                  slot == slotConst.val && !field.isTransient && field.packedBits.isNone
              | none => false
          | .storageRead (.topSlot slotConst slotTy) (some pb) (.uintN bits) =>
              slotTy == .uintN bits && pb.width == bits && decide (bits < 256) &&
              Denote.packedBitsValid pb &&
              match findFieldWithResolvedSlot fields fieldName with
              | some (field, slot) =>
                  slot == slotConst.val && !field.isTransient && field.packedBits == some pb
              | none => false
          | _ => false
      | _ => false) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre vExprs := by
  cases vExprs with
  | nil => cases h
  | cons vExpr rest =>
      cases rest with
      | cons _ _ => cases h
      | nil =>
          simp only [Bool.and_eq_true, List.isEmpty_iff] at h
          rcases h with ⟨⟨rfl, hEq⟩, hBody⟩
          rw [exprEq_eq vExpr hEq]
          cases sExpr <;> try cases hBody
          case storageRead slotSol packed ty =>
            cases slotSol <;> try cases hBody
            case topSlot slotConst slotTy =>
              cases packed with
              | none =>
                  simp only [Bool.and_eq_true] at hBody
                  rcases hBody with ⟨⟨hSlotTy, hId⟩, hFind⟩
                  have hSTy := solType_beq_eq hSlotTy; subst hSTy
                  cases hF : findFieldWithResolvedSlot fields fieldName with
                  | none => rw [hF] at hFind; cases hFind
                  | some fs =>
                      rcases fs with ⟨field, slot⟩
                      rw [hF] at hFind
                      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
                        Option.isNone_iff_eq_none] at hFind
                      rcases hFind with ⟨⟨rfl, hPers⟩, hUnp⟩
                      refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
                      have hD := directStorageRead_unpacked_refines (fuel := fuel) (c := c)
                        (oracle := oracle) (assumed := assumed) hRef
                        slotTy hF hPers hUnp (tyIsIdentityClean_sound hId _)
                      rw [hD.1]
                      exact ⟨sState.exec.sload slotConst, rfl, rfl, rfl, rfl, dState, rfl, hRef, hD.2⟩
              | some pb =>
                  cases ty <;> try cases hBody
                  case uintN bits =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hBody
                    rcases hBody with ⟨⟨⟨⟨hSlotTy, hW⟩, hLt⟩, hValid⟩, hFind⟩
                    have hSTy := solType_beq_eq hSlotTy; subst hSTy
                    cases hF : findFieldWithResolvedSlot fields fieldName with
                    | none => rw [hF] at hFind; cases hFind
                    | some fs =>
                        rcases fs with ⟨field, slot⟩
                        rw [hF] at hFind
                        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hFind
                        rcases hFind with ⟨⟨rfl, hPers⟩, hPack⟩
                        have hPackEq : field.packedBits = some pb := by
                          have hPB : ∀ a b : Option PackedBits, (a == b) = true → a = b := by
                            intro a b h
                            cases a with
                            | none => cases b with | none => rfl | some _ => cases h
                            | some pa =>
                                cases b with
                                | none => cases h
                                | some pb' =>
                                    rcases pa with ⟨o1, w1⟩; rcases pb' with ⟨o2, w2⟩
                                    change (o1 == o2 && w1 == w2) = true at h
                                    simp only [Bool.and_eq_true, beq_iff_eq] at h
                                    rcases h with ⟨rfl, rfl⟩; rfl
                          exact hPB field.packedBits (some pb) hPack
                        refine ExprCoreSound.of_singleton (fun sState dState _ hRef => ?_)
                        have hCleanP : (SolType.uintN bits).clean
                            (packedReadWord (sState.exec.sload slotConst) (some pb)) =
                            packedReadWord (sState.exec.sload slotConst) (some pb) := by
                          have hLtP := packedReadWord_lt_two_pow (sState.exec.sload slotConst) pb hValid
                          rw [hW] at hLtP
                          exact uintN_clean_of_val_lt hLtP
                        have hD := directStorageRead_packed_refines (fuel := fuel) (c := c)
                          (oracle := oracle) (assumed := assumed) hRef
                          (SolType.uintN bits) hF hPers hPackEq hValid hCleanP
                        rw [hD.1]
                        exact ⟨packedReadWord (sState.exec.sload slotConst) (some pb), rfl,
                          rfl, rfl, rfl, dState, rfl, hRef, hD.2⟩

theorem verifyExpr_unOpPure_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {op : SolUnOp} {ty : SolType} {checked : Bool} {sArg : SolExpr}
    {vPre : List Stmt} {vExpr vArg : Expr}
    (hArg : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sArg vPre [vArg])
    (hShape :
      match op with
      | .bitNot =>
          vExpr = cleanVerityExpr ty (.bitNot vArg) ∧ solExprAlwaysCleanFor ty sArg = true
      | .logNot =>
          vExpr = .logicalNot vArg ∧ (ty == .bool || solExprAlwaysCleanFor ty sArg) = true
      | .neg =>
          (!(checked && !inUnchecked)) = true ∧
          match ty with
          | .intN bits =>
              0 < bits ∧ bits ≤ 256 ∧ bits % 8 = 0 ∧
              ((bits < 256 ∧
                vExpr = .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) vArg) ∧
                solExprAlwaysCleanFor (.intN bits) sArg = true) ∨
               (bits = 256 ∧ vExpr = .sub (.literal 0) vArg))
          | _ => False) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.unOp op ty checked sArg) vPre [vExpr] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hA := hArg.toOne sState dState hUnchk hRef
  cases hEvalA : (evalExpr fuel c oracle assumed sState sArg).toOne with
  | rev bytes cp => rw [hEvalA] at hA; rw [evalExpr, hEvalA]; exact hA
  | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
  | ok argW sSt1 =>
      rw [hEvalA] at hA
      rcases hA with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalVArg⟩
      have hUn1 : sSt1.inUnchecked = inUnchecked := hUn.trans hUnchk
      rw [evalExpr, hEvalA]
      cases op with
      | bitNot =>
          rw [hShape.1]
          have hCleanW := solExprAlwaysCleanFor_sound hShape.2 hEvalA
          simp only [evalPureUnOp]
          refine ⟨ty.clean (ty.clean argW).bitNot, rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          rw [hCleanW]
          exact cleanVerityExpr_evalExpr ty (evalExpr_bitNot_word hEvalVArg)
      | logNot =>
          rw [hShape.1]
          dsimp only [evalPureUnOp]
          refine ⟨wordOfBool ((ty.clean argW).val == 0), rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          have hZ : ((ty.clean argW).val = 0) ↔ (argW.val = 0) := by
            rcases Bool.or_eq_true_iff.mp hShape.2 with hTB | hCl
            · have hEqB := solType_beq_eq hTB; subst hEqB
              by_cases hz : argW.val = 0
              · constructor <;> intro _
                · exact hz
                · simp [SolType.clean, hz]
              · constructor <;> intro h
                · simp [SolType.clean, hz] at h
                  exact absurd h (by decide)
                · exact False.elim (hz h)
            · rw [solExprAlwaysCleanFor_sound hCl hEvalA]
          unfold Denote.evalExpr
          rw [hEvalVArg]
          simp only [Option.some.injEq, Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
          by_cases hz : argW.val = 0
          · have hz' : (ty.clean argW).val = 0 := hZ.mpr hz
            simp [hz, hz']
          · have hz' : (ty.clean argW).val ≠ 0 := fun h => hz (hZ.mp h)
            simp [hz, hz']
      | neg =>
          rcases hShape with ⟨hUnchOp, hTy⟩
          simp only [Bool.not_eq_true'] at hUnchOp
          cases ty <;> try exact False.elim hTy
          case intN bits =>
            rcases hTy with ⟨hPos, hLe, _, hCase⟩
            dsimp only
            rw [hUn1, hUnchOp]
            simp only [evalPureUnOp, checkedNeg, Bool.false_eq_true, ↓reduceIte]
            refine ⟨(SolType.intN bits).clean (Word.zero.sub ((SolType.intN bits).clean argW)),
              rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
            rcases hCase with ⟨hLt, hEq, hCl⟩ | ⟨rfl, hEq⟩
            · rw [hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
              have hSub : Denote.evalExpr oracle fields dSt1 (.sub (.literal 0) vArg) =
                  some (Word.zero.sub argW).val :=
                evalExpr_sub_word (a := Word.zero) (evalExpr_literal_of_lt oracle fields dSt1 (by decide)) hEvalVArg
              exact clean_intN_narrow_evalExpr hPos hLt hSub
            · rw [hEq]
              have hId : (SolType.intN 256).clean argW = argW := by simp
              have hId2 : (SolType.intN 256).clean (Word.zero.sub argW) = Word.zero.sub argW := by simp
              rw [hId, hId2]
              exact evalExpr_sub_word (a := Word.zero) (evalExpr_literal_of_lt oracle fields dSt1 (by decide)) hEvalVArg

theorem verifyExpr_unOpCheckedNeg_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {bits : Nat} {sArg : SolExpr} {preArg : List Stmt} {eA : Expr}
    {destTmp : String}
    {hadZeroLet : Bool} {pS : Stmt} {nE : Expr}
    (hUnchFalse : inUnchecked = false)
    (hPos : 0 < bits) (hLe : bits ≤ 256) (hMod8 : bits % 8 = 0)
    (hDisj : lmap.toLocalMap.disjointTarget destTmp)
    (hPanic : IsPanicStmt 0x11 pS)
    (hFree : hadZeroLet = true → exprFreeOfLocal destTmp eA = true)
    (hNegEq : nE = if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) eA)
                   else .sub (.literal 0) eA)
    (hClean : solExprAlwaysCleanFor (.intN bits) sArg = true)
    (hArg : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sArg preArg [eA]) :
    let initPre := if hadZeroLet then preArg ++ [.letVar destTmp (.literal 0)] else preArg
    let guard := Stmt.ite (.eq eA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) [pS] [.assignVar destTmp nE]
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.unOp .neg (.intN bits) true sArg) (initPre ++ [guard]) [.localVar destTmp] := by
  dsimp only
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hUnFalse : sState.inUnchecked = false := hUnchk.trans hUnchFalse
  have hA := hArg.toOne sState dState hUnchk hRef
  cases hEvalA : (evalExpr fuel c oracle assumed sState sArg).toOne with
  | rev bytes cp =>
      rw [hEvalA] at hA
      rcases hA with ⟨hRev, hSnap⟩
      rw [evalExpr, hEvalA]
      have hPreRev : Denote.execStmtList oracle fields dState
          ((if hadZeroLet then preArg ++ [.letVar destTmp (.literal 0)] else preArg) ++
           [.ite (.eq eA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) [pS] [.assignVar destTmp nE]]) =
          .revertWithData bytes := by
        cases hadZeroLet
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact execStmtList_append_revertWithData _ hRev
        · simp only [↓reduceIte, List.append_assoc]
          exact execStmtList_append_revertWithData _ hRev
      exact ⟨hPreRev, hSnap⟩
  | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
  | ok argW sSt1 =>
      rw [hEvalA] at hA
      rcases hA with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hEvalEA⟩
      have hCleanW : (SolType.intN bits).clean argW = argW := solExprAlwaysCleanFor_sound hClean hEvalA
      -- Build the post-`initPre` state `dSt1'`
      have hStepInit : ∃ dSt1',
          Denote.execStmtList oracle fields dState
            (if hadZeroLet then preArg ++ [.letVar destTmp (.literal 0)] else preArg) = .continue dSt1' ∧
          SolStateRefinesDenote lmap.toLocalMap errs sSt1 dSt1' initialWorld ∧
          Denote.evalExpr oracle fields dSt1' eA = some argW.val := by
        cases hadZeroLet with
        | false => exact ⟨dSt1, hPre, hRef1, hEvalEA⟩
        | true =>
            have hZero : Denote.evalExpr oracle fields dSt1 (.literal 0) = some 0 := rfl
            rcases deadTemp_letVar_preserves hRef1 hDisj hZero with ⟨hLet, hRef1'⟩
            refine ⟨_, ?_, hRef1', ?_⟩
            · simp only [↓reduceIte]
              rw [execStmtList_append_continue _ hPre, Proofs.ControlFlow.execStmtList_singleton, hLet]
            · rw [evalExpr_bindValue_of_free oracle fields dSt1 destTmp 0 eA (hFree rfl)]; exact hEvalEA
      rcases hStepInit with ⟨dSt1', hExecInit, hRef1', hEvalEA'⟩
      -- Transfer via `NarrowArith.checkedNeg_intN_refines` on literal `argW`
      have hUn1False : sSt1.inUnchecked = false := hUn.trans hUnFalse
      have hLitReady : UnarySliceReady fuel c errs oracle assumed fields lmap.toLocalMap initialWorld
          sSt1 dSt1' (.lit argW (.intN bits)) [] (.literal argW.val) :=
        UnarySliceReady.of_pure
          (by
            unfold PureExprRefines ExprSliceRefines evalExprOne
            rw [evalExpr, ExprOutcome.toOne_ok_singleton, hCleanW]
            exact ⟨dSt1', rfl, hRef1', evalExpr_literal_of_lt oracle fields dSt1' argW.isLt⟩)
          (fun _ _ h => by rw [evalExprOne_lit] at h; injection h with _ hs; exact hs.symm)
      have hCN := checkedNeg_intN_refines (dest := destTmp) (panicStmt := pS)
        hPos hLe hMod8 hLitReady
        (fun w d h => by
          have hCl := clean_lit_eval_helper oracle fields (.intN bits) argW w d
          rw [hCleanW] at hCl; exact hCl h)
        hUn1False hDisj hPanic
      unfold ExprSliceRefines evalExprOne at hCN
      rw [evalExpr, evalExpr, ExprOutcome.toOne_ok_singleton, hCleanW] at hCN
      dsimp only at hCN
      rw [hUn1False] at hCN
      rw [evalExpr, hEvalA]
      dsimp only
      rw [hUn1False]
      -- Connect `guard` with `eA` to `guard` with `.literal argW.val`
      have hGuardEq :
          Denote.execStmt oracle fields dSt1'
            (.ite (.eq eA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) [pS] [.assignVar destTmp nE]) =
          Denote.execStmt oracle fields dSt1'
            (.ite (.eq (.literal argW.val) (.literal (2 ^ 256 - 2 ^ (bits - 1)))) [pS]
              [.assignVar destTmp
                (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) (.literal argW.val))
                 else .sub (.literal 0) (.literal argW.val))]) := by
        have hLitEv : Denote.evalExpr oracle fields dSt1' (.literal argW.val) = some argW.val :=
          evalExpr_literal_of_lt oracle fields dSt1' argW.isLt
        have hCondEq :
            Denote.evalExpr oracle fields dSt1' (.eq eA (.literal (2 ^ 256 - 2 ^ (bits - 1)))) =
            Denote.evalExpr oracle fields dSt1' (.eq (.literal argW.val) (.literal (2 ^ 256 - 2 ^ (bits - 1)))) := by
          unfold Denote.evalExpr; rw [hEvalEA', hLitEv]
        have hNegEv :
            Denote.evalExpr oracle fields dSt1' nE =
            Denote.evalExpr oracle fields dSt1'
              (if bits < 256 then .signextend (.literal (bits / 8 - 1)) (.sub (.literal 0) (.literal argW.val))
               else .sub (.literal 0) (.literal argW.val)) := by
          rw [hNegEq]
          split
          · conv => lhs; unfold Denote.evalExpr; unfold Denote.evalExpr
            conv => rhs; unfold Denote.evalExpr; unfold Denote.evalExpr
            rw [hEvalEA', hLitEv]
          · conv => lhs; unfold Denote.evalExpr
            conv => rhs; unfold Denote.evalExpr
            rw [hEvalEA', hLitEv]
        conv => lhs; rw [Denote.execStmt]
        conv => rhs; rw [Denote.execStmt]
        rw [hCondEq]
        cases Denote.evalExpr oracle fields dSt1' (.eq (.literal argW.val) (.literal (2 ^ 256 - 2 ^ (bits - 1)))) with
        | none => rfl
        | some cv =>
            by_cases hcv : (cv != 0) = true
            · simp [hcv]
            · simp [hcv, Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hNegEv]
      cases hOp : evalPureUnOp .neg (.intN bits) true argW with
      | ok res =>
          simp only [Bool.not_false, Bool.and_true] at hCN ⊢
          rw [hOp] at hCN ⊢
          simp only [List.nil_append, Proofs.ControlFlow.execStmtList_singleton,
            ExprOutcome.toOne_ok_singleton] at hCN
          rcases hCN with ⟨dSt2, hExecG, hRef2, hEvalDest⟩
          refine ⟨res, rfl, hAddr, hTx, hUn, dSt2, ?_, hRef2, hEvalDest⟩
          rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton, hGuardEq]
          exact hExecG
      | error bytes =>
          simp only [Bool.not_false, Bool.and_true] at hCN ⊢
          rw [hOp] at hCN ⊢
          simp only [List.nil_append, Proofs.ControlFlow.execStmtList_singleton,
            ExprOutcome.toOne_rev] at hCN
          rcases hCN with ⟨hExecG, hSnap⟩
          rw [hAddr] at hSnap
          refine ⟨?_, hSnap⟩
          rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton, hGuardEq]
          exact hExecG

/-! ### Helper for `checkPureBinOpShape` -/

theorem checkPureBinOpShape_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sSt0 sSt1 sSt2 : SolState} {dSt2 : DenoteState}
    {op : SolBinOp} {ty : SolType} {checked : Bool}
    {sA sB : SolExpr} {vA vB vOut : Expr} {wA wB : Word}
    (hRef2 : SolStateRefinesDenote localMap errs sSt2 dSt2 initialWorld)
    (hShape : checkPureBinOpShape op ty (checked && !sSt2.inUnchecked) sA sB vA vB vOut = true)
    (hSolA : (evalExpr fuel c oracle assumed sSt0 sA).toOne = .ok wA sSt1)
    (hSolB : (evalExpr fuel c oracle assumed sSt1 sB).toOne = .ok wB sSt2)
    (hVerA : Denote.evalExpr oracle fields dSt2 vA = some wA.val)
    (hVerB : Denote.evalExpr oracle fields dSt2 vB = some wB.val) :
    ∃ res,
      evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB = .ok res ∧
      Denote.evalExpr oracle fields dSt2 vOut = some res.val := by
  generalize hEff : (checked && !sSt2.inUnchecked) = eff at hShape ⊢
  cases op with
  | add =>
      simp only [checkPureBinOpShape, Bool.and_eq_true, Bool.not_eq_true'] at hShape
      rcases hShape with ⟨rfl, hTy⟩
      unfold evalPureBinOp checkedAdd
      generalize hBase : ty.base = b at hTy ⊢
      cases b with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hTy
          rcases hTy with ⟨⟨hPos, hLe⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case add eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
              rw [exprEq_eq mask hM]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_add_word hEA hEB)
          case add eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_add_word hEA hEB
      | intN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTy
          rcases hTy with ⟨⟨⟨hPos, hLe⟩, _⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case signextend idx inner =>
            cases inner <;> try cases hOut
            case add eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hI⟩, hCA⟩, hCB⟩
              rw [exprEq_eq idx hI]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_intN_narrow_evalExpr hPos hLt (evalExpr_add_word hEA hEB)
          case add eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_add_word hEA hEB
      | _ => cases hTy
  | sub =>
      simp only [checkPureBinOpShape, Bool.and_eq_true, Bool.not_eq_true'] at hShape
      rcases hShape with ⟨rfl, hTy⟩
      unfold evalPureBinOp checkedSub
      generalize hBase : ty.base = b at hTy ⊢
      cases b with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hTy
          rcases hTy with ⟨⟨hPos, hLe⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case sub eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
              rw [exprEq_eq mask hM]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_sub_word hEA hEB)
          case sub eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_sub_word hEA hEB
      | intN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTy
          rcases hTy with ⟨⟨⟨hPos, hLe⟩, _⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case signextend idx inner =>
            cases inner <;> try cases hOut
            case sub eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hI⟩, hCA⟩, hCB⟩
              rw [exprEq_eq idx hI]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_intN_narrow_evalExpr hPos hLt (evalExpr_sub_word hEA hEB)
          case sub eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_sub_word hEA hEB
      | _ => cases hTy
  | mul =>
      simp only [checkPureBinOpShape, Bool.and_eq_true, Bool.not_eq_true'] at hShape
      rcases hShape with ⟨rfl, hTy⟩
      unfold evalPureBinOp checkedMul
      generalize hBase : ty.base = b at hTy ⊢
      cases b with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hTy
          rcases hTy with ⟨⟨hPos, hLe⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case mul eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
              rw [exprEq_eq mask hM]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_mul_word hEA hEB)
          case mul eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_mul_word hEA hEB
      | intN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTy
          rcases hTy with ⟨⟨⟨hPos, hLe⟩, _⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case signextend idx inner =>
            cases inner <;> try cases hOut
            case mul eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hI⟩, hCA⟩, hCB⟩
              rw [exprEq_eq idx hI]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_intN_narrow_evalExpr hPos hLt (evalExpr_mul_word hEA hEB)
          case mul eA eB =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨rfl, hCA⟩, hCB⟩
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            have hEB := matchCleanedExpr_sound hCB hSolB hVerB
            simpa using evalExpr_mul_word hEA hEB
      | _ => cases hTy
  | exp =>
      simp only [checkPureBinOpShape, Bool.and_eq_true, Bool.not_eq_true'] at hShape
      rcases hShape with ⟨rfl, hTy⟩
      unfold evalPureBinOp checkedExp
      generalize hBase : ty.base = b at hTy ⊢
      cases b with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hTy
          rcases hTy with ⟨⟨hPos, hLe⟩, hOut⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, rfl, ?_⟩
          cases vOut <;> try cases hOut
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case externalCall fn args =>
              rcases args with _ | ⟨eBase, _ | ⟨eExp, _ | _⟩⟩ <;> try cases hOut
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨⟨rfl, hLt⟩, hM⟩, hCA⟩, hEB⟩
              rw [exprEq_eq mask hM, exprEq_eq eExp hEB]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_builtinExp hEA hVerB)
          case externalCall fn args =>
            rcases args with _ | ⟨eBase, _ | ⟨eExp, _ | _⟩⟩ <;> try cases hOut
            simp only [Bool.and_eq_true, beq_iff_eq] at hOut
            rcases hOut with ⟨⟨⟨rfl, rfl⟩, hCA⟩, hEB⟩
            rw [exprEq_eq eExp hEB]
            have hEA := matchCleanedExpr_sound hCA hSolA hVerA
            simpa using evalExpr_builtinExp hEA hVerB
      | _ => cases hTy
  | bitAnd =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      simp only [checkPureBinOpShape] at hShape
      cases ty with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨⟨hPos, hLe⟩, hOut⟩
          cases vOut <;> try cases hOut
          case bitAnd e1 e2 =>
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hOut
            rcases hOut with ⟨hCA, hCB⟩ | hNest
            · have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              have hRaw := evalExpr_bitAnd_word hEA hEB
              have hCl : (SolType.uintN bits).clean
                  (((SolType.uintN bits).clean wA).bitAnd ((SolType.uintN bits).clean wB)) =
                  ((SolType.uintN bits).clean wA).bitAnd ((SolType.uintN bits).clean wB) := by
                have hA := uintN_clean_val_lt hPos hLe wA
                have hLtA : (((SolType.uintN bits).clean wA).bitAnd ((SolType.uintN bits).clean wB)).val < 2 ^ bits := by
                  change (((SolType.uintN bits).clean wA).val &&& ((SolType.uintN bits).clean wB).val) % wordModulus < 2 ^ bits
                  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) Nat.and_le_left) hA
                exact uintN_clean_of_val_lt hLtA
              rw [hCl]; exact hRaw
            · cases e1 <;> try cases hNest
              case bitAnd eA eB =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hNest
                rcases hNest with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
                rw [exprEq_eq e2 hM]
                have hEA := matchCleanedExpr_sound hCA hSolA hVerA
                have hEB := matchCleanedExpr_sound hCB hSolB hVerB
                exact clean_uintN_narrow_evalExpr hLt (evalExpr_bitAnd_word hEA hEB)
      | _ =>
          simp only [Bool.and_eq_true] at hShape
          rcases hShape with ⟨⟨hEq, hCA⟩, hCB⟩
          rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCA hSolA,
              solExprAlwaysCleanFor_sound hCB hSolB]
          exact cleanVerityExpr_evalExpr _ (evalExpr_bitAnd_word hVerA hVerB)
  | bitOr =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      simp only [checkPureBinOpShape] at hShape
      cases ty with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨⟨hPos, hLe⟩, hOut⟩
          cases vOut <;> try cases hOut
          case bitOr eA eB =>
            simp only [Bool.and_eq_true] at hOut
            have hEA := matchCleanedExpr_sound hOut.1 hSolA hVerA
            have hEB := matchCleanedExpr_sound hOut.2 hSolB hVerB
            have hRaw := evalExpr_bitOr_word hEA hEB
            have hCl : (SolType.uintN bits).clean
                (((SolType.uintN bits).clean wA).bitOr ((SolType.uintN bits).clean wB)) =
                ((SolType.uintN bits).clean wA).bitOr ((SolType.uintN bits).clean wB) := by
              have hA := uintN_clean_val_lt hPos hLe wA
              have hB := uintN_clean_val_lt hPos hLe wB
              have hLtO : (((SolType.uintN bits).clean wA).bitOr ((SolType.uintN bits).clean wB)).val < 2 ^ bits := by
                change (((SolType.uintN bits).clean wA).val ||| ((SolType.uintN bits).clean wB).val) % wordModulus < 2 ^ bits
                exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.or_lt_two_pow hA hB)
              exact uintN_clean_of_val_lt hLtO
            rw [hCl]; exact hRaw
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case bitOr eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
              rw [exprEq_eq mask hM]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_bitOr_word hEA hEB)
      | _ =>
          simp only [Bool.and_eq_true] at hShape
          rcases hShape with ⟨⟨hEq, hCA⟩, hCB⟩
          rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCA hSolA,
              solExprAlwaysCleanFor_sound hCB hSolB]
          exact cleanVerityExpr_evalExpr _ (evalExpr_bitOr_word hVerA hVerB)
  | bitXor =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      simp only [checkPureBinOpShape] at hShape
      cases ty with
      | uintN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨⟨hPos, hLe⟩, hOut⟩
          cases vOut <;> try cases hOut
          case bitXor eA eB =>
            simp only [Bool.and_eq_true] at hOut
            have hEA := matchCleanedExpr_sound hOut.1 hSolA hVerA
            have hEB := matchCleanedExpr_sound hOut.2 hSolB hVerB
            have hRaw := evalExpr_bitXor_word hEA hEB
            have hCl : (SolType.uintN bits).clean
                (((SolType.uintN bits).clean wA).bitXor ((SolType.uintN bits).clean wB)) =
                ((SolType.uintN bits).clean wA).bitXor ((SolType.uintN bits).clean wB) := by
              have hA := uintN_clean_val_lt hPos hLe wA
              have hB := uintN_clean_val_lt hPos hLe wB
              have hLtX : (((SolType.uintN bits).clean wA).bitXor ((SolType.uintN bits).clean wB)).val < 2 ^ bits := by
                change (((SolType.uintN bits).clean wA).val ^^^ ((SolType.uintN bits).clean wB).val) % wordModulus < 2 ^ bits
                exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.xor_lt_two_pow hA hB)
              exact uintN_clean_of_val_lt hLtX
            rw [hCl]; exact hRaw
          case bitAnd inner mask =>
            cases inner <;> try cases hOut
            case bitXor eA eB =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hOut
              rcases hOut with ⟨⟨⟨hLt, hM⟩, hCA⟩, hCB⟩
              rw [exprEq_eq mask hM]
              have hEA := matchCleanedExpr_sound hCA hSolA hVerA
              have hEB := matchCleanedExpr_sound hCB hSolB hVerB
              exact clean_uintN_narrow_evalExpr hLt (evalExpr_bitXor_word hEA hEB)
      | _ =>
          simp only [Bool.and_eq_true] at hShape
          rcases hShape with ⟨⟨hEq, hCA⟩, hCB⟩
          rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCA hSolA,
              solExprAlwaysCleanFor_sound hCB hSolB]
          exact cleanVerityExpr_evalExpr _ (evalExpr_bitXor_word hVerA hVerB)
  | shl =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      simp only [checkPureBinOpShape, Bool.or_eq_true, Bool.and_eq_true] at hShape
      rcases hShape with ⟨hEq, hCA⟩ | hEq
      · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCA hSolA]
        exact cleanVerityExpr_evalExpr ty (evalExpr_shl_word hVerB hVerA)
      · rw [exprEq_eq vOut hEq]
        exact cleanVerityExpr_evalExpr ty (evalExpr_shl_word hVerB (cleanVerityExpr_evalExpr ty hVerA))
  | shr =>
      simp only [evalPureBinOp, checkPureBinOpShape] at hShape ⊢
      by_cases hSig : ty.isSigned = true
      · simp only [hSig, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases ty <;> try cases hShape
        case intN bits =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hShape
          rcases hShape with ⟨⟨⟨hPos, hLe⟩, hMod8⟩, hOut⟩
          cases vOut <;> try cases hOut
          case sar eShift eVal =>
            simp only [Bool.and_eq_true] at hOut
            rw [exprEq_eq eShift hOut.1]
            have hEA := matchCleanedExpr_sound hOut.2 hSolA hVerA
            have hSar := evalExpr_sar_word hVerB hEA
            -- Use `sar_signed_refines` on literals to get `(intN bits).clean (sar ...) = sar ...`
            have hCleanSar : (SolType.intN bits).clean
                (((SolType.intN bits).clean wA).shiftArithmeticRight wB) =
                ((SolType.intN bits).clean wA).shiftArithmeticRight wB := by
              have hS := sar_signed_refines (fuel := 0) (c := c) (oracle := oracle) (assumed := assumed)
                (fields := fields) (localMap := localMap) (initialWorld := initialWorld)
                (sState := sSt2) (dState := dSt2) (checked := false)
                (sVal := .lit ((SolType.intN bits).clean wA) (.intN bits))
                (sShift := .lit wB (.uintN 256))
                (preVal := []) (preShift := [])
                (vVal := .literal ((SolType.intN bits).clean wA).val)
                (vShift := .literal wB.val)
                (exprVal := .literal ((SolType.intN bits).clean wA).val)
                hPos hLe hMod8
                (BinarySliceReady.of_pure
                  (by
                    unfold PureExprRefines ExprSliceRefines evalExprOne
                    rw [evalExpr, ExprOutcome.toOne_ok_singleton, solType_clean_idempotent]
                    exact ⟨dSt2, rfl, hRef2,
                      evalExpr_literal_of_lt oracle fields dSt2 ((SolType.intN bits).clean wA).isLt⟩)
                  (fun _ _ h => by rw [evalExprOne_lit] at h; injection h with _ hs; exact hs.symm)
                  (by
                    unfold PureExprRefines ExprSliceRefines evalExprOne
                    rw [evalExpr, ExprOutcome.toOne_ok_singleton]
                    exact ⟨dSt2, rfl, hRef2, evalExpr_literal_of_lt oracle fields dSt2 wB.isLt⟩)
                  (fun _ _ h => by rw [evalExprOne_lit] at h; injection h with _ hs; exact hs.symm))
                (clean_lit_eval_helper oracle fields (.intN bits) wA)
              unfold ExprSliceRefines at hS
              rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hS
              simp only [evalExprOne_lit, SolType.clean_idem, SolType.clean_uint256,
                evalPureBinOp, SolType.isSigned, ↓reduceIte, List.nil_append,
                Proofs.ControlFlow.execStmtList_nil, StmtOutcome.continue.injEq] at hS
              rcases hS with ⟨dSt', rfl, _, hEvSar⟩
              have hSarLit := evalExpr_sar_word
                (evalExpr_literal_of_lt oracle fields dSt2 wB.isLt)
                (evalExpr_literal_of_lt oracle fields dSt2 ((SolType.intN bits).clean wA).isLt)
              rw [hSarLit, Option.some.injEq] at hEvSar
              exact Fin.ext hEvSar.symm
            rw [hCleanSar]; exact hSar
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases ty with
        | uintN bits =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hShape
            rcases hShape with ⟨⟨hPos, hLe⟩, hOut⟩
            cases vOut <;> try cases hOut
            case shr eShift eVal =>
              simp only [Bool.and_eq_true] at hOut
              rw [exprEq_eq eShift hOut.1]
              have hEA := matchCleanedExpr_sound hOut.2 hSolA hVerA
              have hShr := evalExpr_shr_word hVerB hEA
              have hCleanShr : (SolType.uintN bits).clean
                  (((SolType.uintN bits).clean wA).shiftRight wB) =
                  ((SolType.uintN bits).clean wA).shiftRight wB := by
                have hA := uintN_clean_val_lt hPos hLe wA
                have hS : (((SolType.uintN bits).clean wA).shiftRight wB).val < 2 ^ bits := by
                  unfold Word.shiftRight
                  by_cases h256 : wB.val < 256
                  · simp only [h256, ↓reduceIte]
                    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.shiftRight_le _ _)) hA
                  · simp only [h256, ↓reduceIte]
                    exact Nat.two_pow_pos bits
                exact uintN_clean_of_val_lt hS
              rw [hCleanShr]; exact hShr
        | _ =>
            simp only [Bool.or_eq_true, Bool.and_eq_true] at hShape
            rcases hShape with ⟨hEq, hCA⟩ | hEq
            · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCA hSolA]
              exact cleanVerityExpr_evalExpr _ (evalExpr_shr_word hVerB hVerA)
            · rw [exprEq_eq vOut hEq]
              exact cleanVerityExpr_evalExpr _ (evalExpr_shr_word hVerB (cleanVerityExpr_evalExpr _ hVerA))
  | eq =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      cases vOut <;> try cases hShape
      case eq eA eB =>
        dsimp only [checkPureBinOpShape] at hShape
        simp only [Bool.and_eq_true] at hShape
        have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
        have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
        rw [evalExpr_eq_nat hEA hEB]
        simp only [Proofs.ControlFlow.wordOfBool_val]
        by_cases hEq : ty.clean wA = ty.clean wB
        · simp [hEq]
        · have hNe : (ty.clean wA).val ≠ (ty.clean wB).val := fun hv => hEq (Fin.ext hv)
          have hBeq : (ty.clean wA == ty.clean wB) = false := beq_eq_false_iff_ne.mpr hEq
          rw [hBeq]
          change some (if decide ((ty.clean wA).val = (ty.clean wB).val) then 1 else 0) = some 0
          rw [decide_eq_false hNe]; rfl
  | neq =>
      unfold evalPureBinOp
      refine ⟨_, rfl, ?_⟩
      cases vOut <;> try cases hShape
      case logicalNot inner =>
        cases inner <;> try cases hShape
        case eq eA eB =>
          dsimp only [checkPureBinOpShape] at hShape
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          have hEqEv := evalExpr_eq_nat hEA hEB
          unfold Denote.evalExpr
          rw [hEqEv]
          dsimp only [bind, Option.bind, pure]
          simp only [Proofs.ControlFlow.wordOfBool_val, Option.some.injEq, Denote.boolWord]
          by_cases hEq : ty.clean wA = ty.clean wB
          · simp [hEq]
          · have hNe : (ty.clean wA).val ≠ (ty.clean wB).val := fun hv => hEq (Fin.ext hv)
            have hBne : (ty.clean wA != ty.clean wB) = true := bne_iff_ne.mpr hEq
            rw [hBne]
            change (if decide ((if decide ((ty.clean wA).val = (ty.clean wB).val) then 1 else 0) = 0) then 1 else 0) = 1
            rw [decide_eq_false hNe]; rfl
  | lt =>
      simp only [evalPureBinOp, checkPureBinOpShape] at hShape ⊢
      by_cases hSig : ty.isSigned = true
      · simp only [hSig, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case slt eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          simpa [Proofs.ControlFlow.wordOfBool_val] using evalExpr_slt_word hEA hEB
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case lt eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          simpa [Proofs.ControlFlow.wordOfBool_val] using evalExpr_lt_nat hEA hEB
  | gt =>
      simp only [evalPureBinOp, checkPureBinOpShape] at hShape ⊢
      by_cases hSig : ty.isSigned = true
      · simp only [hSig, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case sgt eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          simpa [Proofs.ControlFlow.wordOfBool_val] using evalExpr_sgt_word hEA hEB
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case gt eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          unfold Denote.evalExpr; rw [hEA, hEB]
          simp [Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
  | le =>
      simp only [evalPureBinOp, checkPureBinOpShape] at hShape ⊢
      by_cases hSig : ty.isSigned = true
      · simp only [hSig, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case logicalNot inner =>
          cases inner <;> try cases hShape
          case sgt eA eB =>
            simp only [Bool.and_eq_true] at hShape
            have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
            have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
            have hSgt := evalExpr_sgt_word hEA hEB
            unfold Denote.evalExpr; rw [hSgt]
            simp only [Option.some.injEq, Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
            by_cases hLe : ((ty.clean wA).toInt256 : Int) ≤ ((ty.clean wB).toInt256 : Int)
            · have hNotGt : ¬ (((ty.clean wB).toInt256 : Int) < ((ty.clean wA).toInt256 : Int)) := by omega
              simp [hLe, hNotGt]
            · have hGt : ((ty.clean wB).toInt256 : Int) < ((ty.clean wA).toInt256 : Int) := by omega
              simp [hLe, hGt]
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case le eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          unfold Denote.evalExpr; rw [hEA, hEB]
          simp [Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
  | ge =>
      simp only [evalPureBinOp, checkPureBinOpShape] at hShape ⊢
      by_cases hSig : ty.isSigned = true
      · simp only [hSig, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case logicalNot inner =>
          cases inner <;> try cases hShape
          case slt eA eB =>
            simp only [Bool.and_eq_true] at hShape
            have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
            have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
            have hSlt := evalExpr_slt_word hEA hEB
            unfold Denote.evalExpr; rw [hSlt]
            simp only [Option.some.injEq, Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
            by_cases hGe : ((ty.clean wB).toInt256 : Int) ≤ ((ty.clean wA).toInt256 : Int)
            · have hNotLt : ¬ (((ty.clean wA).toInt256 : Int) < ((ty.clean wB).toInt256 : Int)) := by omega
              simp [hGe, hNotLt]
            · have hLt : ((ty.clean wA).toInt256 : Int) < ((ty.clean wB).toInt256 : Int) := by omega
              simp [hGe, hLt]
      · simp only [hSig, Bool.false_eq_true, ↓reduceIte] at hShape ⊢
        refine ⟨_, rfl, ?_⟩
        cases vOut <;> try cases hShape
        case ge eA eB =>
          simp only [Bool.and_eq_true] at hShape
          have hEA := matchCleanedExpr_sound hShape.1 hSolA hVerA
          have hEB := matchCleanedExpr_sound hShape.2 hSolB hVerB
          unfold Denote.evalExpr; rw [hEA, hEB]
          simp [Proofs.ControlFlow.wordOfBool_val, Denote.boolWord]
  | div | mod | logAnd | logOr => cases hShape

theorem verifyExpr_binOpPure_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {op : SolBinOp} {ty : SolType} {checked : Bool} {sA sB : SolExpr}
    {preA preB : List Stmt} {vA vB vOut : Expr}
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hPres : exprPreservedAcrossStmts preB vA = true)
    (hShape : checkPureBinOpShape op ty (checked && !inUnchecked) sA sB vA vB vOut = true)
    (hA : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sA preA [vA])
    (hB : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sB preB [vB]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.binOp op ty checked sA sB) (preA ++ preB) [vOut] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have h1 := hA.toOne sState dState hUnchk hRef
  rw [evalExpr_binOp_eager hNotAnd hNotOr]
  cases hEvalA : (evalExpr fuel c oracle assumed sState sA).toOne with
  | rev bytes cp =>
      rw [hEvalA] at h1
      exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
  | outOfFuel => rw [hEvalA] at h1; exact False.elim h1
  | ok wA sSt1 =>
      rw [hEvalA] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hPreA, hRef1, hVerA1⟩
      have h2 := hB.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEvalB : (evalExpr fuel c oracle assumed sSt1 sB).toOne with
      | rev bytes cp =>
          rw [hEvalB] at h2
          rcases h2 with ⟨hRevB, hSnap⟩
          rw [hAddr1] at hSnap
          dsimp only
          exact ⟨(execStmtList_append_continue _ hPreA).trans hRevB, hSnap⟩
      | outOfFuel => rw [hEvalB] at h2; exact False.elim h2
      | ok wB sSt2 =>
          rw [hEvalB] at h2
          dsimp only
          rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreB, hRef2, hVerB2⟩
          have hVerA2 : Denote.evalExpr oracle fields dSt2 vA = some wA.val := by
            rw [exprPreservedAcrossStmts_sound hPres hPreB hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact hVerA1
          have hUn2Eq : sSt2.inUnchecked = inUnchecked := (hUn2.trans hUn1).trans hUnchk
          have hShape2 : checkPureBinOpShape op ty (checked && !sSt2.inUnchecked) sA sB vA vB vOut = true := by
            rw [hUn2Eq]; exact hShape
          rcases checkPureBinOpShape_sound hRef2 hShape2 hEvalA hEvalB hVerA2 hVerB2 with
            ⟨res, hOpOk, hVerOut⟩
          rw [hOpOk]
          exact ⟨res, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
            dSt2, (execStmtList_append_continue _ hPreA).trans hPreB, hRef2, hVerOut⟩

/-! ### Helper for `checkCheckedBinOpGuard` and `checkCheckedSignedNarrowTail` -/

private theorem execStmt_ite_swap_eval
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {c1 c2 : Expr} {t1 t2 e1 e2 : List Stmt}
    (hC : Denote.evalExpr oracle fields dSt c1 = Denote.evalExpr oracle fields dSt c2)
    (hT : Denote.execStmtList oracle fields dSt t1 = Denote.execStmtList oracle fields dSt t2)
    (hE : Denote.execStmtList oracle fields dSt e1 = Denote.execStmtList oracle fields dSt e2) :
    Denote.execStmt oracle fields dSt (.ite c1 t1 e1) =
    Denote.execStmt oracle fields dSt (.ite c2 t2 e2) := by
  conv => lhs; rw [Denote.execStmt]
  conv => rhs; rw [Denote.execStmt]
  rw [hC]
  cases Denote.evalExpr oracle fields dSt c2 with
  | none => rfl
  | some cv =>
      by_cases hcv : (cv != 0) = true
      · simp [hcv, hT]
      · simp [hcv, hE]

private theorem evalExpr_bin_swap
    {oracle : DenoteOracle} {fields : List Field} {dSt : DenoteState}
    {a1 a2 b1 b2 : Expr}
    (hA : Denote.evalExpr oracle fields dSt a1 = Denote.evalExpr oracle fields dSt a2)
    (hB : Denote.evalExpr oracle fields dSt b1 = Denote.evalExpr oracle fields dSt b2) :
    (Denote.evalExpr oracle fields dSt (.add a1 b1) = Denote.evalExpr oracle fields dSt (.add a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.sub a1 b1) = Denote.evalExpr oracle fields dSt (.sub a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.mul a1 b1) = Denote.evalExpr oracle fields dSt (.mul a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.div a1 b1) = Denote.evalExpr oracle fields dSt (.div a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.sdiv a1 b1) = Denote.evalExpr oracle fields dSt (.sdiv a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.mod a1 b1) = Denote.evalExpr oracle fields dSt (.mod a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.smod a1 b1) = Denote.evalExpr oracle fields dSt (.smod a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.lt a1 b1) = Denote.evalExpr oracle fields dSt (.lt a2 b2)) ∧
    (Denote.evalExpr oracle fields dSt (.eq a1 b1) = Denote.evalExpr oracle fields dSt (.eq a2 b2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    ((conv => lhs; unfold Denote.evalExpr); (conv => rhs; unfold Denote.evalExpr); rw [hA, hB])

private theorem lit_bin_ready
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sSt : SolState} {dSt : DenoteState} (ty : SolType) (wA wB : Word)
    (hRef : SolStateRefinesDenote localMap errs sSt dSt initialWorld) :
    BinarySliceReady fuel c errs oracle assumed fields localMap initialWorld sSt dSt
      (.lit (ty.clean wA) ty) (.lit (ty.clean wB) ty) [] []
      (.literal (ty.clean wA).val) (.literal (ty.clean wB).val) :=
  BinarySliceReady.of_pure
    (by
      unfold PureExprRefines ExprSliceRefines evalExprOne
      rw [evalExpr, ExprOutcome.toOne_ok_singleton, SolType.clean_idem]
      exact ⟨dSt, rfl, hRef, evalExpr_literal_of_lt oracle fields dSt (ty.clean wA).isLt⟩)
    (fun _ _ h => by rw [evalExprOne_lit] at h; injection h with _ hs; exact hs.symm)
    (by
      unfold PureExprRefines ExprSliceRefines evalExprOne
      rw [evalExpr, ExprOutcome.toOne_ok_singleton, SolType.clean_idem]
      exact ⟨dSt, rfl, hRef, evalExpr_literal_of_lt oracle fields dSt (ty.clean wB).isLt⟩)
    (fun _ _ h => by rw [evalExprOne_lit] at h; injection h with _ hs; exact hs.symm)

set_option maxHeartbeats 400000 in
theorem checkCheckedBinOpGuard_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {sSt0 sSt1 sSt2 : SolState} {dSt2 : DenoteState}
    {op : SolBinOp} {ty : SolType} {checked : Bool} {destTmp : String}
    {sA sB : SolExpr} {vA vB : Expr} {guardStmt : Stmt} {wA wB : Word}
    (hRef2 : SolStateRefinesDenote localMap errs sSt2 dSt2 initialWorld)
    (hDisj : localMap.disjointTarget destTmp)
    (hCleanA : solExprAlwaysCleanFor ty sA = true)
    (hCleanB : solExprAlwaysCleanFor ty sB = true)
    (hGuard : checkCheckedBinOpGuard op ty checked sSt2.inUnchecked destTmp sA sB vA vB guardStmt = true)
    (hSolA : (evalExpr fuel c oracle assumed sSt0 sA).toOne = .ok wA sSt1)
    (hSolB : (evalExpr fuel c oracle assumed sSt1 sB).toOne = .ok wB sSt2)
    (hVerA : Denote.evalExpr oracle fields dSt2 vA = some wA.val)
    (hVerB : Denote.evalExpr oracle fields dSt2 vB = some wB.val) :
    match evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
    | .ok res =>
        ∃ dSt3,
          Denote.execStmt oracle fields dSt2 guardStmt = .continue dSt3 ∧
          SolStateRefinesDenote localMap errs sSt2 dSt3 initialWorld ∧
          Denote.evalExpr oracle fields dSt3 (.localVar destTmp) = some res.val
    | .error bytes =>
        Denote.execStmt oracle fields dSt2 guardStmt = .revertWithData bytes := by
  have hWA : ty.clean wA = wA := solExprAlwaysCleanFor_sound hCleanA hSolA
  have hWB : ty.clean wB = wB := solExprAlwaysCleanFor_sound hCleanB hSolB
  have hReady := lit_bin_ready (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed)
    (fields := fields) ty wA wB hRef2
  have hLitA : Denote.evalExpr oracle fields dSt2 (.literal (ty.clean wA).val) = some (ty.clean wA).val :=
    evalExpr_literal_of_lt oracle fields dSt2 (ty.clean wA).isLt
  have hLitB : Denote.evalExpr oracle fields dSt2 (.literal (ty.clean wB).val) = some (ty.clean wB).val :=
    evalExpr_literal_of_lt oracle fields dSt2 (ty.clean wB).isLt
  cases op with
  | add =>
    cases ty with
    | intN _ | address | bool | bytesN _ | enumTy _ | udvt _ _ | storagePtr _ | opaqueDynamic _ => cases hGuard
    | uintN bits =>
      by_cases h256 : bits = 256
      · subst h256
        simp only [checkCheckedBinOpGuard, Bool.and_eq_true, Bool.not_eq_true'] at hGuard
        rcases hGuard with ⟨⟨rfl, hUn⟩, hG⟩
        cases guardStmt <;> try cases hG
        case ite cond tBr eBr =>
          cases cond <;> try cases hG
          case lt lhsA eA2 =>
            cases lhsA <;> try cases hG
            case add eA1 eB1 =>
              rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
              rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
              cases asgn <;> try cases hG
              case assignVar dst rhsA =>
                cases rhsA <;> try cases hG
                case add eA3 eB2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hG
                  rcases hG with ⟨⟨⟨⟨⟨⟨hDst, hP⟩, hA1⟩, hA2⟩, hA3⟩, hB1⟩, hB2⟩
                  rw [hDst, exprEq_eq eA1 hA1, exprEq_eq eA2 hA2, exprEq_eq eA3 hA3,
                      exprEq_eq eB1 hB1, exprEq_eq eB2 hB2]
                  have hTh := checkedAdd_uint256_refines (dest := destTmp) (panicStmt := pStmt)
                    hReady hUn hDisj (isPanicStmtBool_sound hP)
                  unfold ExprSliceRefines at hTh
                  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                  simp only [evalExprOne_lit, SolType.clean_idem, SolType.clean_uint256, hUn,
                    List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
                  rw [hWA] at hLitA; rw [hWB] at hLitB
                  have hSwap :
                      Denote.execStmt oracle fields dSt2
                        (.ite (.lt (.add vA vB) vA) [pStmt] [.assignVar destTmp (.add vA vB)]) =
                      Denote.execStmt oracle fields dSt2
                        (.ite (.lt (.add (.literal wA.val) (.literal wB.val)) (.literal wA.val)) [pStmt]
                          [.assignVar destTmp (.add (.literal wA.val) (.literal wB.val))]) := by
                    have hEqA : Denote.evalExpr oracle fields dSt2 vA =
                        Denote.evalExpr oracle fields dSt2 (.literal wA.val) := hVerA.trans hLitA.symm
                    have hEqB : Denote.evalExpr oracle fields dSt2 vB =
                        Denote.evalExpr oracle fields dSt2 (.literal wB.val) := hVerB.trans hLitB.symm
                    have hAdd := (evalExpr_bin_swap hEqA hEqB).1
                    have hLt := (evalExpr_bin_swap hAdd hEqA).2.2.2.2.2.2.2.1
                    exact execStmt_ite_swap_eval hLt rfl (by simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hAdd])
                  rw [hUn, hSwap]
                  simp only [Bool.not_false, Bool.and_true] at hTh ⊢
                  cases hOp : evalPureBinOp .add (.uintN 256) true wA wB with
                  | ok res => rw [hOp] at hTh; exact hTh
                  | error bytes => rw [hOp] at hTh; exact hTh.1
      · have hNe256 : bits ≠ 256 := h256
        have hNeB : (bits == 256) = false := by simp [hNe256]
        unfold checkCheckedBinOpGuard at hGuard
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨⟨⟨rfl, hUn⟩, ⟨hPos, hLt256⟩⟩, hG⟩
        cases guardStmt <;> try cases hG
        case ite cond tBr eBr =>
          cases cond <;> try cases hG
          case lt lim rhsAdd =>
            cases rhsAdd <;> try cases hG
            case add eA1 eB1 =>
              rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
              rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
              cases asgn <;> try cases hG
              case assignVar dst rhsAdd2 =>
                cases rhsAdd2 <;> try cases hG
                case add eA2 eB2 =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hG
                  rcases hG with ⟨⟨⟨⟨⟨⟨hDst, hP⟩, hLim⟩, hAeq⟩, hBeq⟩, hMA⟩, hMB⟩
                  rw [hDst, exprEq_eq lim hLim, exprEq_eq eA1 hAeq, exprEq_eq eB1 hBeq]
                  have hEA := matchCleanedExpr_sound hMA hSolA hVerA
                  have hEB := matchCleanedExpr_sound hMB hSolB hVerB
                  rw [exprEq_eq eA1 hAeq] at hEA; rw [exprEq_eq eB1 hBeq] at hEB
                  have hTh := checkedAdd_uintN_refines (dest := destTmp) (panicStmt := pStmt)
                    hPos hLt256 hReady
                    (clean_lit_eval_helper oracle fields (.uintN bits) wA)
                    (clean_lit_eval_helper oracle fields (.uintN bits) wB)
                    hUn hDisj (isPanicStmtBool_sound hP)
                  unfold ExprSliceRefines at hTh
                  rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                  simp only [evalExprOne_lit, SolType.clean_idem, hUn,
                    List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
                  rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
                  have hSwap :
                      Denote.execStmt oracle fields dSt2
                        (.ite (.lt (.literal (2 ^ bits - 1)) (.add eA2 eB2)) [pStmt]
                          [.assignVar destTmp (.add eA2 eB2)]) =
                      Denote.execStmt oracle fields dSt2
                        (.ite (.lt (.literal (2 ^ bits - 1)) (.add (.literal wA.val) (.literal wB.val))) [pStmt]
                          [.assignVar destTmp (.add (.literal wA.val) (.literal wB.val))]) := by
                    have hAdd := (evalExpr_bin_swap (hEA.trans hLitA.symm) (hEB.trans hLitB.symm)).1
                    have hLitLim : Denote.evalExpr oracle fields dSt2 (.literal (2 ^ bits - 1)) =
                        Denote.evalExpr oracle fields dSt2 (.literal (2 ^ bits - 1)) := rfl
                    have hLt := (evalExpr_bin_swap hLitLim hAdd).2.2.2.2.2.2.2.1
                    exact execStmt_ite_swap_eval hLt rfl (by simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hAdd])
                  rw [hUn, hSwap]
                  simp only [Bool.not_false, Bool.and_true] at hTh ⊢
                  cases hOp : evalPureBinOp .add (.uintN bits) true wA wB with
                  | ok res => rw [hOp] at hTh; exact hTh
                  | error bytes => rw [hOp] at hTh; exact hTh.1
  | sub =>
    cases ty with
    | uintN bits =>
    simp only [checkCheckedBinOpGuard, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hGuard
    rcases hGuard with ⟨⟨⟨rfl, hUn⟩, ⟨hPos, hLe256⟩⟩, hG⟩
    cases guardStmt <;> try cases hG
    case ite cond tBr eBr =>
      cases cond <;> try cases hG
      case lt eA1 eB1 =>
        rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
        rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
        cases asgn <;> try cases hG
        case assignVar dst rhsSub =>
          cases rhsSub <;> try cases hG
          case sub eA2 eB2 =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hG
            rcases hG with ⟨⟨⟨⟨⟨hDst, hP⟩, hAeq⟩, hBeq⟩, hMA⟩, hMB⟩
            rw [hDst, exprEq_eq eA1 hAeq, exprEq_eq eB1 hBeq]
            have hEA := matchCleanedExpr_sound hMA hSolA hVerA
            have hEB := matchCleanedExpr_sound hMB hSolB hVerB
            rw [exprEq_eq eA1 hAeq] at hEA; rw [exprEq_eq eB1 hBeq] at hEB
            have hTh := checkedSub_uintN_refines (dest := destTmp) (panicStmt := pStmt)
              hPos hLe256 hReady
              (clean_lit_eval_helper oracle fields (.uintN bits) wA)
              (clean_lit_eval_helper oracle fields (.uintN bits) wB)
              hUn hDisj (isPanicStmtBool_sound hP)
            unfold ExprSliceRefines at hTh
            rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
            simp only [evalExprOne_lit, SolType.clean_idem, hUn,
              List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
            rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
            have hSwap :
                Denote.execStmt oracle fields dSt2
                  (.ite (.lt eA2 eB2) [pStmt] [.assignVar destTmp (.sub eA2 eB2)]) =
                Denote.execStmt oracle fields dSt2
                  (.ite (.lt (.literal wA.val) (.literal wB.val)) [pStmt]
                    [.assignVar destTmp (.sub (.literal wA.val) (.literal wB.val))]) := by
              have hEqA := hEA.trans hLitA.symm
              have hEqB := hEB.trans hLitB.symm
              have hSub := (evalExpr_bin_swap hEqA hEqB).2.1
              have hLt := (evalExpr_bin_swap hEqA hEqB).2.2.2.2.2.2.2.1
              exact execStmt_ite_swap_eval hLt rfl (by simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hSub])
            rw [hUn, hSwap]
            simp only [Bool.not_false, Bool.and_true] at hTh ⊢
            cases hOp : evalPureBinOp .sub (.uintN bits) true wA wB with
            | ok res => rw [hOp] at hTh; exact hTh
            | error bytes => rw [hOp] at hTh; exact hTh.1
    | _ => cases hGuard
  | mul =>
    cases ty with
    | intN _ | address | bool | bytesN _ | enumTy _ | udvt _ _ | storagePtr _ | opaqueDynamic _ => cases hGuard
    | uintN bits =>
      by_cases h256 : bits = 256
      · subst h256
        simp only [checkCheckedBinOpGuard, Bool.and_eq_true, Bool.not_eq_true'] at hGuard
        rcases hGuard with ⟨⟨rfl, hUn⟩, hG⟩
        cases guardStmt <;> try cases hG
        case ite cond tBr eBr =>
          cases cond <;> try cases hG
          case eq eA1 z =>
            rcases tBr with _ | ⟨asgn1, _ | _⟩ <;> try (simp at hG; done)
            cases asgn1 <;> try cases hG
            case assignVar dst1 mul1 =>
              cases mul1 <;> try cases hG
              case mul eA2 eB1 =>
                rcases eBr with _ | ⟨ite2, _ | _⟩ <;> try (simp at hG; done)
                cases ite2 <;> try cases hG
                case ite cond2 tBr2 eBr2 =>
                  cases cond2 <;> try cases hG
                  case eq div1 eB3 =>
                    cases div1 <;> try cases hG
                    case div mul2 eA4 =>
                      cases mul2 <;> try cases hG
                      case mul eA3 eB2 =>
                        rcases tBr2 with _ | ⟨asgn2, _ | _⟩ <;> try (simp at hG; done)
                        cases asgn2 <;> try cases hG
                        case assignVar dst2 mul3 =>
                          cases mul3 <;> try cases hG
                          case mul eA5 eB4 =>
                            rcases eBr2 with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
                            simp only [Bool.and_eq_true, beq_iff_eq] at hG
                            rcases hG with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDst1, hDst2⟩, hP⟩, hZ⟩, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hB1⟩, hB2⟩, hB3⟩, hB4⟩
                            rw [hDst1, hDst2, exprEq_eq z hZ, exprEq_eq eA1 hA1, exprEq_eq eA2 hA2, exprEq_eq eA3 hA3,
                                exprEq_eq eA4 hA4, exprEq_eq eA5 hA5, exprEq_eq eB1 hB1, exprEq_eq eB2 hB2,
                                exprEq_eq eB3 hB3, exprEq_eq eB4 hB4]
                            have hTh := checkedMul_uint256_refines (dest := destTmp) (panicStmt := pStmt)
                              hReady hUn hDisj (isPanicStmtBool_sound hP)
                            unfold ExprSliceRefines at hTh
                            rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                            simp only [evalExprOne_lit, SolType.clean_idem, SolType.clean_uint256, hUn,
                              List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
                            rw [hWA] at hLitA; rw [hWB] at hLitB
                            have hEqA := hVerA.trans hLitA.symm
                            have hEqB := hVerB.trans hLitB.symm
                            have hMul := (evalExpr_bin_swap hEqA hEqB).2.2.1
                            have hDiv := (evalExpr_bin_swap hMul hEqA).2.2.2.1
                            have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
                            have hEqC1 := (evalExpr_bin_swap hEqA hLit0).2.2.2.2.2.2.2.2
                            have hEqC2 := (evalExpr_bin_swap hDiv hEqB).2.2.2.2.2.2.2.2
                            have hAsgn : Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.mul vA vB)] =
                                Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.mul (.literal wA.val) (.literal wB.val))] := by
                              simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hMul]
                            have hInner : Denote.execStmtList oracle fields dSt2
                                  [.ite (.eq (.div (.mul vA vB) vA) vB) [.assignVar destTmp (.mul vA vB)] [pStmt]] =
                                Denote.execStmtList oracle fields dSt2
                                  [.ite (.eq (.div (.mul (.literal wA.val) (.literal wB.val)) (.literal wA.val)) (.literal wB.val))
                                    [.assignVar destTmp (.mul (.literal wA.val) (.literal wB.val))] [pStmt]] := by
                              simp only [Proofs.ControlFlow.execStmtList_singleton]
                              exact execStmt_ite_swap_eval hEqC2 hAsgn rfl
                            have hSwap := execStmt_ite_swap_eval hEqC1 hAsgn hInner
                            rw [hUn, hSwap]
                            simp only [Bool.not_false, Bool.and_true] at hTh ⊢
                            cases hOp : evalPureBinOp .mul (.uintN 256) true wA wB with
                            | ok res => rw [hOp] at hTh; exact hTh
                            | error bytes => rw [hOp] at hTh; exact hTh.1
      · have hNeB : (bits == 256) = false := by simp [h256]
        unfold checkCheckedBinOpGuard at hGuard
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq] at hGuard
        rcases hGuard with ⟨⟨⟨rfl, hUn⟩, ⟨hPos, hLt256⟩⟩, hG⟩
        cases guardStmt <;> try cases hG
        case ite cond tBr eBr =>
          cases cond <;> try cases hG
          case eq eA1 z =>
            rcases tBr with _ | ⟨b1, _ | _⟩ <;> try (simp at hG; done)
            rcases eBr with _ | ⟨ite2, _ | _⟩ <;> try (simp at hG; done)
            cases ite2 <;> try cases hG
            case ite cond2 tBr2 eBr2 =>
              cases cond2 <;> try cases hG
              case eq div1 eB2 =>
                cases div1 <;> try cases hG
                case div mul1 eA3 =>
                  cases mul1 <;> try cases hG
                  case mul eA2 eB1 =>
                    rcases tBr2 with _ | ⟨b2, _ | _⟩ <;> try (simp at hG; done)
                    rcases eBr2 with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
                    simp only [Bool.and_eq_true] at hG
                    rcases hG with ⟨⟨⟨⟨⟨⟨⟨⟨hP, hZ⟩, hB12⟩, hA12⟩, hA13⟩, hB12e⟩, hMA⟩, hMB⟩, hB1⟩
                    cases b1 <;> try cases hB1
                    case ite cB tB eB =>
                      cases cB <;> try cases hB1
                      case lt lim mulB =>
                        cases mulB <;> try cases hB1
                        case mul eA4 eB3 =>
                          rcases tB with _ | ⟨pStmt2, _ | _⟩ <;> try (simp at hB1; done)
                          rcases eB with _ | ⟨asgnB, _ | _⟩ <;> try (simp at hB1; done)
                          cases asgnB <;> try cases hB1
                          case assignVar dst mulB2 =>
                            cases mulB2 <;> try cases hB1
                            case mul eA5 eB4 =>
                              simp only [Bool.and_eq_true, beq_iff_eq] at hB1
                              rcases hB1 with ⟨⟨⟨⟨⟨⟨hDst, hP2⟩, hLim⟩, hA4⟩, hA5⟩, hB3⟩, hB4⟩
                              rw [← stmtEq_eq _ hB12, hDst, exprEq_eq z hZ, exprEq_eq lim hLim,
                                  ← exprEq_eq eA1 hA12, ← exprEq_eq eA1 hA13, ← exprEq_eq eB1 hB12e,
                                  exprEq_eq eA4 hA4, exprEq_eq eA5 hA5, exprEq_eq eB3 hB3, exprEq_eq eB4 hB4]
                              have hEA := matchCleanedExpr_sound hMA hSolA hVerA
                              have hEB := matchCleanedExpr_sound hMB hSolB hVerB
                              have hTh := checkedMul_uintN_refines (dest := destTmp)
                                (panicStmt := pStmt)
                                hPos hLt256 hReady
                                (clean_lit_eval_helper oracle fields (.uintN bits) wA)
                                (clean_lit_eval_helper oracle fields (.uintN bits) wB)
                                hUn hDisj (isPanicStmtBool_sound hP)
                              unfold ExprSliceRefines at hTh
                              rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                              simp only [evalExprOne_lit, SolType.clean_idem, hUn,
                                List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
                              rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
                              have hEqA := hEA.trans hLitA.symm
                              have hEqB := hEB.trans hLitB.symm
                              have hMul := (evalExpr_bin_swap hEqA hEqB).2.2.1
                              have hDiv := (evalExpr_bin_swap hMul hEqA).2.2.2.1
                              have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
                              have hEqC1 := (evalExpr_bin_swap hEqA hLit0).2.2.2.2.2.2.2.2
                              have hEqC2 := (evalExpr_bin_swap hDiv hEqB).2.2.2.2.2.2.2.2
                              have hLitLim : Denote.evalExpr oracle fields dSt2 (.literal (2 ^ bits - 1)) = Denote.evalExpr oracle fields dSt2 (.literal (2 ^ bits - 1)) := rfl
                              have hLtLim := (evalExpr_bin_swap hLitLim hMul).2.2.2.2.2.2.2.1
                              have hPanicEq : Denote.execStmtList oracle fields dSt2 [pStmt2] =
                                  Denote.execStmtList oracle fields dSt2 [pStmt] := by
                                rw [Proofs.ControlFlow.execStmtList_singleton,
                                    Proofs.ControlFlow.execStmtList_singleton,
                                    (isPanicStmtBool_sound hP2) oracle fields dSt2,
                                    (isPanicStmtBool_sound hP) oracle fields dSt2]
                              have hInner :
                                  Denote.execStmtList oracle fields dSt2
                                    [.ite (.lt (.literal (2 ^ bits - 1)) (.mul eA1 eB1)) [pStmt2]
                                      [.assignVar destTmp (.mul eA1 eB1)]] =
                                  Denote.execStmtList oracle fields dSt2
                                    [.ite (.lt (.literal (2 ^ bits - 1)) (.mul (.literal wA.val) (.literal wB.val))) [pStmt]
                                      [.assignVar destTmp (.mul (.literal wA.val) (.literal wB.val))]] := by
                                simp only [Proofs.ControlFlow.execStmtList_singleton]
                                exact execStmt_ite_swap_eval hLtLim hPanicEq
                                  (by simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hMul])
                              have hOuter :
                                  Denote.execStmtList oracle fields dSt2
                                    [.ite (.eq (.div (.mul eA1 eB1) eA1) eB1)
                                      [.ite (.lt (.literal (2 ^ bits - 1)) (.mul eA1 eB1)) [pStmt2] [.assignVar destTmp (.mul eA1 eB1)]] [pStmt]] =
                                  Denote.execStmtList oracle fields dSt2
                                    [.ite (.eq (.div (.mul (.literal wA.val) (.literal wB.val)) (.literal wA.val)) (.literal wB.val))
                                      [.ite (.lt (.literal (2 ^ bits - 1)) (.mul (.literal wA.val) (.literal wB.val))) [pStmt] [.assignVar destTmp (.mul (.literal wA.val) (.literal wB.val))]] [pStmt]] := by
                                simp only [Proofs.ControlFlow.execStmtList_singleton]
                                exact execStmt_ite_swap_eval hEqC2 hInner rfl
                              have hSwap := execStmt_ite_swap_eval hEqC1 hInner hOuter
                              rw [hUn, hSwap]
                              simp only [Bool.not_false, Bool.and_true] at hTh ⊢
                              cases hOp : evalPureBinOp .mul (.uintN bits) true wA wB with
                              | ok res => rw [hOp] at hTh; exact hTh
                              | error bytes => rw [hOp] at hTh; exact hTh.1
  | div =>
    cases ty with
    | uintN bits =>
      simp only [checkCheckedBinOpGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨hPos, hLe256⟩, hG⟩
      cases guardStmt <;> try cases hG
      case ite cond tBr eBr =>
        cases cond <;> try cases hG
        case eq eB1 z =>
          rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
          rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
          cases asgn <;> try cases hG
          case assignVar dst rhsDiv =>
            cases rhsDiv <;> try cases hG
            case div eA1 eB2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hG
              rcases hG with ⟨⟨⟨⟨⟨hDst, hP⟩, hZ⟩, hBeq⟩, hMA⟩, hMB⟩
              rw [hDst, exprEq_eq z hZ, exprEq_eq eB1 hBeq]
              have hEA := matchCleanedExpr_sound hMA hSolA hVerA
              have hEB := matchCleanedExpr_sound hMB hSolB hVerB
              rw [exprEq_eq eB1 hBeq] at hEB
              have hTh := checkedDiv_uintN_refines (checked := checked) (dest := destTmp) (panicStmt := pStmt)
                hPos hLe256 hReady
                (clean_lit_eval_helper oracle fields (.uintN bits) wA)
                (clean_lit_eval_helper oracle fields (.uintN bits) wB)
                hDisj (isPanicStmtBool_sound hP)
              unfold ExprSliceRefines at hTh
              rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
              simp only [evalExprOne_lit, SolType.clean_idem,
                List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
              rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
              have hEqA := hEA.trans hLitA.symm
              have hEqB := hEB.trans hLitB.symm
              have hDiv := (evalExpr_bin_swap hEqA hEqB).2.2.2.1
              have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
              have hEqC := (evalExpr_bin_swap hEqB hLit0).2.2.2.2.2.2.2.2
              have hTBr : Denote.execStmtList oracle fields dSt2 [pStmt] =
                  Denote.execStmtList oracle fields dSt2 [pStmt] := rfl
              have hAsgn : Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.div eA1 eB2)] =
                  Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.div (.literal wA.val) (.literal wB.val))] := by
                simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hDiv]
              have hSwap := execStmt_ite_swap_eval hEqC hTBr hAsgn
              rw [hSwap]
              cases hOp : evalPureBinOp .div (.uintN bits) (checked && !sSt2.inUnchecked) wA wB with
              | ok res => rw [hOp] at hTh; exact hTh
              | error bytes => rw [hOp] at hTh; exact hTh.1
    | intN bits =>
      simp only [checkCheckedBinOpGuard, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, beq_iff_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨rfl, hUn⟩, ⟨hPos, hLe256⟩⟩, hMod8⟩, hG⟩
      cases guardStmt <;> try cases hG
      case ite cond tBr eBr =>
        cases cond <;> try cases hG
        case eq eB1 z =>
          rcases tBr with _ | ⟨divP, _ | _⟩ <;> try (simp at hG; done)
          rcases eBr with _ | ⟨ite2, _ | _⟩ <;> try (simp at hG; done)
          cases ite2 <;> try cases hG
          case ite cond2 tBr2 eBr2 =>
            cases cond2 <;> try cases hG
            case eq eA1 minLit =>
              rcases tBr2 with _ | ⟨ite3, _ | _⟩ <;> try (simp at hG; done)
              cases ite3 <;> try cases hG
              case ite cond3 tBr3 eBr3 =>
                cases cond3 <;> try cases hG
                case eq eB2 negOneLit =>
                  rcases tBr3 with _ | ⟨ovP, _ | _⟩ <;> try (simp at hG; done)
                  rcases eBr3 with _ | ⟨asgn1, _ | _⟩ <;> try (simp at hG; done)
                  cases asgn1 <;> try cases hG
                  case assignVar dst1 sd1 =>
                    cases sd1 <;> try cases hG
                    case sdiv eA2 eB3 =>
                      rcases eBr2 with _ | ⟨asgn2, _ | _⟩ <;> try (simp at hG; done)
                      cases asgn2 <;> try cases hG
                      case assignVar dst2 sd2 =>
                        cases sd2 <;> try cases hG
                        case sdiv eA3 eB4 =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hG
                          rcases hG with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDst1, hDst2⟩, hDP⟩, hOP⟩, hZ⟩, hMin⟩, hNeg1⟩, hA12⟩, hA13⟩, hB12⟩, hB13⟩, hB14⟩, hMA⟩, hMB⟩
                          rw [hDst1, hDst2, exprEq_eq z hZ, exprEq_eq minLit hMin, exprEq_eq negOneLit hNeg1,
                              ← exprEq_eq eA1 hA12, ← exprEq_eq eA1 hA13,
                              ← exprEq_eq eB1 hB12, ← exprEq_eq eB1 hB13, ← exprEq_eq eB1 hB14]
                          have hEA := matchCleanedExpr_sound hMA hSolA hVerA
                          have hEB := matchCleanedExpr_sound hMB hSolB hVerB
                          have hTh := checkedDiv_intN_refines (dest := destTmp)
                            (divPanicStmt := divP) (ovPanicStmt := ovP)
                            hPos hLe256 hMod8 hReady
                            (clean_lit_eval_helper oracle fields (.intN bits) wA)
                            (clean_lit_eval_helper oracle fields (.intN bits) wB)
                            hUn hDisj (isPanicStmtBool_sound hDP) (isPanicStmtBool_sound hOP)
                          unfold ExprSliceRefines at hTh
                          rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                          simp only [evalExprOne_lit, SolType.clean_idem, hUn,
                            List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
                          rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
                          have hEqA := hEA.trans hLitA.symm
                          have hEqB := hEB.trans hLitB.symm
                          have hSdiv := (evalExpr_bin_swap hEqA hEqB).2.2.2.2.1
                          have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
                          have hLitMin : Denote.evalExpr oracle fields dSt2 (.literal (2 ^ 256 - 2 ^ (bits - 1))) = Denote.evalExpr oracle fields dSt2 (.literal (2 ^ 256 - 2 ^ (bits - 1))) := rfl
                          have hLitNeg1 : Denote.evalExpr oracle fields dSt2 (.literal (2 ^ 256 - 1)) = Denote.evalExpr oracle fields dSt2 (.literal (2 ^ 256 - 1)) := rfl
                          have hEqC1 := (evalExpr_bin_swap hEqB hLit0).2.2.2.2.2.2.2.2
                          have hEqC2 := (evalExpr_bin_swap hEqA hLitMin).2.2.2.2.2.2.2.2
                          have hEqC3 := (evalExpr_bin_swap hEqB hLitNeg1).2.2.2.2.2.2.2.2
                          have hAsgn : Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.sdiv eA1 eB1)] =
                              Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.sdiv (.literal wA.val) (.literal wB.val))] := by
                            simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hSdiv]
                          have hTBr3 : Denote.execStmtList oracle fields dSt2 [ovP] =
                              Denote.execStmtList oracle fields dSt2 [ovP] := rfl
                          have hTBr1 : Denote.execStmtList oracle fields dSt2 [divP] =
                              Denote.execStmtList oracle fields dSt2 [divP] := rfl
                          have hIte3 := execStmt_ite_swap_eval hEqC3 hTBr3 hAsgn
                          have hIte3L : Denote.execStmtList oracle fields dSt2
                                [.ite (.eq eB1 (.literal (2 ^ 256 - 1))) [ovP] [.assignVar destTmp (.sdiv eA1 eB1)]] =
                              Denote.execStmtList oracle fields dSt2
                                [.ite (.eq (.literal wB.val) (.literal (2 ^ 256 - 1))) [ovP] [.assignVar destTmp (.sdiv (.literal wA.val) (.literal wB.val))]] := by
                            simp only [Proofs.ControlFlow.execStmtList_singleton]; exact hIte3
                          have hIte2 := execStmt_ite_swap_eval hEqC2 hIte3L hAsgn
                          have hIte2L : Denote.execStmtList oracle fields dSt2
                                [.ite (.eq eA1 (.literal (2 ^ 256 - 2 ^ (bits - 1))))
                                  [.ite (.eq eB1 (.literal (2 ^ 256 - 1))) [ovP] [.assignVar destTmp (.sdiv eA1 eB1)]]
                                  [.assignVar destTmp (.sdiv eA1 eB1)]] =
                              Denote.execStmtList oracle fields dSt2
                                [.ite (.eq (.literal wA.val) (.literal (2 ^ 256 - 2 ^ (bits - 1))))
                                  [.ite (.eq (.literal wB.val) (.literal (2 ^ 256 - 1))) [ovP] [.assignVar destTmp (.sdiv (.literal wA.val) (.literal wB.val))]]
                                  [.assignVar destTmp (.sdiv (.literal wA.val) (.literal wB.val))]] := by
                            simp only [Proofs.ControlFlow.execStmtList_singleton]; exact hIte2
                          have hSwap := execStmt_ite_swap_eval hEqC1 hTBr1 hIte2L
                          rw [hUn, hSwap]
                          simp only [Bool.not_false, Bool.and_true] at hTh ⊢
                          cases hOp : evalPureBinOp .div (.intN bits) true wA wB with
                          | ok res => rw [hOp] at hTh; exact hTh
                          | error bytes => rw [hOp] at hTh; exact hTh.1
    | _ => cases hGuard
  | mod =>
    cases ty with
    | uintN bits =>
      simp only [checkCheckedBinOpGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨hPos, hLe256⟩, hG⟩
      cases guardStmt <;> try cases hG
      case ite cond tBr eBr =>
        cases cond <;> try cases hG
        case eq eB1 z =>
          rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hG; done)
          rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
          cases asgn <;> try cases hG
          case assignVar dst rhsMod =>
            cases rhsMod <;> try cases hG
            case mod eA1 eB2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hG
              rcases hG with ⟨⟨⟨⟨⟨hDst, hP⟩, hZ⟩, hBeq⟩, hMA⟩, hMB⟩
              rw [hDst, exprEq_eq z hZ, exprEq_eq eB1 hBeq]
              have hEA := matchCleanedExpr_sound hMA hSolA hVerA
              have hEB := matchCleanedExpr_sound hMB hSolB hVerB
              rw [exprEq_eq eB1 hBeq] at hEB
              have hTh := checkedMod_uintN_refines (checked := checked) (dest := destTmp) (panicStmt := pStmt)
                hPos hLe256 hReady
                (clean_lit_eval_helper oracle fields (.uintN bits) wA)
                (clean_lit_eval_helper oracle fields (.uintN bits) wB)
                hDisj (isPanicStmtBool_sound hP)
              unfold ExprSliceRefines at hTh
              rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
              simp only [evalExprOne_lit, SolType.clean_idem,
                List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
              rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
              have hEqA := hEA.trans hLitA.symm
              have hEqB := hEB.trans hLitB.symm
              have hMod := (evalExpr_bin_swap hEqA hEqB).2.2.2.2.2.1
              have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
              have hEqC := (evalExpr_bin_swap hEqB hLit0).2.2.2.2.2.2.2.2
              have hTBr : Denote.execStmtList oracle fields dSt2 [pStmt] =
                  Denote.execStmtList oracle fields dSt2 [pStmt] := rfl
              have hAsgn : Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.mod eA1 eB2)] =
                  Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.mod (.literal wA.val) (.literal wB.val))] := by
                simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hMod]
              have hSwap := execStmt_ite_swap_eval hEqC hTBr hAsgn
              rw [hSwap]
              cases hOp : evalPureBinOp .mod (.uintN bits) (checked && !sSt2.inUnchecked) wA wB with
              | ok res => rw [hOp] at hTh; exact hTh
              | error bytes => rw [hOp] at hTh; exact hTh.1
    | intN bits =>
      simp only [checkCheckedBinOpGuard, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hGuard
      rcases hGuard with ⟨⟨⟨hPos, hLe256⟩, hMod8⟩, hG⟩
      cases guardStmt <;> try cases hG
      case ite cond tBr eBr =>
        cases cond <;> try cases hG
        case eq eB1 z =>
          rcases tBr with _ | ⟨divP, _ | _⟩ <;> try (simp at hG; done)
          rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hG; done)
          cases asgn <;> try cases hG
          case assignVar dst rhsSmod =>
            cases rhsSmod <;> try cases hG
            case smod eA1 eB2 =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hG
              rcases hG with ⟨⟨⟨⟨⟨hDst, hDP⟩, hZ⟩, hBeq⟩, hMA⟩, hMB⟩
              rw [hDst, exprEq_eq z hZ, exprEq_eq eB1 hBeq]
              have hEA := matchCleanedExpr_sound hMA hSolA hVerA
              have hEB := matchCleanedExpr_sound hMB hSolB hVerB
              rw [exprEq_eq eB1 hBeq] at hEB
              have hTh := checkedMod_intN_refines (checked := checked) (dest := destTmp) (panicStmt := divP)
                hPos hLe256 hMod8 hReady
                (clean_lit_eval_helper oracle fields (.intN bits) wA)
                (clean_lit_eval_helper oracle fields (.intN bits) wB)
                hDisj (isPanicStmtBool_sound hDP)
              unfold ExprSliceRefines at hTh
              rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
              simp only [evalExprOne_lit, SolType.clean_idem,
                List.nil_append, Proofs.ControlFlow.execStmtList_singleton] at hTh
              rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
              have hEqA := hEA.trans hLitA.symm
              have hEqB := hEB.trans hLitB.symm
              have hSmod := (evalExpr_bin_swap hEqA hEqB).2.2.2.2.2.2.1
              have hLit0 : Denote.evalExpr oracle fields dSt2 (.literal 0) = Denote.evalExpr oracle fields dSt2 (.literal 0) := rfl
              have hEqC := (evalExpr_bin_swap hEqB hLit0).2.2.2.2.2.2.2.2
              have hTBr : Denote.execStmtList oracle fields dSt2 [divP] =
                  Denote.execStmtList oracle fields dSt2 [divP] := rfl
              have hAsgn : Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.smod eA1 eB2)] =
                  Denote.execStmtList oracle fields dSt2 [.assignVar destTmp (.smod (.literal wA.val) (.literal wB.val))] := by
                simp [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hSmod]
              have hSwap := execStmt_ite_swap_eval hEqC hTBr hAsgn
              rw [hSwap]
              cases hOp : evalPureBinOp .mod (.intN bits) (checked && !sSt2.inUnchecked) wA wB with
              | ok res => rw [hOp] at hTh; exact hTh
              | error bytes => rw [hOp] at hTh; exact hTh.1
    | _ => cases hGuard
  | _ => cases hGuard

theorem checkCheckedSignedNarrowTail_sound
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {lmap : LocalBindings} {initialWorld : Verity.ContractState}
    {sSt0 sSt1 sSt2 : SolState} {dSt2 : DenoteState}
    {op : SolBinOp} {ty : SolType} {checked : Bool} {auxVar destTmp : String}
    {sA sB : SolExpr} {vA vB : Expr} {tail3 : List Stmt} {wA wB : Word}
    (hRef2 : SolStateRefinesDenote lmap.toLocalMap errs sSt2 dSt2 initialWorld)
    (hCleanA : solExprAlwaysCleanFor ty sA = true)
    (hCleanB : solExprAlwaysCleanFor ty sB = true)
    (hTail : checkCheckedSignedNarrowTail op ty checked sSt2.inUnchecked lmap auxVar destTmp
      sA sB vA vB tail3 = true)
    (hSolA : (evalExpr fuel c oracle assumed sSt0 sA).toOne = .ok wA sSt1)
    (hSolB : (evalExpr fuel c oracle assumed sSt1 sB).toOne = .ok wB sSt2)
    (hVerA : Denote.evalExpr oracle fields dSt2 vA = some wA.val)
    (hVerB : Denote.evalExpr oracle fields dSt2 vB = some wB.val) :
    match evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
    | .ok res =>
        ∃ dSt3,
          Denote.execStmtList oracle fields dSt2 tail3 = .continue dSt3 ∧
          SolStateRefinesDenote lmap.toLocalMap errs sSt2 dSt3 initialWorld ∧
          Denote.evalExpr oracle fields dSt3 (.localVar destTmp) = some res.val
    | .error bytes =>
        Denote.execStmtList oracle fields dSt2 tail3 = .revertWithData bytes := by
  have hWA : ty.clean wA = wA := solExprAlwaysCleanFor_sound hCleanA hSolA
  have hWB : ty.clean wB = wB := solExprAlwaysCleanFor_sound hCleanB hSolB
  have hReady := lit_bin_ready (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed)
    (fields := fields) ty wA wB hRef2
  have hLitA : Denote.evalExpr oracle fields dSt2 (.literal (ty.clean wA).val) = some (ty.clean wA).val :=
    evalExpr_literal_of_lt oracle fields dSt2 (ty.clean wA).isLt
  have hLitB : Denote.evalExpr oracle fields dSt2 (.literal (ty.clean wB).val) = some (ty.clean wB).val :=
    evalExpr_literal_of_lt oracle fields dSt2 (ty.clean wB).isLt
  unfold checkCheckedSignedNarrowTail at hTail
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hTail
  rcases hTail with ⟨⟨⟨⟨⟨rfl, hUn⟩, hNe⟩, hDisjAux⟩, hDisjDest⟩, hTy⟩
  cases ty <;> try cases hTy
  case intN bits =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTy
    rcases hTy with ⟨⟨⟨hPos, hLt256⟩, hMod8⟩, hOpT⟩
    cases op <;> try cases hOpT
    case add =>
      rcases tail3 with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩ <;> try (simp at hOpT; done)
      cases s1 <;> try (simp at hOpT; done)
      case letVar sv rhs1 =>
        cases s2 <;> try (simp at hOpT; done)
        case letVar dv z =>
          cases s3 <;> try (simp at hOpT; done)
          case ite cond tBr eBr =>
            cases rhs1 <;> try (simp at hOpT; done)
            case add eA eB =>
              cases cond <;> try (simp at hOpT; done)
              case eq l1 se1 =>
                cases l1 <;> try (simp at hOpT; done)
                case localVar sv1 =>
                  cases se1 <;> try (simp at hOpT; done)
                  case signextend idx l2 =>
                    cases l2 <;> try (simp at hOpT; done)
                    case localVar sv2 =>
                      rcases tBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hOpT; done)
                      cases asgn <;> try (simp at hOpT; done)
                      case assignVar dv2 l3 =>
                        cases l3 <;> try (simp at hOpT; done)
                        case localVar sv3 =>
                          rcases eBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hOpT; done)
                          simp only [Bool.and_eq_true, beq_iff_eq] at hOpT
                          rcases hOpT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSv, hSv1⟩, hSv2⟩, hSv3⟩, hDv⟩, hDv2⟩, hZ⟩, hIdx⟩, hP⟩, hMA⟩, hMB⟩
                          rw [hSv, hSv1, hSv2, hSv3, hDv, hDv2, exprEq_eq z hZ, exprEq_eq idx hIdx]
                          have hEA := matchCleanedExpr_sound hMA hSolA hVerA
                          have hEB := matchCleanedExpr_sound hMB hSolB hVerB
                          have hTh := checkedAdd_intN_narrow_refines (sumVar := auxVar) (dest := destTmp)
                            (panicStmt := pStmt) hPos hLt256 hMod8 hReady
                            (clean_lit_eval_helper oracle fields (.intN bits) wA)
                            (clean_lit_eval_helper oracle fields (.intN bits) wB)
                            hUn (LocalBindings.disjointTarget_sound hDisjAux)
                            (LocalBindings.disjointTarget_sound hDisjDest) hNe
                            (isPanicStmtBool_sound hP)
                          unfold ExprSliceRefines at hTh
                          rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                          simp only [evalExprOne_lit, SolType.clean_idem, hUn, List.nil_append] at hTh
                          rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
                          have hAdd := (evalExpr_bin_swap (hEA.trans hLitA.symm) (hEB.trans hLitB.symm)).1
                          have hLetEq : Denote.execStmt oracle fields dSt2 (.letVar auxVar (.add eA eB)) =
                              Denote.execStmt oracle fields dSt2 (.letVar auxVar (.add (.literal wA.val) (.literal wB.val))) := by
                            simp [Denote.execStmt, hAdd]
                          rw [hUn]
                          simp only [Proofs.ControlFlow.execStmtList_cons, hLetEq, Bool.not_false, Bool.and_true] at hTh ⊢
                          cases hOp : evalPureBinOp .add (.intN bits) true wA wB with
                          | ok res => rw [hOp] at hTh; exact hTh
                          | error bytes => rw [hOp] at hTh; exact hTh.1
    case sub =>
      rcases tail3 with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩⟩ <;> try (simp at hOpT; done)
      cases s1 <;> try (simp at hOpT; done)
      case letVar sv rhs1 =>
        cases s2 <;> try (simp at hOpT; done)
        case letVar dv z =>
          cases s3 <;> try (simp at hOpT; done)
          case ite cond tBr eBr =>
            cases rhs1 <;> try (simp at hOpT; done)
            case sub eA eB =>
              cases cond <;> try (simp at hOpT; done)
              case eq l1 se1 =>
                cases l1 <;> try (simp at hOpT; done)
                case localVar sv1 =>
                  cases se1 <;> try (simp at hOpT; done)
                  case signextend idx l2 =>
                    cases l2 <;> try (simp at hOpT; done)
                    case localVar sv2 =>
                      rcases tBr with _ | ⟨asgn, _ | _⟩ <;> try (simp at hOpT; done)
                      cases asgn <;> try (simp at hOpT; done)
                      case assignVar dv2 l3 =>
                        cases l3 <;> try (simp at hOpT; done)
                        case localVar sv3 =>
                          rcases eBr with _ | ⟨pStmt, _ | _⟩ <;> try (simp at hOpT; done)
                          simp only [Bool.and_eq_true, beq_iff_eq] at hOpT
                          rcases hOpT with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSv, hSv1⟩, hSv2⟩, hSv3⟩, hDv⟩, hDv2⟩, hZ⟩, hIdx⟩, hP⟩, hMA⟩, hMB⟩
                          rw [hSv, hSv1, hSv2, hSv3, hDv, hDv2, exprEq_eq z hZ, exprEq_eq idx hIdx]
                          have hEA := matchCleanedExpr_sound hMA hSolA hVerA
                          have hEB := matchCleanedExpr_sound hMB hSolB hVerB
                          have hTh := checkedSub_intN_narrow_refines (diffVar := auxVar) (dest := destTmp)
                            (panicStmt := pStmt) hPos hLt256 hMod8 hReady
                            (clean_lit_eval_helper oracle fields (.intN bits) wA)
                            (clean_lit_eval_helper oracle fields (.intN bits) wB)
                            hUn (LocalBindings.disjointTarget_sound hDisjAux)
                            (LocalBindings.disjointTarget_sound hDisjDest) hNe
                            (isPanicStmtBool_sound hP)
                          unfold ExprSliceRefines at hTh
                          rw [evalExprOne_binOp_eager _ _ _ _ _ _ _ _ _ (by decide) (by decide)] at hTh
                          simp only [evalExprOne_lit, SolType.clean_idem, hUn, List.nil_append] at hTh
                          rw [hWA] at hTh hLitA hEA; rw [hWB] at hTh hLitB hEB
                          have hSub := (evalExpr_bin_swap (hEA.trans hLitA.symm) (hEB.trans hLitB.symm)).2.1
                          have hLetEq : Denote.execStmt oracle fields dSt2 (.letVar auxVar (.sub eA eB)) =
                              Denote.execStmt oracle fields dSt2 (.letVar auxVar (.sub (.literal wA.val) (.literal wB.val))) := by
                            simp [Denote.execStmt, hSub]
                          rw [hUn]
                          simp only [Proofs.ControlFlow.execStmtList_cons, hLetEq, Bool.not_false, Bool.and_true] at hTh ⊢
                          cases hOp : evalPureBinOp .sub (.intN bits) true wA wB with
                          | ok res => rw [hOp] at hTh; exact hTh
                          | error bytes => rw [hOp] at hTh; exact hTh.1

theorem verifyExpr_binOpCheckedArith_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {op : SolBinOp} {ty : SolType} {checked : Bool} {sA sB : SolExpr}
    {preA preB tailStmts : List Stmt} {vA vB : Expr} {destTmp : String}
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hPres : exprPreservedAcrossStmts preB vA = true)
    (hA : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sA preA [vA])
    (hB : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sB preB [vB])
    (hStep : ∀ wA wB sSt0 sSt1 sSt2 dSt2,
      sSt2.inUnchecked = inUnchecked →
      SolStateRefinesDenote lmap.toLocalMap errs sSt2 dSt2 initialWorld →
      (evalExpr fuel c oracle assumed sSt0 sA).toOne = .ok wA sSt1 →
      (evalExpr fuel c oracle assumed sSt1 sB).toOne = .ok wB sSt2 →
      Denote.evalExpr oracle fields dSt2 vA = some wA.val →
      Denote.evalExpr oracle fields dSt2 vB = some wB.val →
      match evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
      | .ok res =>
          ∃ dSt3,
            Denote.execStmtList oracle fields dSt2 tailStmts = .continue dSt3 ∧
            SolStateRefinesDenote lmap.toLocalMap errs sSt2 dSt3 initialWorld ∧
            Denote.evalExpr oracle fields dSt3 (.localVar destTmp) = some res.val
      | .error bytes =>
          Denote.execStmtList oracle fields dSt2 tailStmts = .revertWithData bytes) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.binOp op ty checked sA sB) (preA ++ preB ++ tailStmts) [.localVar destTmp] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have h1 := hA.toOne sState dState hUnchk hRef
  rw [evalExpr_binOp_eager hNotAnd hNotOr]
  cases hEvalA : (evalExpr fuel c oracle assumed sState sA).toOne with
  | rev bytes cp =>
      rw [hEvalA] at h1
      rw [List.append_assoc]
      exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
  | outOfFuel => rw [hEvalA] at h1; exact False.elim h1
  | ok wA sSt1 =>
      rw [hEvalA] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hPreA, hRef1, hVerA1⟩
      have h2 := hB.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEvalB : (evalExpr fuel c oracle assumed sSt1 sB).toOne with
      | rev bytes cp =>
          rw [hEvalB] at h2
          rcases h2 with ⟨hRevB, hSnap⟩
          rw [hAddr1] at hSnap
          dsimp only
          rw [List.append_assoc, execStmtList_append_continue _ hPreA]
          exact ⟨execStmtList_append_revertWithData _ hRevB, hSnap⟩
      | outOfFuel => rw [hEvalB] at h2; exact False.elim h2
      | ok wB sSt2 =>
          rw [hEvalB] at h2
          dsimp only
          rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreB, hRef2, hVerB2⟩
          have hVerA2 : Denote.evalExpr oracle fields dSt2 vA = some wA.val := by
            rw [exprPreservedAcrossStmts_sound hPres hPreB hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact hVerA1
          have hSt := hStep wA wB sState sSt1 sSt2 dSt2 ((hUn2.trans hUn1).trans hUnchk)
            hRef2 hEvalA hEvalB hVerA2 hVerB2
          cases hOp : evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
          | ok res =>
              rw [hOp] at hSt
              rcases hSt with ⟨dSt3, hExecT, hRef3, hEvalD⟩
              refine ⟨res, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
                dSt3, ?_, hRef3, hEvalD⟩
              rw [List.append_assoc, execStmtList_append_continue _ hPreA,
                  execStmtList_append_continue _ hPreB, hExecT]
          | error bytes =>
              rw [hOp] at hSt
              have hSnap := hRef2.checkpointMatches
              rw [hAddr2, hAddr1] at hSnap
              refine ⟨?_, hSnap⟩
              rw [List.append_assoc, execStmtList_append_continue _ hPreA,
                  execStmtList_append_continue _ hPreB, hSt]

theorem verifyExpr_binOpShortCircuit_logAnd_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt} {vLhs vRhs : Expr} {destTmp : String}
    (hDisj : lmap.toLocalMap.disjointTarget destTmp)
    (hLhs : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld lhs vLhsPre [vLhs])
    (hRhs : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld rhs vRhsPre [vRhs])
    (hCase :
      ((stmtListAssignedVars vLhsPre).contains destTmp = false) ∨
      (exprFreeOfLocal destTmp vLhs = true ∧ solExprAlwaysCleanFor .bool rhs = true)) :
    ∀ vPre,
      (vPre = .letVar destTmp (.literal 0) :: (vLhsPre ++ [.ite vLhs (vRhsPre ++ [.assignVar destTmp (.logicalNot (.eq vRhs (.literal 0)))]) []]) ∧
        (stmtListAssignedVars vLhsPre).contains destTmp = false) ∨
      (vPre = vLhsPre ++ [.letVar destTmp vLhs, .ite vLhs (vRhsPre ++ [.assignVar destTmp vRhs]) []] ∧
        exprFreeOfLocal destTmp vLhs = true ∧ solExprAlwaysCleanFor .bool rhs = true) →
      ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
        (.binOp .logAnd ty checked lhs rhs) vPre [.localVar destTmp] := by
  intro vPre hForm
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  rw [evalExpr_logAnd]
  rcases hForm with ⟨rfl, hNotAsgn⟩ | ⟨rfl, hFree, hCleanRhs⟩
  · -- Pattern 1: `.letVar destTmp (.literal 0) :: vLhsPre ++ [.ite vLhs (vRhsPre ++ [.assignVar destTmp (!!vRhs)]) []]`
    rcases deadTemp_letVar_preserves hRef hDisj (show Denote.evalExpr oracle fields dState (.literal 0) = some 0 from rfl) with ⟨hLet0, hRef0⟩
    let dState0 : DenoteState := { dState with bindings := Denote.bindValue dState.bindings destTmp 0 }
    have hL := hLhs.toOne sState dState0 hUnchk hRef0
    cases hEvalL : (evalExpr fuel c oracle assumed sState lhs).toOne with
    | rev bytes cp =>
        rw [hEvalL] at hL
        rw [Proofs.ControlFlow.execStmtList_cons, hLet0]
        exact ⟨execStmtList_append_revertWithData _ hL.1, hL.2⟩
    | outOfFuel => rw [hEvalL] at hL; exact False.elim hL
    | ok wL sSt1 =>
        rw [hEvalL] at hL
        dsimp only
        rcases hL with ⟨hAddr1, hTx1, hUn1, dSt1, hPreL, hRef1, hEvalVL⟩
        rw [Proofs.ControlFlow.execStmtList_cons, hLet0]
        dsimp only
        rw [execStmtList_append_continue _ hPreL,
            Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hEvalVL]
        by_cases hz : wL.val = 0
        · simp only [hz, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, Proofs.ControlFlow.execStmtList_nil]
          have hNotMem : destTmp ∉ stmtListAssignedVars vLhsPre := by
            intro hm; have := List.contains_iff_mem.mpr hm; rw [this] at hNotAsgn; cases hNotAsgn
          have hPres0 := execStmtList_preserves_unwritten_binding hNotMem hPreL
          refine ⟨Word.zero, rfl, hAddr1, hTx1, hUn1, dSt1, rfl, hRef1, ?_⟩
          simp [Denote.evalExpr, hPres0, dState0, Proofs.ModularCalls.lookupValue_bindValue_same]
        · have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hz
          simp only [hz, ↓reduceIte, hBne]
          have hR := hRhs.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
          cases hEvalR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
          | rev bytes cp =>
              rw [hEvalR] at hR
              rw [hAddr1] at hR
              exact ⟨execStmtList_append_revertWithData _ hR.1, hR.2⟩
          | outOfFuel => rw [hEvalR] at hR; exact False.elim hR
          | ok wR sSt2 =>
              rw [hEvalR] at hR
              rcases hR with ⟨hAddr2, hTx2, hUn2, dSt2, hPreR, hRef2, hEvalVR⟩
              have hNeqZ := evalExpr_verityNeqZero hEvalVR
              rcases deadTemp_assignVar_preserves hRef2 hDisj hNeqZ with ⟨hAsgn, hRef3⟩
              dsimp only [verityNeqZero] at hAsgn
              refine ⟨wordOfBool (wR.val != 0), rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
                _, ?_, hRef3, ?_⟩
              · rw [execStmtList_append_continue _ hPreR, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
              · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
  · -- Pattern 2: `vLhsPre ++ [.letVar destTmp vLhs, .ite vLhs (vRhsPre ++ [.assignVar destTmp vRhs]) []]`
    have hL := hLhs.toOne sState dState hUnchk hRef
    cases hEvalL : (evalExpr fuel c oracle assumed sState lhs).toOne with
    | rev bytes cp =>
        rw [hEvalL] at hL
        exact ⟨execStmtList_append_revertWithData _ hL.1, hL.2⟩
    | outOfFuel => rw [hEvalL] at hL; exact False.elim hL
    | ok wL sSt1 =>
        rw [hEvalL] at hL
        rcases hL with ⟨hAddr1, hTx1, hUn1, dSt1, hPreL, hRef1, hEvalVL⟩
        rcases deadTemp_letVar_preserves hRef1 hDisj hEvalVL with ⟨hLetL, hRef1'⟩
        let dSt1' : DenoteState := { dSt1 with bindings := Denote.bindValue dSt1.bindings destTmp wL.val }
        have hEvalVL' : Denote.evalExpr oracle fields dSt1' vLhs = some wL.val := by
          rw [evalExpr_bindValue_of_free oracle fields dSt1 destTmp wL.val vLhs hFree]; exact hEvalVL
        rw [execStmtList_append_continue _ hPreL, Proofs.ControlFlow.execStmtList_cons, hLetL]
        dsimp only
        rw [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hEvalVL']
        dsimp only
        by_cases hz : wL.val = 0
        · have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
          rw [if_pos hz, if_neg hNotBne, Proofs.ControlFlow.execStmtList_nil]
          refine ⟨Word.zero, rfl, hAddr1, hTx1, hUn1, dSt1', rfl, hRef1', ?_⟩
          simp [Denote.evalExpr, dSt1', Proofs.ModularCalls.lookupValue_bindValue_same, hz]
        · have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hz
          rw [if_neg hz, if_pos hBne]
          have hR := hRhs.toOne sSt1 dSt1' (hUn1.trans hUnchk) hRef1'
          cases hEvalR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
          | rev bytes cp =>
              rw [hEvalR] at hR
              rw [hAddr1] at hR
              exact ⟨execStmtList_append_revertWithData _ hR.1, hR.2⟩
          | outOfFuel => rw [hEvalR] at hR; exact False.elim hR
          | ok wR sSt2 =>
              rw [hEvalR] at hR
              rcases hR with ⟨hAddr2, hTx2, hUn2, dSt2, hPreR, hRef2, hEvalVR⟩
              have hCleanW := solExprAlwaysCleanFor_sound hCleanRhs hEvalR
              have hEqBool : wR = wordOfBool (wR.val != 0) := by
                rw [← hCleanW]
                apply Fin.ext
                unfold SolType.clean wordOfBool
                by_cases hrz : wR.val = 0
                · simp [hrz]
                · simp [hrz, Word.val_ofNatModulo, wordModulus]
              rcases deadTemp_assignVar_preserves hRef2 hDisj hEvalVR with ⟨hAsgn, hRef3⟩
              refine ⟨wordOfBool (wR.val != 0), rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
                _, ?_, hRef3, ?_⟩
              · rw [execStmtList_append_continue _ hPreR, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
              · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same, ← hEqBool]

theorem verifyExpr_binOpShortCircuit_logOr_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt} {vLhs vRhs : Expr} {destTmp : String}
    (hDisj : lmap.toLocalMap.disjointTarget destTmp)
    (hLhs : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld lhs vLhsPre [vLhs])
    (hRhs : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld rhs vRhsPre [vRhs]) :
    ∀ vPre,
      (vPre = .letVar destTmp (.literal 1) :: (vLhsPre ++ [.ite vLhs [] (vRhsPre ++ [.assignVar destTmp (.logicalNot (.eq vRhs (.literal 0)))])]) ∧
        (stmtListAssignedVars vLhsPre).contains destTmp = false) ∨
      (vPre = vLhsPre ++ [.letVar destTmp vLhs, .ite vLhs [] (vRhsPre ++ [.assignVar destTmp vRhs])] ∧
        exprFreeOfLocal destTmp vLhs = true ∧ solExprAlwaysCleanFor .bool lhs = true ∧
        solExprAlwaysCleanFor .bool rhs = true) →
      ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
        (.binOp .logOr ty checked lhs rhs) vPre [.localVar destTmp] := by
  intro vPre hForm
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  rw [evalExpr_logOr]
  rcases hForm with ⟨rfl, hNotAsgn⟩ | ⟨rfl, hFree, hCleanLhs, hCleanRhs⟩
  · rcases deadTemp_letVar_preserves hRef hDisj (show Denote.evalExpr oracle fields dState (.literal 1) = some 1 from rfl) with ⟨hLet1, hRef0⟩
    let dState0 : DenoteState := { dState with bindings := Denote.bindValue dState.bindings destTmp 1 }
    have hL := hLhs.toOne sState dState0 hUnchk hRef0
    cases hEvalL : (evalExpr fuel c oracle assumed sState lhs).toOne with
    | rev bytes cp =>
        rw [hEvalL] at hL
        rw [Proofs.ControlFlow.execStmtList_cons, hLet1]
        exact ⟨execStmtList_append_revertWithData _ hL.1, hL.2⟩
    | outOfFuel => rw [hEvalL] at hL; exact False.elim hL
    | ok wL sSt1 =>
        rw [hEvalL] at hL
        dsimp only
        rcases hL with ⟨hAddr1, hTx1, hUn1, dSt1, hPreL, hRef1, hEvalVL⟩
        rw [Proofs.ControlFlow.execStmtList_cons, hLet1]
        dsimp only
        rw [execStmtList_append_continue _ hPreL,
            Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hEvalVL]
        dsimp only
        by_cases hnz : wL.val ≠ 0
        · have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hnz
          rw [if_pos hnz, if_pos hBne, Proofs.ControlFlow.execStmtList_nil]
          have hNotMem : destTmp ∉ stmtListAssignedVars vLhsPre := by
            intro hm; have := List.contains_iff_mem.mpr hm; rw [this] at hNotAsgn; cases hNotAsgn
          have hPres1 := execStmtList_preserves_unwritten_binding hNotMem hPreL
          refine ⟨Word.ofNatModulo 1, rfl, hAddr1, hTx1, hUn1, dSt1, rfl, hRef1, ?_⟩
          simp only [Denote.evalExpr, hPres1, dState0, Proofs.ModularCalls.lookupValue_bindValue_same,
            wordOfNatModulo_one_val, Option.some.injEq]
        · have hz : wL.val = 0 := Classical.not_not.mp hnz
          have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
          rw [if_neg hnz, if_neg hNotBne]
          have hR := hRhs.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
          cases hEvalR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
          | rev bytes cp =>
              rw [hEvalR] at hR
              rw [hAddr1] at hR
              exact ⟨execStmtList_append_revertWithData _ hR.1, hR.2⟩
          | outOfFuel => rw [hEvalR] at hR; exact False.elim hR
          | ok wR sSt2 =>
              rw [hEvalR] at hR
              rcases hR with ⟨hAddr2, hTx2, hUn2, dSt2, hPreR, hRef2, hEvalVR⟩
              have hNeqZ := evalExpr_verityNeqZero hEvalVR
              rcases deadTemp_assignVar_preserves hRef2 hDisj hNeqZ with ⟨hAsgn, hRef3⟩
              dsimp only [verityNeqZero] at hAsgn
              refine ⟨wordOfBool (wR.val != 0), rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
                _, ?_, hRef3, ?_⟩
              · rw [execStmtList_append_continue _ hPreR, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
              · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
  · have hL := hLhs.toOne sState dState hUnchk hRef
    cases hEvalL : (evalExpr fuel c oracle assumed sState lhs).toOne with
    | rev bytes cp =>
        rw [hEvalL] at hL
        exact ⟨execStmtList_append_revertWithData _ hL.1, hL.2⟩
    | outOfFuel => rw [hEvalL] at hL; exact False.elim hL
    | ok wL sSt1 =>
        rw [hEvalL] at hL
        rcases hL with ⟨hAddr1, hTx1, hUn1, dSt1, hPreL, hRef1, hEvalVL⟩
        rcases deadTemp_letVar_preserves hRef1 hDisj hEvalVL with ⟨hLetL, hRef1'⟩
        let dSt1' : DenoteState := { dSt1 with bindings := Denote.bindValue dSt1.bindings destTmp wL.val }
        have hEvalVL' : Denote.evalExpr oracle fields dSt1' vLhs = some wL.val := by
          rw [evalExpr_bindValue_of_free oracle fields dSt1 destTmp wL.val vLhs hFree]; exact hEvalVL
        rw [execStmtList_append_continue _ hPreL, Proofs.ControlFlow.execStmtList_cons, hLetL]
        dsimp only
        rw [Proofs.ControlFlow.execStmtList_singleton, Denote.execStmt, hEvalVL']
        dsimp only
        by_cases hnz : wL.val ≠ 0
        · have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hnz
          rw [if_pos hnz, if_pos hBne, Proofs.ControlFlow.execStmtList_nil]
          have hCleanWL := solExprAlwaysCleanFor_sound hCleanLhs hEvalL
          have hWOne : wL.val = 1 := by
            rw [← hCleanWL]; unfold SolType.clean; rw [if_neg hnz]; decide
          refine ⟨Word.ofNatModulo 1, rfl, hAddr1, hTx1, hUn1, dSt1', rfl, hRef1', ?_⟩
          simp only [Denote.evalExpr, dSt1', Proofs.ModularCalls.lookupValue_bindValue_same,
            hWOne, wordOfNatModulo_one_val, Option.some.injEq]
        · have hz : wL.val = 0 := Classical.not_not.mp hnz
          have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
          rw [if_neg hnz, if_neg hNotBne]
          have hR := hRhs.toOne sSt1 dSt1' (hUn1.trans hUnchk) hRef1'
          cases hEvalR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
          | rev bytes cp =>
              rw [hEvalR] at hR
              rw [hAddr1] at hR
              exact ⟨execStmtList_append_revertWithData _ hR.1, hR.2⟩
          | outOfFuel => rw [hEvalR] at hR; exact False.elim hR
          | ok wR sSt2 =>
              rw [hEvalR] at hR
              rcases hR with ⟨hAddr2, hTx2, hUn2, dSt2, hPreR, hRef2, hEvalVR⟩
              have hCleanWR := solExprAlwaysCleanFor_sound hCleanRhs hEvalR
              have hEqBool : wR = wordOfBool (wR.val != 0) := by
                rw [← hCleanWR]
                apply Fin.ext
                unfold SolType.clean wordOfBool
                by_cases hrz : wR.val = 0
                · simp [hrz]
                · simp [hrz, Word.val_ofNatModulo, wordModulus]
              rcases deadTemp_assignVar_preserves hRef2 hDisj hEvalVR with ⟨hAsgn, hRef3⟩
              refine ⟨wordOfBool (wR.val != 0), rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1,
                _, ?_, hRef3, ?_⟩
              · rw [execStmtList_append_continue _ hPreR, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
              · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same, ← hEqBool]

theorem verifyExpr_castScalar_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {fromTy toTy : SolType} {sArg : SolExpr} {vPre : List Stmt} {vArg vOut : Expr}
    (hShape : checkScalarCastShape fromTy toTy sArg vArg vOut = true)
    (hArg : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sArg vPre [vArg]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.cast fromTy toTy sArg) vPre [vOut] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have hA := hArg.toOne sState dState hUnchk hRef
  rw [evalExpr]
  cases hEvalA : (evalExpr fuel c oracle assumed sState sArg).toOne with
  | rev bytes cp => rw [hEvalA] at hA; exact hA
  | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
  | ok argW sSt1 =>
      rw [hEvalA] at hA
      dsimp only
      rcases hA with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hVerA⟩
      unfold checkScalarCastShape at hShape
      by_cases hDir : IsDirectCleanCast fromTy toTy = true
      · simp only [hDir, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true] at hShape
        rw [evalCast_of_isDirectCleanCast argW hDir]
        refine ⟨toTy.clean (fromTy.clean argW), rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
        rcases hShape with ⟨hEq, hCl⟩ | hEq
        · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
          exact cleanVerityExpr_evalExpr toTy hVerA
        · rw [exprEq_eq vOut hEq]
          exact cleanVerityExpr_evalExpr toTy (cleanVerityExpr_evalExpr fromTy hVerA)
      · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hShape
        cases fromTy <;> cases toTy <;> try cases hShape
        case bytesN.uintN n bits =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨hLe32, hC⟩
          have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
          have hShiftEv : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
              some (Word.ofNatModulo (8 * (32 - n))).val := by
            rw [Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
            exact evalExpr_literal_of_lt oracle fields dSt1 hShiftLt
          unfold evalCast
          refine ⟨(SolType.uintN bits).clean (((SolType.bytesN n).clean argW).shiftRight (Word.ofNatModulo (8 * (32 - n)))),
            rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          rcases hC with ⟨hEq, hCl⟩ | hEq
          · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
            exact cleanVerityExpr_evalExpr (.uintN bits) (evalExpr_shr_word hShiftEv hVerA)
          · rw [exprEq_eq vOut hEq]
            exact cleanVerityExpr_evalExpr (.uintN bits)
              (evalExpr_shr_word hShiftEv (cleanVerityExpr_evalExpr (.bytesN n) hVerA))
        case bytesN.address n =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨hLe32, hC⟩
          have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
          have hShiftEv : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
              some (Word.ofNatModulo (8 * (32 - n))).val := by
            rw [Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
            exact evalExpr_literal_of_lt oracle fields dSt1 hShiftLt
          unfold evalCast
          refine ⟨SolType.address.clean (((SolType.bytesN n).clean argW).shiftRight (Word.ofNatModulo (8 * (32 - n)))),
            rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          rcases hC with ⟨hEq, hCl⟩ | hEq
          · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
            exact clean_address_evalExpr (evalExpr_shr_word hShiftEv hVerA)
          · rw [exprEq_eq vOut hEq]
            exact clean_address_evalExpr
              (evalExpr_shr_word hShiftEv (cleanVerityExpr_evalExpr (.bytesN n) hVerA))
        case uintN.bytesN bits n =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨hLe32, hC⟩
          have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
          have hShiftEv : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
              some (Word.ofNatModulo (8 * (32 - n))).val := by
            rw [Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
            exact evalExpr_literal_of_lt oracle fields dSt1 hShiftLt
          unfold evalCast
          refine ⟨(SolType.bytesN n).clean (((SolType.uintN bits).clean argW).shiftLeft (Word.ofNatModulo (8 * (32 - n)))),
            rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          rcases hC with ⟨hEq, hCl⟩ | hEq
          · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
            exact cleanVerityExpr_evalExpr (.bytesN n) (evalExpr_shl_word hShiftEv hVerA)
          · rw [exprEq_eq vOut hEq]
            exact cleanVerityExpr_evalExpr (.bytesN n)
              (evalExpr_shl_word hShiftEv (cleanVerityExpr_evalExpr (.uintN bits) hVerA))
        case address.bytesN n =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hShape
          rcases hShape with ⟨hLe32, hC⟩
          have hShiftLt : 8 * (32 - n) < 2 ^ 256 := by omega
          have hShiftEv : Denote.evalExpr oracle fields dSt1 (.literal (8 * (32 - n))) =
              some (Word.ofNatModulo (8 * (32 - n))).val := by
            rw [Word.val_ofNatModulo, wordModulus, Nat.mod_eq_of_lt hShiftLt]
            exact evalExpr_literal_of_lt oracle fields dSt1 hShiftLt
          unfold evalCast
          refine ⟨(SolType.bytesN n).clean ((SolType.address.clean argW).shiftLeft (Word.ofNatModulo (8 * (32 - n)))),
            rfl, hAddr, hTx, hUn, dSt1, hPre, hRef1, ?_⟩
          rcases hC with ⟨hEq, hCl⟩ | hEq
          · rw [exprEq_eq vOut hEq, solExprAlwaysCleanFor_sound hCl hEvalA]
            exact cleanVerityExpr_evalExpr (.bytesN n) (evalExpr_shl_word hShiftEv hVerA)
          · rw [exprEq_eq vOut hEq]
            exact cleanVerityExpr_evalExpr (.bytesN n)
              (evalExpr_shl_word hShiftEv (cleanVerityExpr_evalExpr .address hVerA))

theorem verifyExpr_castEnum_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {fromTy : SolType} {maxVal : Nat} {sArg : SolExpr} {preArg : List Stmt} {eIn : Expr}
    {pStmt : Stmt}
    (hNotBytes : ∀ n, fromTy.base ≠ .bytesN n)
    (hMaxLt : maxVal + 1 < 2 ^ 256)
    (hClean : solExprAlwaysCleanFor fromTy sArg = true)
    (hPanic : IsPanicStmt 0x21 pStmt)
    (hArg : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sArg preArg [eIn]) :
    (ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.cast fromTy (.enumTy maxVal) sArg)
      (preArg ++ [.ite (.lt eIn (.literal (maxVal + 1))) [] [pStmt]]) [eIn]) ∧
    (∀ (dest : String) (hadZeroLet : Bool),
      lmap.toLocalMap.disjointTarget dest →
      (hadZeroLet = true → exprFreeOfLocal dest eIn = true) →
      ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
        (.cast fromTy (.enumTy maxVal) sArg)
        ((if hadZeroLet then preArg ++ [.letVar dest (.literal 0)] else preArg) ++
          [.ite (.lt eIn (.literal (maxVal + 1))) [.assignVar dest eIn] [pStmt]])
        [.localVar dest]) := by
  have hEvalCastEnum : ∀ w : Word,
      evalCast fromTy (.enumTy maxVal) w =
        if (fromTy.clean w).val ≤ maxVal then .ok (fromTy.clean w) else .error (Denote.panicBytes 0x21) := by
    intro w
    unfold evalCast
    cases hFb : fromTy.base with
    | bytesN n => exact False.elim (hNotBytes n hFb)
    | _ => rfl
  constructor
  · refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
    have hA := hArg.toOne sState dState hUnchk hRef
    rw [evalExpr]
    cases hEvalA : (evalExpr fuel c oracle assumed sState sArg).toOne with
    | rev bytes cp =>
        rw [hEvalA] at hA
        exact ⟨execStmtList_append_revertWithData _ hA.1, hA.2⟩
    | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
    | ok argW sSt1 =>
        rw [hEvalA] at hA
        dsimp only
        rcases hA with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hVerIn⟩
        have hCleanW := solExprAlwaysCleanFor_sound hClean hEvalA
        rw [hEvalCastEnum, hCleanW]
        have hLtEv := evalExpr_lt_nat hVerIn (evalExpr_literal_of_lt oracle fields dSt1 hMaxLt)
        by_cases hLe : argW.val ≤ maxVal
        · have hLtM : argW.val < maxVal + 1 := by omega
          rw [if_pos hLe]
          refine ⟨argW, rfl, hAddr, hTx, hUn, dSt1, ?_, hRef1, hVerIn⟩
          rw [execStmtList_append_continue _ hPre, Proofs.ControlFlow.execStmtList_singleton,
              Denote.execStmt, hLtEv]
          simp [hLtM, Denote.boolWord]
        · have hNotLt : ¬ (argW.val < maxVal + 1) := by omega
          rw [if_neg hLe]
          have hSnap := hRef1.checkpointMatches
          rw [hAddr] at hSnap
          refine ⟨?_, hSnap⟩
          rw [execStmtList_append_continue _ hPre, Proofs.ControlFlow.execStmtList_singleton,
              Denote.execStmt, hLtEv]
          simp only [hNotLt, decide_false, Denote.boolWord, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, Proofs.ControlFlow.execStmtList_singleton]
          exact hPanic oracle fields dSt1
  · intro dest hadZeroLet hDisj hFree
    refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
    have hA := hArg.toOne sState dState hUnchk hRef
    rw [evalExpr]
    cases hEvalA : (evalExpr fuel c oracle assumed sState sArg).toOne with
    | rev bytes cp =>
        rw [hEvalA] at hA
        cases hadZeroLet
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨execStmtList_append_revertWithData _ hA.1, hA.2⟩
        · simp only [↓reduceIte, List.append_assoc]
          exact ⟨execStmtList_append_revertWithData _ hA.1, hA.2⟩
    | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
    | ok argW sSt1 =>
        rw [hEvalA] at hA
        dsimp only
        rcases hA with ⟨hAddr, hTx, hUn, dSt1, hPre, hRef1, hVerIn⟩
        have hCleanW := solExprAlwaysCleanFor_sound hClean hEvalA
        have hStepInit : ∃ dSt1',
            Denote.execStmtList oracle fields dState
              (if hadZeroLet then preArg ++ [.letVar dest (.literal 0)] else preArg) = .continue dSt1' ∧
            SolStateRefinesDenote lmap.toLocalMap errs sSt1 dSt1' initialWorld ∧
            Denote.evalExpr oracle fields dSt1' eIn = some argW.val := by
          cases hadZeroLet with
          | false => exact ⟨dSt1, hPre, hRef1, hVerIn⟩
          | true =>
              rcases deadTemp_letVar_preserves hRef1 hDisj
                (show Denote.evalExpr oracle fields dSt1 (.literal 0) = some 0 from rfl) with ⟨hLet0, hRef1'⟩
              refine ⟨_, ?_, hRef1', ?_⟩
              · simp only [↓reduceIte]
                rw [execStmtList_append_continue _ hPre, Proofs.ControlFlow.execStmtList_singleton, hLet0]
              · rw [evalExpr_bindValue_of_free oracle fields dSt1 dest 0 eIn (hFree rfl)]; exact hVerIn
        rcases hStepInit with ⟨dSt1', hExecInit, hRef1', hVerIn'⟩
        rw [hEvalCastEnum, hCleanW]
        have hLtEv := evalExpr_lt_nat hVerIn' (evalExpr_literal_of_lt oracle fields dSt1' hMaxLt)
        by_cases hLe : argW.val ≤ maxVal
        · have hLtM : argW.val < maxVal + 1 := by omega
          rw [if_pos hLe]
          rcases deadTemp_assignVar_preserves hRef1' hDisj hVerIn' with ⟨hAsgn, hRef2⟩
          refine ⟨argW, rfl, hAddr, hTx, hUn, _, ?_, hRef2, ?_⟩
          · rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
                Denote.execStmt, hLtEv]
            simp only [hLtM, decide_true, Denote.boolWord, bne_iff_ne, ne_eq, Nat.one_ne_zero,
              not_false_eq_true, ↓reduceIte, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
          · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
        · have hNotLt : ¬ (argW.val < maxVal + 1) := by omega
          rw [if_neg hLe]
          have hSnap := hRef1'.checkpointMatches
          rw [hAddr] at hSnap
          refine ⟨?_, hSnap⟩
          rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
              Denote.execStmt, hLtEv]
          simp only [hNotLt, decide_false, Denote.boolWord, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, Proofs.ControlFlow.execStmtList_singleton]
          exact hPanic oracle fields dSt1'

theorem verifyExpr_condPure_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {condE thenE elseE : SolExpr} {vPre : List Stmt} {vCond vThen vElse : Expr}
    (hPresT : solExprStatePreserving thenE = true)
    (hPresE : solExprStatePreserving elseE = true)
    (hC : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld condE vPre [vCond])
    (hT : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld thenE [] [vThen])
    (hE : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld elseE [] [vElse]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.cond condE thenE elseE) vPre [.ite vCond vThen vElse] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have h1 := hC.toOne sState dState hUnchk hRef
  rw [evalExpr_cond]
  cases hEvalC : (evalExpr fuel c oracle assumed sState condE).toOne with
  | rev bytes cp => rw [hEvalC] at h1; exact h1
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hPre, hRef1, hVerC⟩
      by_cases hnz : wC.val ≠ 0
      · rw [if_pos hnz]
        have h2 := hT sSt1 dSt1 (hUn1.trans hUnchk) hRef1
        cases hEvalT : evalExpr fuel c oracle assumed sSt1 thenE with
        | ok vals sSt2 =>
            rw [hEvalT] at h2
            rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreT, hRef2, hEvalListT⟩
            simp only [Proofs.ControlFlow.execStmtList_nil, StmtOutcome.continue.injEq] at hPreT
            subst hPreT
            rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvalListT
            cases hVT : Denote.evalExpr oracle fields dSt1 vThen with
            | none => rw [hVT] at hEvalListT; cases hEvalListT
            | some vt =>
                rw [hVT] at hEvalListT
                injection hEvalListT with hEq
                rcases vals with _ | ⟨wT, _ | _⟩ <;> try (cases hEq; done)
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
                subst hEq
                have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hnz
                refine ⟨wT, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, dSt1, hPre, hRef2, ?_⟩
                unfold Denote.evalExpr; rw [hVerC]; dsimp only [bind, Option.bind]; rw [if_pos hBne, hVT]
        | rev bytes cp =>
            rw [hEvalT] at h2
            simp only [Proofs.ControlFlow.execStmtList_nil] at h2; cases h2.1
        | outOfFuel => rw [hEvalT] at h2; exact False.elim h2
      · rw [if_neg hnz]
        have hz : wC.val = 0 := Classical.not_not.mp hnz
        have h2 := hE sSt1 dSt1 (hUn1.trans hUnchk) hRef1
        cases hEvalE : evalExpr fuel c oracle assumed sSt1 elseE with
        | ok vals sSt2 =>
            rw [hEvalE] at h2
            rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreE, hRef2, hEvalListE⟩
            simp only [Proofs.ControlFlow.execStmtList_nil, StmtOutcome.continue.injEq] at hPreE
            subst hPreE
            rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvalListE
            cases hVE : Denote.evalExpr oracle fields dSt1 vElse with
            | none => rw [hVE] at hEvalListE; cases hEvalListE
            | some ve =>
                rw [hVE] at hEvalListE
                injection hEvalListE with hEq
                rcases vals with _ | ⟨wE, _ | _⟩ <;> try (cases hEq; done)
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
                subst hEq
                refine ⟨wE, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, dSt1, hPre, hRef2, ?_⟩
                unfold Denote.evalExpr; rw [hVerC]; simp [hz, hVE]
        | rev bytes cp =>
            rw [hEvalE] at h2
            simp only [Proofs.ControlFlow.execStmtList_nil] at h2; cases h2.1
        | outOfFuel => rw [hEvalE] at h2; exact False.elim h2

theorem verifyExpr_condBranch_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {condE thenE elseE : SolExpr} {vCondPre tPre ePre : List Stmt}
    {vCond vThen vElse : Expr} {destTmp : String} {hadZeroLet : Bool}
    (hDisj : lmap.toLocalMap.disjointTarget destTmp)
    (hFree : hadZeroLet = true → exprFreeOfLocal destTmp vCond = true)
    (hC : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld condE vCondPre [vCond])
    (hT : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld thenE tPre [vThen])
    (hE : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld elseE ePre [vElse]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.cond condE thenE elseE)
      ((if hadZeroLet then vCondPre ++ [.letVar destTmp (.literal 0)] else vCondPre) ++
        [.ite vCond (tPre ++ [.assignVar destTmp vThen]) (ePre ++ [.assignVar destTmp vElse])])
      [.localVar destTmp] := by
  refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
  have h1 := hC.toOne sState dState hUnchk hRef
  rw [evalExpr_cond]
  cases hEvalC : (evalExpr fuel c oracle assumed sState condE).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      cases hadZeroLet
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
      · simp only [↓reduceIte, List.append_assoc]; exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hPreC, hRef1, hVerC⟩
      have hStepInit : ∃ dSt1',
          Denote.execStmtList oracle fields dState
            (if hadZeroLet then vCondPre ++ [.letVar destTmp (.literal 0)] else vCondPre) = .continue dSt1' ∧
          SolStateRefinesDenote lmap.toLocalMap errs sSt1 dSt1' initialWorld ∧
          Denote.evalExpr oracle fields dSt1' vCond = some wC.val := by
        cases hadZeroLet with
        | false => exact ⟨dSt1, hPreC, hRef1, hVerC⟩
        | true =>
            rcases deadTemp_letVar_preserves hRef1 hDisj
              (show Denote.evalExpr oracle fields dSt1 (.literal 0) = some 0 from rfl) with ⟨hLet0, hRef1'⟩
            refine ⟨_, ?_, hRef1', ?_⟩
            · simp only [↓reduceIte]
              rw [execStmtList_append_continue _ hPreC, Proofs.ControlFlow.execStmtList_singleton, hLet0]
            · rw [evalExpr_bindValue_of_free oracle fields dSt1 destTmp 0 vCond (hFree rfl)]; exact hVerC
      rcases hStepInit with ⟨dSt1', hExecInit, hRef1', hVerC'⟩
      dsimp only
      by_cases hnz : wC.val ≠ 0
      · rw [if_pos hnz]
        have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hnz
        have h2 := hT sSt1 dSt1' (hUn1.trans hUnchk) hRef1'
        cases hEvalT : evalExpr fuel c oracle assumed sSt1 thenE with
        | ok vals sSt2 =>
            rw [hEvalT] at h2
            rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreT, hRef2, hEvalListT⟩
            rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvalListT
            cases hVT : Denote.evalExpr oracle fields dSt2 vThen with
            | none => rw [hVT] at hEvalListT; cases hEvalListT
            | some vt =>
                rw [hVT] at hEvalListT
                injection hEvalListT with hEq
                rcases vals with _ | ⟨wT, _ | _⟩ <;> try (cases hEq; done)
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
                subst hEq
                rcases deadTemp_assignVar_preserves hRef2 hDisj hVT with ⟨hAsgn, hRef3⟩
                refine ⟨wT, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, _, ?_, hRef3, ?_⟩
                · rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
                      Denote.execStmt, hVerC']
                  simp only [hBne, ↓reduceIte]
                  rw [execStmtList_append_continue _ hPreT, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
                · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
        | rev bytes cp =>
            rw [hEvalT] at h2
            rw [hAddr1] at h2
            refine ⟨?_, h2.2⟩
            rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
                Denote.execStmt, hVerC']
            simp only [hBne, ↓reduceIte]
            exact execStmtList_append_revertWithData _ h2.1
        | outOfFuel => rw [hEvalT] at h2; exact False.elim h2
      · rw [if_neg hnz]
        have hz : wC.val = 0 := Classical.not_not.mp hnz
        have h2 := hE sSt1 dSt1' (hUn1.trans hUnchk) hRef1'
        cases hEvalE : evalExpr fuel c oracle assumed sSt1 elseE with
        | ok vals sSt2 =>
            rw [hEvalE] at h2
            rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPreE, hRef2, hEvalListE⟩
            rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvalListE
            cases hVE : Denote.evalExpr oracle fields dSt2 vElse with
            | none => rw [hVE] at hEvalListE; cases hEvalListE
            | some ve =>
                rw [hVE] at hEvalListE
                injection hEvalListE with hEq
                rcases vals with _ | ⟨wE, _ | _⟩ <;> try (cases hEq; done)
                simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
                subst hEq
                rcases deadTemp_assignVar_preserves hRef2 hDisj hVE with ⟨hAsgn, hRef3⟩
                refine ⟨wE, rfl, hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, _, ?_, hRef3, ?_⟩
                · rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
                      Denote.execStmt, hVerC']
                  simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                  rw [execStmtList_append_continue _ hPreE, Proofs.ControlFlow.execStmtList_singleton, hAsgn]
                · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
        | rev bytes cp =>
            rw [hEvalE] at h2
            rw [hAddr1] at h2
            refine ⟨?_, h2.2⟩
            rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton,
                Denote.execStmt, hVerC']
            simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact execStmtList_append_revertWithData _ h2.1
        | outOfFuel => rw [hEvalE] at h2; exact False.elim h2

/-! ### Helper lemmas for `internalCall`, `assumedExpr`, `withDeadTempLet` -/

theorem extractCalleeInitArgExprsAux_sound
    {oracle : DenoteOracle} {fields : List Field}
    (retVerNames paramVerNames : List String) :
    ∀ (idx : Nat) (params : List SolParam) (args : List SolExpr) (pVers : List String)
      (initStmts : List Stmt) (vRawExprs : List Expr)
      (fuel : Nat) (c : SolContract) (assumed : AssumedSemantics)
      (dState0 dState : DenoteState) (sArgs : List SolState) (argWords : List Word),
      extractCalleeInitArgExprsAux retVerNames paramVerNames idx params args pVers initStmts =
        some vRawExprs →
      pVers = paramVerNames.drop idx →
      argWords.length = params.length →
      (∀ k (hk : k < vRawExprs.length) (ha : k < args.length) (hw : k < argWords.length),
        ∃ s0 s1, (evalExpr fuel c oracle assumed s0 args[k]).toOne = .ok argWords[k] s1 ∧
          Denote.evalExpr oracle fields dState vRawExprs[k] = some argWords[k].val) →
      (∀ b ∈ retVerNames ++ paramVerNames.take idx,
        ∀ e ∈ vRawExprs, exprFreeOfLocal b e = true) →
      (∀ i (hi : i < pVers.length) j (hj : j < i), pVers[j] ≠ pVers[i]) →
      (∀ i (hi : i < pVers.length) (k : Nat) (hk : k < vRawExprs.length),
        i < k → exprFreeOfLocal pVers[i] vRawExprs[k] = true) →
      Denote.execStmtList oracle fields dState initStmts =
        .continue { dState with
          bindings := Denote.bindValues dState.bindings pVers
            (List.zipWith (fun p w => (p.ty.clean w).val) params argWords) } := by
  intro idx params
  induction params generalizing idx with
  | nil =>
      intro args pVers initStmts vRawExprs _ _ _ _ dState _ argWords hExt _ hArgLen _ _ _ _
      cases args <;> cases pVers <;> cases initStmts <;> try cases hExt
      cases argWords with
      | nil => rfl
      | cons _ _ => cases hArgLen
  | cons p ps ih =>
      intro args pVers initStmts vRawExprs fuel c assumed dState0 dState sArgs argWords
        hExt hDrop hArgLen hEvalRaw hFreePrior hNoDup hFreeLater
      cases args <;> cases pVers <;> cases initStmts <;> try cases hExt
      case cons.cons.cons a as_ pVer pVers' stmt rest =>
        cases stmt <;> try cases hExt
        case letVar lhs rhs =>
          cases argWords with
          | nil => cases hArgLen
          | cons w ws =>
              unfold extractCalleeInitArgExprsAux at hExt
              split at hExt; · cases hExt
              rename_i hLhsNotNe
              have hLhsEq : lhs = pVer := by
                by_cases hEq : lhs = pVer
                · exact hEq
                · exfalso; apply hLhsNotNe; exact bne_iff_ne.mpr hEq
              rw [hLhsEq]
              dsimp only at hExt
              split at hExt; · cases hExt
              rename_i vRaw hRC
              split at hExt; · cases hExt
              cases hTail : extractCalleeInitArgExprsAux retVerNames paramVerNames (idx + 1)
                  ps as_ pVers' rest with
              | none => rw [hTail] at hExt; cases hExt
              | some tailExprs =>
                      rw [hTail] at hExt
                      injection hExt with hVrawEq
                      subst hVrawEq
                      rcases hEvalRaw 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) with
                        ⟨s0, s1, hSol0, hVer0⟩
                      simp only [List.getElem_cons_zero] at hSol0 hVer0
                      have hRhsEval : Denote.evalExpr oracle fields dState rhs = some (p.ty.clean w).val := by
                        by_cases hCl : solExprAlwaysCleanFor p.ty a = true
                        · simp only [hCl, ↓reduceIte, Option.some.injEq] at hRC
                          subst hRC
                          rw [solExprAlwaysCleanFor_sound hCl hSol0]
                          exact hVer0
                        · simp only [hCl, Bool.false_eq_true, ↓reduceIte] at hRC
                          rw [← clean_base_eq p.ty w]
                          generalize hB : p.ty.base = b at hRC ⊢
                          cases b <;> try cases hRC
                          case uintN bits =>
                            cases rhs <;> try cases hRC
                            case bitAnd vR m =>
                              rcases ite_some_eq_some hRC with ⟨hAnd, rfl⟩
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hAnd
                              rw [exprEq_eq m hAnd.2]
                              exact clean_uintN_narrow_evalExpr hAnd.1 hVer0
                          case intN bits =>
                            cases rhs <;> try cases hRC
                            case signextend idxE vR =>
                              rcases ite_some_eq_some hRC with ⟨hAnd, rfl⟩
                              simp only [Bool.and_eq_true, decide_eq_true_eq] at hAnd
                              rw [exprEq_eq idxE hAnd.2]
                              exact clean_intN_narrow_evalExpr hAnd.1.1 hAnd.1.2 hVer0
                          case address =>
                            cases rhs <;> try cases hRC
                            case bitAnd vR m =>
                              rcases ite_some_eq_some hRC with ⟨hM, rfl⟩
                              rw [exprEq_eq m hM]
                              exact clean_address_evalExpr hVer0
                          case bool =>
                            cases rhs <;> try (cases hRC; done)
                            case logicalNot e1 =>
                              cases e1 <;> try (cases hRC; done)
                              case logicalNot vR =>
                                injection hRC with hEq; subst hEq
                                exact clean_bool_not_not_evalExpr hVer0
                          case bytesN n =>
                            cases rhs <;> try cases hRC
                            case bitAnd vR m =>
                              rcases ite_some_eq_some hRC with ⟨hAnd, rfl⟩
                              simp only [Bool.and_eq_true, bne_iff_ne] at hAnd
                              rw [exprEq_eq m hAnd.2]
                              exact clean_bytesN_evalExpr hVer0
                      rw [Proofs.ControlFlow.execStmtList_cons, Denote.execStmt, hRhsEval]
                      dsimp only [List.zipWith_cons_cons, Denote.bindValues]
                      let dState1 : DenoteState :=
                        { dState with bindings := Denote.bindValue dState.bindings pVer (p.ty.clean w).val }
                      have hDropSucc : pVers' = paramVerNames.drop (idx + 1) := by
                        have hDropCons : paramVerNames.drop idx = pVer :: pVers' := hDrop.symm
                        have hEq := congrArg List.tail hDropCons
                        simpa [List.tail_drop] using hEq.symm
                      refine ih (idx + 1) as_ pVers' rest tailExprs fuel c assumed dState0 dState1 sArgs ws
                        hTail hDropSucc (Nat.succ.inj hArgLen) ?_ ?_ ?_ ?_
                      · intro k hk ha hw
                        rcases hEvalRaw (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hw) with
                          ⟨s0', s1', hSolK, hVerK⟩
                        simp only [List.getElem_cons_succ] at hSolK hVerK
                        refine ⟨s0', s1', hSolK, ?_⟩
                        have hFree0 : exprFreeOfLocal pVer tailExprs[k] = true := by
                          have h := hFreeLater 0 (Nat.zero_lt_succ _) (k + 1) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
                          simpa using h
                        rw [evalExpr_bindValue_of_free oracle fields dState pVer (p.ty.clean w).val tailExprs[k] hFree0]
                        exact hVerK
                      · intro b hb e he
                        rcases List.mem_append.mp hb with hbR | hbP
                        · exact hFreePrior b (List.mem_append_left _ hbR) e (List.Mem.tail vRaw he)
                        · by_cases hLt : idx < paramVerNames.length
                          · rw [List.take_succ_eq_append_getElem hLt] at hbP
                            rcases List.mem_append.mp hbP with hbOld | hbNew
                            · exact hFreePrior b (List.mem_append_right _ hbOld) e (List.Mem.tail vRaw he)
                            · simp only [List.mem_singleton] at hbNew
                              have hPV : paramVerNames[idx] = pVer := by
                                have hD := List.drop_eq_getElem_cons hLt
                                rw [← hDrop] at hD; injection hD with hHead _; exact hHead.symm
                              rw [hbNew, hPV]
                              rcases List.mem_iff_getElem.mp he with ⟨k, hk, rfl⟩
                              have h := hFreeLater 0 (Nat.zero_lt_succ _) (k + 1) (Nat.succ_lt_succ hk) (Nat.zero_lt_succ k)
                              simpa using h
                          · have hGe : paramVerNames.length ≤ idx := Nat.le_of_not_lt hLt
                            rw [List.take_of_length_le (by omega)] at hbP
                            rw [List.take_of_length_le hGe] at hFreePrior
                            exact hFreePrior b (List.mem_append_right _ hbP) e (List.Mem.tail vRaw he)
                      · intro i hi j hj
                        have h := hNoDup (i + 1) (Nat.succ_lt_succ hi) (j + 1) (Nat.succ_lt_succ hj)
                        simpa using h
                      · intro i hi k hk hik
                        have h := hFreeLater (i + 1) (Nat.succ_lt_succ hi) (k + 1) (Nat.succ_lt_succ hk)
                          (Nat.succ_lt_succ hik)
                        simpa using h

theorem verifyExpr_withDeadTempLet_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {sExpr : SolExpr} {vPre : List Stmt} {vExpr : Expr} {tmpName : String} {rhs : Expr}
    (hDisj : lmap.toLocalMap.disjointTarget tmpName)
    (hCase :
      (vExpr = .localVar tmpName ∧ 1 ≤ vPre.length ∧
        vPre.drop (vPre.length - 1) = [.letVar tmpName rhs] ∧
        ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
          sExpr (vPre.take (vPre.length - 1)) [rhs]) ∨
      (∃ innerPre, vPre = .letVar tmpName rhs :: innerPre ∧
        exprAlwaysEvaluates rhs = true ∧
        ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
          sExpr innerPre [vExpr])) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      sExpr vPre [vExpr] := by
  rcases hCase with ⟨rfl, hLen, hDrop, hInner⟩ | ⟨innerPre, rfl, hEv, hInner⟩
  · have hSplit : vPre = vPre.take (vPre.length - 1) ++ [.letVar tmpName rhs] := by
      rw [← hDrop, List.take_append_drop]
    rw [hSplit]
    refine ExprCoreSound.of_singleton (fun sState dState hUnchk hRef => ?_)
    have hIn := hInner.toOne sState dState hUnchk hRef
    cases hEval : evalExpr fuel c oracle assumed sState sExpr with
    | ok vals sSt1 =>
        have hIn0 := hInner sState dState hUnchk hRef
        rw [hEval] at hIn0
        rcases hIn0 with ⟨hAddr, hTx, hUn, dSt1, hExecPre, hRef1, hEvList⟩
        rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hEvList
        cases hVR : Denote.evalExpr oracle fields dSt1 rhs with
        | none => rw [hVR] at hEvList; cases hEvList
        | some vr =>
            rw [hVR] at hEvList
            injection hEvList with hEq
            rcases vals with _ | ⟨w, _ | _⟩ <;> try (cases hEq; done)
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
            subst hEq
            rcases deadTemp_letVar_preserves hRef1 hDisj hVR with ⟨hLet, hRef2⟩
            refine ⟨w, rfl, hAddr, hTx, hUn, _, ?_, hRef2, ?_⟩
            · rw [execStmtList_append_continue _ hExecPre, Proofs.ControlFlow.execStmtList_singleton, hLet]
            · simp [Denote.evalExpr, Proofs.ModularCalls.lookupValue_bindValue_same]
    | rev bytes cp =>
        have hIn0 := hInner sState dState hUnchk hRef
        rw [hEval] at hIn0
        exact ⟨execStmtList_append_revertWithData _ hIn0.1, hIn0.2⟩
    | outOfFuel =>
        have hIn0 := hInner sState dState hUnchk hRef
        rw [hEval] at hIn0; exact False.elim hIn0
  · intro sState dState hUnchk hRef
    rcases exprAlwaysEvaluates_sound oracle fields dState rhs hEv with ⟨vr, hVR⟩
    rcases deadTemp_letVar_preserves hRef hDisj hVR with ⟨hLet, hRef1⟩
    have hIn := hInner sState _ hUnchk hRef1
    rw [Proofs.ControlFlow.execStmtList_cons, hLet]
    exact hIn

theorem verifyExpr_assumedExpr_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {retTys : List SolType}
    {vArgsPre certPre : List Stmt} {vArgExprs certExprs : List Expr}
    (hLen : certExprs.length = retTys.length)
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      args vArgsPre vArgExprs)
    (hAssumed : AssumedExprRefines assumed c errs oracle fields lmap.toLocalMap initialWorld
      tag retTys certPre certExprs)
    (hMeta : ∀ (argWords : List Word) (sState : SolState) (retWords : List Word) (stPost : SolState),
      assumed.evalExpr tag argWords sState = .inl (retWords, stPost) →
      stPost.txEnv = sState.txEnv ∧ stPost.inUnchecked = sState.inUnchecked) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.assumedExpr tag args retTys) (vArgsPre ++ certPre) certExprs := by
  intro sState dState hUnchk hRef
  rw [evalExpr_assumedExpr]
  have h1 := hArgs sState dState hUnchk hRef
  cases hEval : evalExprList fuel c oracle assumed sState args with
  | ok argWords sStArgs =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dStArgs, hExecA, hRefArgs, _⟩
      have h2 := hAssumed argWords sStArgs dStArgs hRefArgs trivial
      cases hAss : assumed.evalExpr tag argWords sStArgs with
      | inl pair =>
          rcases pair with ⟨retWords, stPost⟩
          rw [hAss] at h2
          dsimp only
          rcases h2 with ⟨hRLen, hAddrPost, dPost, hExecPre, hRefPost, hEvalPost⟩
          rcases hMeta argWords sStArgs retWords stPost hAss with ⟨hTxPost, hUnPost⟩
          have hBeq : (retWords.length == retTys.length) = true := beq_iff_eq.mpr hRLen
          rw [if_pos hBeq]
          exact ⟨hAddrPost.trans hAddr1, hTxPost.trans hTx1, hUnPost.trans hUn1, dPost,
            (execStmtList_append_continue _ hExecA).trans hExecPre, hRefPost, hEvalPost⟩
      | inr revBytes =>
          rw [hAss] at h2
          dsimp only
          have hSnap := hRefArgs.checkpointMatches
          rw [hAddr1] at hSnap
          exact ⟨(execStmtList_append_continue _ hExecA).trans h2, hSnap⟩
  | rev bytes cp =>
      rw [hEval] at h1
      exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
  | outOfFuel =>
      rw [hEval] at h1; exact False.elim h1

/-! ## 4. Expression-List Soundness Helpers -/

theorem exprListSound_nil
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState) :
    ExprListSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld [] [] [] := by
  intro sState dState _ hRef
  rw [evalExprList_nil]
  exact ⟨rfl, rfl, rfl, dState, rfl, hRef, rfl⟩

theorem exprListSound_cons
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {e : SolExpr} {rest : List SolExpr} {vPre vRestPre : List Stmt} {vE : Expr} {vRest : List Expr}
    (hPres : exprPreservedAcrossStmts vRestPre vE = true)
    (hHd : ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld e vPre [vE])
    (hTl : ExprListSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld rest vRestPre vRest) :
    ExprListSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld
      (e :: rest) (vPre ++ vRestPre) (vE :: vRest) := by
  intro sState dState hUnchk hRef
  rw [evalExprList_cons]
  have h1 := hHd.toOne sState dState hUnchk hRef
  cases hEval1 : (evalExpr fuel c oracle assumed sState e).toOne with
  | rev bytes cp =>
      rw [hEval1] at h1
      exact ⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩
  | outOfFuel => rw [hEval1] at h1; exact False.elim h1
  | ok w sSt1 =>
      rw [hEval1] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hPre1, hRef1, hVer1⟩
      have h2 := hTl sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEval2 : evalExprList fuel c oracle assumed sSt1 rest with
      | rev bytes cp =>
          rw [hEval2] at h2
          dsimp only
          rw [hAddr1] at h2
          exact ⟨(execStmtList_append_continue _ hPre1).trans h2.1, h2.2⟩
      | outOfFuel => rw [hEval2] at h2; exact False.elim h2
      | ok ws sSt2 =>
          rw [hEval2] at h2
          dsimp only
          rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hPre2, hRef2, hVer2⟩
          have hVer1' : Denote.evalExpr oracle fields dSt2 vE = some w.val := by
            rw [exprPreservedAcrossStmts_sound hPres hPre2 hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact hVer1
          refine ⟨hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1, dSt2,
            (execStmtList_append_continue _ hPre1).trans hPre2, hRef2, ?_⟩
          rw [denoteEvalExprList_cons, hVer1', hVer2]; rfl

/-! ## 5. Statement-Slice Soundness Judgment & Internal Call Soundness -/

/-- Unified statement-slice soundness judgment carried by `verifyStmtCertWithFields_sound`. -/
def StmtSliceSound
    (fields : List Field) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmapIn lmapOut : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState)
    (sStmts : List SolStmt) (vStmts : List Stmt) : Prop :=
  ∀ sState dState,
    sState.inUnchecked = inUnchecked →
    SolStateRefinesDenote lmapIn errs sState dState initialWorld →
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress lmapOut errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)
      (Denote.execStmtList oracle fields dState vStmts) ∧
    SolOutcomePreservesMeta sState
      (evalStmtList fuel c oracle assumed innerBody sState sStmts) ∧
    (stmtListHasReturn sStmts = false →
      (match innerBody with | none => True | some ib => stmtListHasReturn ib = false) →
      ∀ vals st1, evalStmtList fuel c oracle assumed innerBody sState sStmts ≠ .ret vals st1) ∧
    (∀ retTys, stmtListReturnArityAndCleanOk retTys sStmts = true →
      (match innerBody with | none => True | some ib => stmtListReturnArityAndCleanOk retTys ib = true) →
      ∀ vals st1, evalStmtList fuel c oracle assumed innerBody sState sStmts = .ret vals st1 →
        vals.length = retTys.length ∧ List.zipWith SolType.clean retTys vals = vals)

private theorem listNoDupStrings_getElem_ne :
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
              exact listNoDupStrings_getElem_ne rest h.2 i' (Nat.lt_of_succ_lt_succ hi) j'
                (Nat.lt_of_succ_lt_succ hj)

private theorem listNoDupStrings_append_parts {rs ps : List String}
    (h : listNoDupStrings (rs ++ ps) = true) :
    (∀ i (hi : i < rs.length) j (hj : j < i), rs[j] ≠ rs[i]) ∧
    (∀ i (hi : i < ps.length) j (hj : j < i), ps[j] ≠ ps[i]) ∧
    (∀ p ∈ ps, p ∉ rs) := by
  have hAll := listNoDupStrings_getElem_ne (rs ++ ps) h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    have hNe := hAll i (by rw [List.length_append]; omega) j hj
    simpa [List.getElem_append_left hi, List.getElem_append_left (Nat.lt_trans hj hi)] using hNe
  · intro i hi j hj
    have hNe := hAll (rs.length + i) (by rw [List.length_append]; omega)
      (rs.length + j) (by omega)
    simpa [List.getElem_append_right (Nat.le_add_right rs.length i),
      List.getElem_append_right (Nat.le_add_right rs.length j)] using hNe
  · intro p hpMem hrMem
    rcases List.mem_iff_getElem.mp hrMem with ⟨j, hj, rfl⟩
    rcases List.mem_iff_getElem.mp hpMem with ⟨i, hi, hEq⟩
    have hNe := hAll (rs.length + i) (by rw [List.length_append]; omega) j (by omega)
    rw [List.getElem_append_left hj,
        List.getElem_append_right (Nat.le_add_right rs.length i)] at hNe
    simp only [Nat.add_sub_cancel_left] at hNe
    exact hNe hEq.symm

private theorem execRetInitStmts_sound
    {oracle : DenoteOracle} {fields : List Field} :
    ∀ (retVerNames : List String) (retStmts : List Stmt) (dState : DenoteState),
      retStmts.length = retVerNames.length →
      (retVerNames.zip retStmts).all (fun (rName, st) => stmtEq st (.letVar rName (.literal 0))) = true →
      Denote.execStmtList oracle fields dState retStmts =
        .continue { dState with
          bindings := Denote.bindValues dState.bindings retVerNames (List.replicate retVerNames.length 0) }
  | [], [], dState, _, _ => rfl
  | r :: rs, st :: sts, dState, hLen, hAll => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      rw [stmtEq_eq st hAll.1, Proofs.ControlFlow.execStmtList_cons]
      have hStep : Denote.execStmt oracle fields dState (.letVar r (.literal 0)) =
          .continue { dState with bindings := Denote.bindValue dState.bindings r 0 } := rfl
      rw [hStep]
      dsimp only [List.length_cons, List.replicate_succ, Denote.bindValues]
      exact execRetInitStmts_sound rs sts _ (Nat.succ.inj hLen) hAll.2
  | [], _ :: _, _, hLen, _ => by cases hLen
  | _ :: _, [], _, hLen, _ => by cases hLen

private theorem evalExprList_getElem_ok
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ {args : List SolExpr} {sState sEnd : SolState} {ws : List Word},
      evalExprList fuel c oracle assumed sState args = .ok ws sEnd →
      ∀ k (ha : k < args.length) (hw : k < ws.length),
        ∃ s0 s1, (evalExpr fuel c oracle assumed s0 args[k]).toOne = .ok ws[k] s1
  | [], _, _, _, h, k, ha, _ => absurd ha (Nat.not_lt_zero k)
  | e :: rest, sState, sEnd, ws, h, k, ha, hw => by
      rw [evalExprList_cons] at h
      cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
      | rev _ _ => rw [hOne] at h; cases h
      | outOfFuel => rw [hOne] at h; cases h
      | ok w sSt1 =>
          rw [hOne] at h
          dsimp only at h
          cases hRest : evalExprList fuel c oracle assumed sSt1 rest with
          | rev _ _ => rw [hRest] at h; cases h
          | outOfFuel => rw [hRest] at h; cases h
          | ok ws' sSt2 =>
              rw [hRest] at h
              injection h with hWs hSt
              subst hWs; subst hSt
              cases k with
              | zero => exact ⟨sState, sSt1, hOne⟩
              | succ k' =>
                  exact evalExprList_getElem_ok hRest k'
                    (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hw)

private theorem evalExprList_denote_getElem
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState} :
    ∀ {es : List Expr} {ws : List Word},
      Denote.evalExprList oracle fields dState es = some (ws.map (·.val)) →
      ∀ k (he : k < es.length) (hw : k < ws.length),
        Denote.evalExpr oracle fields dState es[k] = some ws[k].val
  | [], _, _, k, he, _ => absurd he (Nat.not_lt_zero k)
  | e :: rest, ws, h, k, he, hw => by
      rw [denoteEvalExprList_cons] at h
      cases hE : Denote.evalExpr oracle fields dState e with
      | none => rw [hE] at h; cases h
      | some v =>
          rw [hE] at h; dsimp only at h
          cases hR : Denote.evalExprList oracle fields dState rest with
          | none => rw [hR] at h; cases h
          | some vs =>
              rw [hR] at h
              injection h with hEq
              cases ws with
              | nil => cases hEq
              | cons w ws' =>
                  simp only [List.map_cons, List.cons.injEq] at hEq
                  cases k with
                  | zero => simpa [hEq.1] using hE
                  | succ k' =>
                      exact evalExprList_denote_getElem (hEq.2 ▸ hR) k'
                        (Nat.lt_of_succ_lt_succ he) (Nat.lt_of_succ_lt_succ hw)

private theorem extractCalleeInitArgExprsAux_free
    (retVerNames paramVerNames : List String) :
    ∀ (idx : Nat) (params : List SolParam) (args : List SolExpr) (pVers : List String)
      (initStmts : List Stmt) (vRawExprs : List Expr),
      extractCalleeInitArgExprsAux retVerNames paramVerNames idx params args pVers initStmts =
        some vRawExprs →
      pVers = paramVerNames.drop idx →
      (∀ b ∈ retVerNames ++ paramVerNames.take idx,
        ∀ e ∈ vRawExprs, exprFreeOfLocal b e = true) ∧
      (∀ i (hi : i < pVers.length) k (hk : k < vRawExprs.length),
        i < k → exprFreeOfLocal pVers[i] vRawExprs[k] = true) := by
  intro idx params
  induction params generalizing idx with
  | nil =>
      intro args pVers initStmts vRawExprs hExt _
      cases args <;> cases pVers <;> cases initStmts <;> try cases hExt
      exact ⟨fun _ _ _ hm => (by cases hm), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons p ps ih =>
      intro args pVers initStmts vRawExprs hExt hDrop
      cases args <;> cases pVers <;> cases initStmts <;> try cases hExt
      case cons.cons.cons a as_ pVer pVers' stmt rest =>
        cases stmt <;> try cases hExt
        case letVar lhs rhs =>
          unfold extractCalleeInitArgExprsAux at hExt
          split at hExt; · cases hExt
          dsimp only at hExt
          split at hExt; · cases hExt
          rename_i vRaw hRC
          split at hExt; · cases hExt
          rename_i hPriorNotFalse
          have hPrior : (retVerNames ++ paramVerNames.take idx).all
              (fun b => exprFreeOfLocal b vRaw) = true := by
            cases hA : (retVerNames ++ paramVerNames.take idx).all (fun b => exprFreeOfLocal b vRaw) with
            | true => rfl
            | false => exfalso; apply hPriorNotFalse; simp [hA]
          rw [List.all_eq_true] at hPrior
          cases hTail : extractCalleeInitArgExprsAux retVerNames paramVerNames (idx + 1)
              ps as_ pVers' rest with
          | none => rw [hTail] at hExt; cases hExt
          | some tailExprs =>
              rw [hTail] at hExt
              injection hExt with hEq; subst hEq
              have hDropSucc : pVers' = paramVerNames.drop (idx + 1) := by
                have hDropCons : paramVerNames.drop idx = pVer :: pVers' := hDrop.symm
                have hT := congrArg List.tail hDropCons
                simpa [List.tail_drop] using hT.symm
              rcases ih (idx + 1) as_ pVers' rest tailExprs hTail hDropSucc with ⟨hPriorTl, hLaterTl⟩
              have hIdxLt : idx < paramVerNames.length := by
                exact Classical.byContradiction fun hGe => by
                  have hNil : paramVerNames.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hGe)
                  rw [hNil] at hDrop; cases hDrop
              have hPVEq : paramVerNames[idx] = pVer := by
                have hD := List.drop_eq_getElem_cons hIdxLt
                rw [← hDrop] at hD; injection hD with hHead _; exact hHead.symm
              refine ⟨?_, ?_⟩
              · intro b hb e he
                rcases List.mem_cons.mp he with rfl | heTl
                · exact hPrior b hb
                · rcases List.mem_append.mp hb with hbR | hbP
                  · exact hPriorTl b (List.mem_append_left _ hbR) e heTl
                  · exact hPriorTl b (List.mem_append_right _ (by
                      rw [List.take_succ_eq_append_getElem hIdxLt]
                      exact List.mem_append_left _ hbP)) e heTl
              · intro i hi k hk hik
                cases k with
                | zero => exact absurd hik (Nat.not_lt_zero _)
                | succ k' =>
                    cases i with
                    | zero =>
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                        have hMemP : pVer ∈ retVerNames ++ paramVerNames.take (idx + 1) := by
                          rw [List.take_succ_eq_append_getElem hIdxLt]
                          exact List.mem_append_right _ (List.mem_append_right _ (by simp [hPVEq]))
                        have hk' : k' < tailExprs.length := Nat.lt_of_succ_lt_succ hk
                        exact hPriorTl pVer hMemP tailExprs[k'] (List.getElem_mem hk')
                    | succ i' =>
                        simp only [List.getElem_cons_succ]
                        exact hLaterTl i' (Nat.lt_of_succ_lt_succ hi) k'
                          (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hik)

private theorem collectNamedReturnWords_matches_bindings
    {localMap : LocalMap} {errors : List ErrorDef} {sSt : SolState} {dSt : DenoteState}
    {initialWorld : Verity.ContractState}
    (hRef : SolStateRefinesDenote localMap errors sSt dSt initialWorld) :
    ∀ (returns : List SolParam) (retVerNames : List String),
      retVerNames.length = returns.length →
      returns.all (fun r => !r.name.isEmpty && tyIsIdentityClean r.ty) = true →
      (returns.zip retVerNames).all (fun (r, rVer) => localMap r.name == some rVer) = true →
      retVerNames.map (Denote.lookupValue dSt.bindings) =
        (List.zipWith SolType.clean (returns.map (·.ty)) (collectNamedReturnWords sSt.exec returns)).map (·.val)
  | [], [], _, _, _ => rfl
  | r :: rs, rv :: rvs, hLen, hRets, hZip => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.zip_cons_cons,
        beq_iff_eq] at hRets hZip
      rcases hRets with ⟨⟨hNonEmpty, hIdClean⟩, hRetsTl⟩
      rcases hZip with ⟨hMapR, hZipTl⟩
      have hLookup := hRef.locals_eq r.name rv hMapR
      simp only [List.map_cons, collectNamedReturnWords, hNonEmpty, Bool.false_eq_true, ↓reduceIte,
        List.zipWith_cons_cons, List.cons.injEq]
      have hValEq : Denote.lookupValue dSt.bindings rv = (r.ty.clean (r.ty.clean (sSt.exec.getLocal r.name))).val := by
        rw [SolType.clean_idem, tyIsIdentityClean_sound hIdClean]
        exact hLookup.symm
      exact ⟨hValEq, collectNamedReturnWords_matches_bindings hRef rs rvs (Nat.succ.inj hLen) hRetsTl hZipTl⟩
  | [], _ :: _, hLen, _, _ => by cases hLen
  | _ :: _, [], hLen, _, _ => by cases hLen

theorem verifyExpr_internalCall_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap calleeLmapOut : LocalBindings} {fuel' : Nat}
    {initialWorld : Verity.ContractState}
    {callee : String} {calleeFn : SolFunction} {args : List SolExpr} {retTys : List SolType}
    {outerStmts : List SolStmt} {innerBody? : Option (List SolStmt)}
    {calleeParamVerNames calleeRetVerNames : List String}
    {vArgsPre vInit vCalleeBody : List Stmt} {vArgExprs : List Expr}
    (hFind : c.findFn? callee = some calleeFn)
    (hPrep : prepareModifiedBody c calleeFn.modifiers calleeFn.body = some (outerStmts, innerBody?))
    (hRetTys : retTys = calleeFn.returns.map (·.ty))
    (hRetLen : calleeRetVerNames.length = calleeFn.returns.length)
    (hParamLen : calleeParamVerNames.length = calleeFn.params.length)
    (hArgsLen : args.length = calleeFn.params.length)
    (hNoDup : listNoDupStrings (calleeRetVerNames ++ calleeParamVerNames) = true)
    (hFrameDisj : (calleeRetVerNames ++ calleeParamVerNames).all lmap.disjointTarget = true)
    (hNoRetOuter : stmtListHasReturn outerStmts = false)
    (hNoRetInner : match innerBody? with | none => True | some ib => stmtListHasReturn ib = false)
    (hRetsOk : calleeFn.returns.all (fun r => !r.name.isEmpty && tyIsIdentityClean r.ty) = true)
    (hWritesDisj : (stmtListAssignedVars vCalleeBody).all lmap.disjointTarget = true)
    (hInitExt : extractCalleeInitArgExprs? calleeFn.params args calleeRetVerNames calleeParamVerNames vInit = some vArgExprs)
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmap.toLocalMap (fuel' + 1) initialWorld
      args vArgsPre vArgExprs)
    (hBody :
      let calleeLmapIn :=
        LocalBindings.buildParamsBindings
          (LocalBindings.buildParamsBindings [] calleeFn.returns calleeRetVerNames)
          calleeFn.params calleeParamVerNames
      StmtSliceSound fields c errs oracle assumed false innerBody?
        calleeLmapIn.toLocalMap calleeLmapOut.toLocalMap fuel' initialWorld outerStmts vCalleeBody)
    (hRetMap : (calleeFn.returns.zip calleeRetVerNames).all
      (fun (r, rVer) => calleeLmapOut.lookup r.name == some rVer) = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap (fuel' + 1) initialWorld
      (.internalCall callee args retTys)
      (vArgsPre ++ vInit ++ vCalleeBody)
      (calleeRetVerNames.map .localVar) := by
  intro sState dState hUnchk hRef
  have hCallerDisj : VerityWritesDisjointFrom lmap.toLocalMap (calleeRetVerNames ++ calleeParamVerNames) := by
    intro v hv
    rw [List.all_eq_true] at hFrameDisj
    exact LocalBindings.disjointTarget_sound (hFrameDisj v hv)
  have hBodyDisj : VerityWritesDisjointFrom lmap.toLocalMap (stmtListAssignedVars vCalleeBody) := by
    intro v hv
    rw [List.all_eq_true] at hWritesDisj
    exact LocalBindings.disjointTarget_sound (hWritesDisj v hv)
  rcases listNoDupStrings_append_parts hNoDup with ⟨hRetNoDup, hParamNoDup, hCrossDisj⟩
  have hRetLenEq : calleeFn.returns.length = retTys.length := by rw [hRetTys, List.length_map]
  -- Unpack `extractCalleeInitArgExprs?`
  unfold extractCalleeInitArgExprs? at hInitExt
  split at hInitExt; · cases hInitExt
  split at hInitExt; · cases hInitExt
  rename_i hLenInitNotNe _
  have hLenInit : vInit.length = calleeRetVerNames.length + calleeParamVerNames.length :=
    Classical.byContradiction fun hNe => hLenInitNotNe (bne_iff_ne.mpr hNe)
  dsimp only at hInitExt
  split at hInitExt; · cases hInitExt
  rename_i hRetOkNotFalse
  have hRetOk : (calleeRetVerNames.zip (vInit.take calleeRetVerNames.length)).all
      (fun (rName, st) => stmtEq st (.letVar rName (.literal 0))) = true := by
    cases hA : (calleeRetVerNames.zip (vInit.take calleeRetVerNames.length)).all
        (fun (rName, st) => stmtEq st (.letVar rName (.literal 0))) with
    | true => rfl
    | false => exfalso; apply hRetOkNotFalse; simp [hA]
  have hRetPartLen : (vInit.take calleeRetVerNames.length).length = calleeRetVerNames.length := by
    rw [List.length_take]; omega
  rcases extractCalleeInitArgExprsAux_free calleeRetVerNames calleeParamVerNames 0
      calleeFn.params args calleeParamVerNames (vInit.drop calleeRetVerNames.length) vArgExprs
      hInitExt (by simp) with ⟨hFreePrior, hFreeLater⟩
  have hCallRef := evalExpr_internalCall_refines
    (fuel := fuel') (c := c) (oracle := oracle) (assumed := assumed) (fields := fields)
    (callerMap := lmap.toLocalMap) (sCaller := sState) (dCaller := dState)
    (initialWorld := initialWorld) (callee := callee) (fn := calleeFn)
    (args := args) (retTys := retTys) (outerStmts := outerStmts) (innerBody? := innerBody?)
    (retVerNames := calleeRetVerNames) (vArgAndPrologueStmts := vArgsPre ++ vInit)
    (vCalleeBody := vCalleeBody)
    hFind hRetLenEq hPrep hBodyDisj (by
      have hA := hArgs sState dState hUnchk hRef
      cases hEvalA : evalExprList (fuel' + 1) c oracle assumed sState args with
      | rev bytes cp =>
          rw [hEvalA] at hA
          exact ⟨execStmtList_append_revertWithData _ hA.1, hA.2⟩
      | outOfFuel => rw [hEvalA] at hA; exact False.elim hA
      | ok argWords stArgs =>
          rw [hEvalA] at hA
          rcases hA with ⟨hAddr1, hTx1, hUn1, dArgs, hExecA, hRefArgs, hEvalVArgs⟩
          have hArgWLen : argWords.length = calleeFn.params.length :=
            (evalExprList_ok_length hEvalA).trans hArgsLen
          rcases bindCalleeFrame_refines hRefArgs hRetLen hArgWLen hParamLen
              hCallerDisj hRetNoDup hParamNoDup hCrossDisj with ⟨hCalleeRef, hPresCaller⟩
          let bRets := Denote.bindValues dArgs.bindings calleeRetVerNames
            (List.replicate calleeRetVerNames.length 0)
          let bParams := Denote.bindValues bRets calleeParamVerNames
            (List.zipWith (fun p w => (p.ty.clean w).val) calleeFn.params argWords)
          let dCallee : DenoteState := { dArgs with bindings := bParams }
          have hExecRetInit : Denote.execStmtList oracle fields dArgs (vInit.take calleeRetVerNames.length) =
              .continue { dArgs with bindings := bRets } :=
            execRetInitStmts_sound calleeRetVerNames (vInit.take calleeRetVerNames.length) dArgs
              hRetPartLen hRetOk
          have hExecParamInit : Denote.execStmtList oracle fields { dArgs with bindings := bRets }
              (vInit.drop calleeRetVerNames.length) = .continue dCallee := by
            have hEvalRaw : ∀ k (hk : k < vArgExprs.length) (ha : k < args.length) (hw : k < argWords.length),
                ∃ s0 s1, (evalExpr (fuel' + 1) c oracle assumed s0 args[k]).toOne = .ok argWords[k] s1 ∧
                  Denote.evalExpr oracle fields { dArgs with bindings := bRets } vArgExprs[k] = some argWords[k].val := by
              intro k hk ha hw
              rcases evalExprList_getElem_ok hEvalA k ha hw with ⟨s0, s1, hSolK⟩
              have hVerK := evalExprList_denote_getElem hEvalVArgs k hk hw
              refine ⟨s0, s1, hSolK, ?_⟩
              have hFreeR : ∀ r ∈ calleeRetVerNames, exprFreeOfLocal r vArgExprs[k] = true := fun r hr =>
                hFreePrior r (List.mem_append_left _ hr) vArgExprs[k] (List.getElem_mem hk)
              have hIndepBind : ∀ (rs : List String) (vs : List Nat) (b : Env),
                  (∀ r ∈ rs, exprFreeOfLocal r vArgExprs[k] = true) →
                  Denote.evalExpr oracle fields { dArgs with bindings := Denote.bindValues b rs vs } vArgExprs[k] =
                    Denote.evalExpr oracle fields { dArgs with bindings := b } vArgExprs[k] := by
                intro rs
                induction rs with
                | nil => intro vs b _; cases vs <;> rfl
                | cons r rs' ihR =>
                    intro vs b hF
                    cases vs with
                    | nil => rfl
                    | cons v vs' =>
                        dsimp only [Denote.bindValues]
                        rw [ihR vs' _ (fun x hx => hF x (List.Mem.tail _ hx))]
                        exact evalExpr_bindValue_of_free oracle fields { dArgs with bindings := b }
                          r v vArgExprs[k] (hF r (List.Mem.head _))
              rw [hIndepBind calleeRetVerNames _ dArgs.bindings hFreeR]
              exact hVerK
            exact extractCalleeInitArgExprsAux_sound calleeRetVerNames calleeParamVerNames 0
              calleeFn.params args calleeParamVerNames (vInit.drop calleeRetVerNames.length) vArgExprs
              (fuel' + 1) c assumed dArgs { dArgs with bindings := bRets } [] argWords
              hInitExt (by simp) hArgWLen hEvalRaw hFreePrior hParamNoDup hFreeLater
          have hExecPro : Denote.execStmtList oracle fields dState (vArgsPre ++ vInit) = .continue dCallee := by
            rw [execStmtList_append_continue _ hExecA, ← List.take_append_drop calleeRetVerNames.length vInit,
                execStmtList_append_continue _ hExecRetInit, hExecParamInit]
          refine ⟨hArgWLen, hAddr1, dArgs, dCallee, hExecPro, hRefArgs, hPresCaller, rfl, ?_⟩
          have hLmapEq :
              (LocalBindings.buildParamsBindings
                (LocalBindings.buildParamsBindings [] calleeFn.returns calleeRetVerNames)
                calleeFn.params calleeParamVerNames).toLocalMap =
              calleeFrameLocalMap calleeFn.returns calleeRetVerNames calleeFn.params calleeParamVerNames := by
            simp only [LocalBindings.toLocalMap_buildParamsBindings, LocalBindings.toLocalMap_empty,
              calleeFrameLocalMap]
          rw [← hLmapEq] at hCalleeRef
          let calleeSt : SolState :=
            { exec := bindParams (initNamedReturns { stArgs.exec with locals := fun _ => none } calleeFn.returns)
                calleeFn.params argWords
              txEnv := stArgs.txEnv
              inUnchecked := false }
          have hCalleeAddr : calleeSt.exec.contractAddress = stArgs.exec.contractAddress := by
            have hBindAddr : ∀ (exec : SolcoreExecState) (ps : List SolParam) (ws : List Word),
                (bindParams exec ps ws).contractAddress = exec.contractAddress := by
              intro exec ps
              induction ps generalizing exec with
              | nil => intro ws; cases ws <;> rfl
              | cons p ps ih =>
                  intro ws; cases ws with
                  | nil => rfl
                  | cons w ws =>
                      unfold bindParams
                      split
                      · exact ih exec ws
                      · exact ih _ ws
            have hInitAddr : ∀ (exec : SolcoreExecState) (rs : List SolParam),
                (initNamedReturns exec rs).contractAddress = exec.contractAddress := by
              intro exec rs
              induction rs generalizing exec with
              | nil => rfl
              | cons r rs ih =>
                  unfold initNamedReturns
                  split
                  · exact ih exec
                  · exact ih _
            dsimp only [calleeSt]
            rw [hBindAddr, hInitAddr]
          rcases hBody calleeSt dCallee rfl hCalleeRef with ⟨hOutRef, hMetaBody, hNoRetOut, _⟩
          unfold InlinedCalleeBodyRefines
          dsimp only
          change match evalStmtList fuel' c oracle assumed innerBody? calleeSt outerStmts with
            | .cont sEnd =>
                ∃ dEnd, Denote.execStmtList oracle fields dCallee vCalleeBody = .continue dEnd ∧
                  WorldMatchesSolExec sEnd.exec dEnd.world ∧
                  SnapshotMatchesWorld sEnd.exec.contractAddress sEnd.exec.checkpoint initialWorld ∧
                  TxEnvAligned stArgs.txEnv dEnd ∧
                  calleeRetVerNames.map (Denote.lookupValue dEnd.bindings) =
                    (List.zipWith SolType.clean retTys (collectNamedReturnWords sEnd.exec calleeFn.returns)).map (·.val)
            | .ret vals sEnd => _
            | .rev bytes cp =>
                Denote.execStmtList oracle fields dCallee vCalleeBody = .revertWithData bytes ∧
                SnapshotMatchesWorld stArgs.exec.contractAddress cp initialWorld
            | .outOfFuel => False
          cases hRun : evalStmtList fuel' c oracle assumed innerBody? calleeSt outerStmts with
          | cont sEnd =>
              rw [hRun] at hOutRef hMetaBody
              rcases hOutRef with ⟨dEnd, hExecB, hRefEnd⟩
              refine ⟨dEnd, hExecB, hRefEnd.worldMatches, hRefEnd.checkpointMatches, ?_, ?_⟩
              · rw [← hMetaBody.2.1]; exact hRefEnd.txEnv_aligned
              · rw [hRetTys]
                exact collectNamedReturnWords_matches_bindings hRefEnd
                  calleeFn.returns calleeRetVerNames hRetLen hRetsOk hRetMap
          | ret vals sEnd =>
              exact False.elim (hNoRetOut hNoRetOuter (by cases innerBody? <;> simp [hNoRetInner]) vals sEnd hRun)
          | rev bytes cp =>
              rw [hRun] at hOutRef
              rw [hCalleeAddr] at hOutRef
              exact hOutRef
          | outOfFuel =>
              rw [hRun] at hOutRef
              exact False.elim hOutRef)
  -- Translate `ExprCallRefinesInlinedStmts` to `ExprCoreSound`
  cases hCall : evalExpr (fuel' + 1) c oracle assumed sState (.internalCall callee args retTys) with
  | ok retWords restoredSt =>
      rw [hCall] at hCallRef
      rcases hCallRef with ⟨dEnd, hExecAll, hRefRestored, hRetVals⟩
      have hMeta : restoredSt.exec.contractAddress = sState.exec.contractAddress ∧
          restoredSt.txEnv = sState.txEnv ∧ restoredSt.inUnchecked = sState.inUnchecked := by
        rw [evalExpr] at hCall
        have hA := hArgs sState dState hUnchk hRef
        cases hEvalA : evalExprList (fuel' + 1) c oracle assumed sState args with
        | rev _ _ => rw [hEvalA] at hCall; cases hCall
        | outOfFuel => rw [hEvalA] at hCall; cases hCall
        | ok argWords stArgs =>
            rw [hEvalA] at hCall hA
            rcases hA with ⟨hAddr1, hTx1, hUn1, dArgs, _, hRefArgs, _⟩
            have hArgWLen : argWords.length = calleeFn.params.length :=
              (evalExprList_ok_length hEvalA).trans hArgsLen
            rcases bindCalleeFrame_refines hRefArgs hRetLen hArgWLen hParamLen
                hCallerDisj hRetNoDup hParamNoDup hCrossDisj with ⟨hCalleeRef, _⟩
            have hLmapEq :
                (LocalBindings.buildParamsBindings
                  (LocalBindings.buildParamsBindings [] calleeFn.returns calleeRetVerNames)
                  calleeFn.params calleeParamVerNames).toLocalMap =
                calleeFrameLocalMap calleeFn.returns calleeRetVerNames calleeFn.params calleeParamVerNames := by
              simp only [LocalBindings.toLocalMap_buildParamsBindings, LocalBindings.toLocalMap_empty,
                calleeFrameLocalMap]
            rw [← hLmapEq] at hCalleeRef
            rcases hBody _ _ rfl hCalleeRef with ⟨_, hMetaBody, hNoRetOut, _⟩
            unfold evalInternalCall at hCall
            simp only [hFind, hPrep] at hCall
            split at hCall; · cases hCall
            cases hRun : evalStmtList fuel' c oracle assumed innerBody? _ outerStmts with
            | cont sEnd =>
                rw [hRun] at hCall hMetaBody
                injection hCall with _ hRest
                subst hRest
                have hAddrC : sEnd.exec.contractAddress = stArgs.exec.contractAddress := by
                  have h1 := hMetaBody.1
                  have hBindAddr : ∀ (exec : SolcoreExecState) (ps : List SolParam) (ws : List Word),
                      (bindParams exec ps ws).contractAddress = exec.contractAddress := by
                    intro exec ps
                    induction ps generalizing exec with
                    | nil => intro ws; cases ws <;> rfl
                    | cons p ps ih =>
                        intro ws; cases ws with
                        | nil => rfl
                        | cons w ws =>
                            unfold bindParams
                            split
                            · exact ih exec ws
                            · exact ih _ ws
                  have hInitAddr : ∀ (exec : SolcoreExecState) (rs : List SolParam),
                      (initNamedReturns exec rs).contractAddress = exec.contractAddress := by
                    intro exec rs
                    induction rs generalizing exec with
                    | nil => rfl
                    | cons r rs ih =>
                        unfold initNamedReturns
                        split
                        · exact ih exec
                        · exact ih _
                  rw [hBindAddr, hInitAddr] at h1
                  exact h1
                exact ⟨hAddrC.trans hAddr1, hTx1, hUn1⟩
            | ret vals sEnd =>
                exact False.elim (hNoRetOut hNoRetOuter (by cases innerBody? <;> simpa using hNoRetInner) vals sEnd hRun)
            | rev _ _ => rw [hRun] at hCall; cases hCall
            | outOfFuel => rw [hRun] at hCall; cases hCall
      have hEvalRetExprs : Denote.evalExprList oracle fields dEnd (calleeRetVerNames.map .localVar) =
          some (retWords.map (·.val)) := by
        rw [← hRetVals]
        have hAux : ∀ (vs : List String),
            Denote.evalExprList oracle fields dEnd (vs.map .localVar) =
              some (vs.map (Denote.lookupValue dEnd.bindings)) := by
          intro vs
          induction vs with
          | nil => rfl
          | cons r rs ih =>
              simp only [List.map_cons, denoteEvalExprList_cons, ih, Denote.evalExpr]
        exact hAux calleeRetVerNames
      exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2, dEnd, hExecAll, hRefRestored, hEvalRetExprs⟩
  | rev bytes cp =>
      rw [hCall] at hCallRef
      exact hCallRef
  | outOfFuel =>
      rw [hCall] at hCallRef
      exact False.elim hCallRef

/-! ## 6. Per-Constructor `StmtCert` Soundness Helper Lemmas -/

private theorem stmtListHasReturn_append (xs ys : List SolStmt) :
    stmtListHasReturn (xs ++ ys) = (stmtListHasReturn xs || stmtListHasReturn ys) := by
  induction xs with
  | nil => simp [stmtListHasReturn]
  | cons x rest ih => simp [stmtListHasReturn, ih, Bool.or_assoc]

theorem stmtListReturnArityAndCleanOk_append (retTys : List SolType) (xs ys : List SolStmt) :
    stmtListReturnArityAndCleanOk retTys (xs ++ ys) =
      (stmtListReturnArityAndCleanOk retTys xs && stmtListReturnArityAndCleanOk retTys ys) := by
  induction xs with
  | nil => simp [stmtListReturnArityAndCleanOk]
  | cons x rest ih => simp [stmtListReturnArityAndCleanOk, ih, Bool.and_assoc]

private theorem evalExprList_clean_zipWith
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ {retTys : List SolType} {es : List SolExpr} {sState sEnd : SolState} {ws : List Word},
      es.length = retTys.length →
      (retTys.zip es).all (fun (ty, e) => solExprAlwaysCleanFor ty e) = true →
      evalExprList fuel c oracle assumed sState es = .ok ws sEnd →
      ws.length = retTys.length ∧ List.zipWith SolType.clean retTys ws = ws
  | [], [], _, _, ws, _, _, hEval => by
      rw [evalExprList_nil] at hEval; injection hEval with hW _; subst hW; exact ⟨rfl, rfl⟩
  | ty :: tys, e :: es, sState, sEnd, ws, hLen, hAll, hEval => by
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hAll
      rw [evalExprList_cons] at hEval
      cases h1 : (evalExpr fuel c oracle assumed sState e).toOne with
      | rev _ _ => rw [h1] at hEval; cases hEval
      | outOfFuel => rw [h1] at hEval; cases hEval
      | ok w sSt1 =>
          rw [h1] at hEval; dsimp only at hEval
          cases h2 : evalExprList fuel c oracle assumed sSt1 es with
          | rev _ _ => rw [h2] at hEval; cases hEval
          | outOfFuel => rw [h2] at hEval; cases hEval
          | ok ws' sSt2 =>
              rw [h2] at hEval
              injection hEval with hWs _; subst hWs
              rcases evalExprList_clean_zipWith (Nat.succ.inj hLen) hAll.2 h2 with ⟨hL, hZ⟩
              exact ⟨congrArg Nat.succ hL, by
                simp only [List.zipWith_cons_cons, solExprAlwaysCleanFor_sound hAll.1 h1, hZ]⟩
  | [], _ :: _, _, _, _, hLen, _, _ => by cases hLen
  | _ :: _, [], _, _, _, hLen, _, _ => by cases hLen

/-! ### Inlined Calls and Re-Cleaned Values -/

/-- A call the model inlined, certified through its SolAST inlining (`Inline`). -/
theorem verifyExpr_inlinedCall_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {f : String} {args : List SolExpr} {retTys : List SolType} {fn : SolFunction}
    {σ : Inline.ParamSubst} {e' : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (hFind : c.findFn? f = some fn) (hσ : Inline.paramSubstOf fn.params args = some σ)
    (hInl : Inline.inlineCallee fn σ = some e') (hOk : Inline.inlineCallOk fn retTys = true)
    (hCl : (Inline.calleeResultExprs fn).all (fun x =>
      retTys.all (fun rt => solExprAlwaysCleanFor rt x)) = true)
    (hFuel : 0 < fuel)
    (hInner : ExprCoreSound fields c errs oracle assumed false lmap fuel initialWorld e' vPre [vExpr]) :
    ExprCoreSound fields c errs oracle assumed false lmap fuel initialWorld
      (.internalCall f args retTys) vPre [vExpr] := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  have hClean : ∀ x ∈ Inline.calleeResultExprs fn, ∀ rt ∈ retTys,
      Inline.CleanFor c oracle assumed rt x := by
    intro x hx rt hrt fuel' st w st' h
    simp only [List.all_eq_true] at hCl
    exact solExprAlwaysCleanFor_sound (hCl x hx rt hrt) h
  refine ExprCoreSound.of_singleton (fun sState dState hU hRef => ?_)
  rw [Inline.evalExpr_internalCall_inline c oracle assumed hFind hOk hσ hInl hClean hU]
  have h1 := hInner.toOne sState dState hU hRef
  cases hx : (evalExpr (n + 1) c oracle assumed sState e').toOne with
  | ok w s => rw [hx] at h1; simp only [Inline.oneOutcome]; exact ⟨w, rfl, h1⟩
  | rev b cp => rw [hx] at h1; simp only [Inline.oneOutcome]; exact h1
  | outOfFuel => rw [hx] at h1; exact h1.elim

/-- A model value cleaned again at a type its SolAST expression is always clean at. -/
theorem verifyExpr_cleaned_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {ty : SolType} {sExpr : SolExpr} {vPre : List Stmt} {v vExpr : Expr}
    (hAC : solExprAlwaysCleanFor ty sExpr = true) (hEq : exprEq vExpr (cleanVerityExpr ty v) = true)
    (hInner : ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld
      sExpr vPre [v]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld sExpr vPre [vExpr] := by
  rw [exprEq_eq vExpr hEq]
  refine ExprCoreSound.of_singleton (fun sState dState hU hRef => ?_)
  have h1 := hInner.toOne sState dState hU hRef
  have h0 := hInner sState dState hU hRef
  cases hE : evalExpr fuel c oracle assumed sState sExpr with
  | ok vals s1 =>
      rw [hE] at h0 h1
      rcases h0 with ⟨_, _, _, dSt0, _, _, hL⟩
      rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hL
      cases hV0 : Denote.evalExpr oracle fields dSt0 v with
      | none => rw [hV0] at hL; cases hL
      | some x =>
          rw [hV0] at hL
          injection hL with hL
          rcases vals with _ | ⟨w, _ | _⟩ <;> try (cases hL; done)
          have hOne : (evalExpr fuel c oracle assumed sState sExpr).toOne = .ok w s1 := by
            rw [hE]; rfl
          have hCl := solExprAlwaysCleanFor_sound hAC hOne
          simp only [ExprOutcome.toOne_ok_singleton] at h1
          rcases h1 with ⟨hA, hT, hUn, dSt1, hEx, hR1, hV⟩
          refine ⟨w, rfl, hA, hT, hUn, dSt1, hEx, hR1, ?_⟩
          rw [cleanVerityExpr_evalExpr ty hV, hCl]
  | rev b cp => rw [hE] at h0; exact h0
  | outOfFuel => rw [hE] at h0; exact h0.elim

theorem substStmts_noReturn {σ : Inline.ParamSubst} :
    ∀ {ss ss' : List SolStmt}, Inline.substStmts σ ss = some ss' →
      stmtListHasReturn ss' = false ∧ ∀ retTys, stmtListReturnArityAndCleanOk retTys ss' = true
  | [], ss', h => by
      simp only [Inline.substStmts, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ => rfl⟩
  | s :: rest, ss', h => by
      simp only [Inline.substStmts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨s', hs, rest', hr, rfl⟩ := h
      have ih := substStmts_noReturn hr
      cases s <;> simp only [Inline.substStmt, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, reduceCtorEq, false_and, exists_false] at hs
      case storageWrite sl pk ty rhs =>
        obtain ⟨sl', _, rhs', _, rfl⟩ := hs
        refine ⟨?_, fun retTys => ?_⟩
        · simp only [stmtListHasReturn, stmtHasReturn, ih.1, Bool.or_false]
        · simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, ih.2 retTys,
            Bool.and_true]

/-- A void call the model inlined, certified through its SolAST inlining (`Inline`). -/
theorem verifyStmt_inlinedVoidCall_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {innerBody : Option (List SolStmt)} {lmapIn lmapOut : LocalMap} {fuel : Nat}
    {initialWorld : Verity.ContractState}
    {f : String} {args : List SolExpr} {fn : SolFunction} {σ : Inline.ParamSubst}
    {body' : List SolStmt} {vStmts : List Stmt}
    (hFind : c.findFn? f = some fn) (hOk : Inline.inlineVoidOk fn = true)
    (hσ : Inline.paramSubstOf fn.params args = some σ)
    (hSub : Inline.substStmts σ fn.body = some body') (hFuel : 0 < fuel)
    (hInner : StmtSliceSound fields c errs oracle assumed false innerBody lmapIn lmapOut fuel
      initialWorld body' vStmts) :
    StmtSliceSound fields c errs oracle assumed false innerBody lmapIn lmapOut fuel initialWorld
      [.exprStmt (.internalCall f args [])] vStmts := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  intro sState dState hU hRef
  have hEq := Inline.evalStmtList_voidCall_inline c oracle assumed innerBody (n := n) (B := sState)
    hFind hOk hσ hSub hU
  have hNR := substStmts_noReturn hSub
  rcases hInner sState dState hU hRef with ⟨h1, h2, h3, h4⟩
  refine ⟨by rw [hEq]; exact h1, by rw [hEq]; exact h2, ?_, ?_⟩
  · intro _ hIB vals st1
    rw [hEq]
    exact h3 hNR.1 hIB vals st1
  · intro retTys _ hIB vals st1 hR
    rw [hEq] at hR
    exact h4 retTys (hNR.2 retTys) hIB vals st1 hR

theorem verifyStmt_nil_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody lmap lmap fuel initialWorld [] [] := by
  intro sState dState _ hRef
  rw [evalStmtList_nil, Proofs.ControlFlow.execStmtList_nil]
  exact ⟨⟨dState, rfl, hRef⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_seq_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn lmapMid lmapOut : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {s1 s2 : List SolStmt} {v1 v2 : List Stmt}
    (h1 : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody lmapIn lmapMid fuel initialWorld s1 v1)
    (h2 : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody lmapMid lmapOut fuel initialWorld s2 v2) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody lmapIn lmapOut fuel initialWorld
      (s1 ++ s2) (v1 ++ v2) := by
  intro sState dState hUnchk hRef
  rw [Proofs.ControlFlow.evalStmtList_append, Proofs.ControlFlow.execStmtList_append]
  rcases h1 sState dState hUnchk hRef with ⟨hOut1, hMeta1, hNoRet1, hRetOk1⟩
  cases hRun1 : evalStmtList fuel c oracle assumed innerBody sState s1 with
  | cont sMid =>
      rw [hRun1] at hOut1 hMeta1
      dsimp only
      rcases hOut1 with ⟨dMid, hExec1, hRefMid⟩
      rw [hExec1]
      dsimp only
      rcases h2 sMid dMid (hMeta1.2.2.trans hUnchk) hRefMid with ⟨hOut2, hMeta2, hNoRet2, hRetOk2⟩
      rw [hMeta1.1] at hOut2
      refine ⟨hOut2, ?_, ?_, ?_⟩
      · cases hRun2 : evalStmtList fuel c oracle assumed innerBody sMid s2 with
        | cont sEnd =>
            rw [hRun2] at hMeta2
            exact ⟨hMeta2.1.trans hMeta1.1, hMeta2.2.1.trans hMeta1.2.1, hMeta2.2.2.trans hMeta1.2.2⟩
        | ret _ sEnd =>
            rw [hRun2] at hMeta2
            exact ⟨hMeta2.1.trans hMeta1.1, hMeta2.2.1.trans hMeta1.2.1, hMeta2.2.2.trans hMeta1.2.2⟩
        | rev _ _ => trivial
        | outOfFuel => trivial
      · intro hNR hNRI vals st1
        rw [stmtListHasReturn_append, Bool.or_eq_false_iff] at hNR
        exact hNoRet2 hNR.2 hNRI vals st1
      · intro retTys hRO hROI vals st1 hEq
        rw [stmtListReturnArityAndCleanOk_append, Bool.and_eq_true] at hRO
        exact hRetOk2 retTys hRO.2 hROI vals st1 hEq
  | ret vals sMid =>
      rw [hRun1] at hOut1 hMeta1
      rcases hOut1 with ⟨dMid, hTerm, hWorld, hTx⟩
      refine ⟨⟨dMid, ?_, hWorld, hTx⟩, hMeta1, ?_, ?_⟩
      · rcases hTerm with ⟨w, hV, hExec⟩ | ⟨hExec, hStop⟩
        · rw [hExec]; exact Or.inl ⟨w, hV, rfl⟩
        · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
      · intro hNR hNRI v' st' hEq
        rw [stmtListHasReturn_append, Bool.or_eq_false_iff] at hNR
        injection hEq with hv hst; subst hv; subst hst
        exact hNoRet1 hNR.1 hNRI vals sMid hRun1
      · intro retTys hRO hROI v' st' hEq
        rw [stmtListReturnArityAndCleanOk_append, Bool.and_eq_true] at hRO
        injection hEq with hv hst; subst hv; subst hst
        exact hRetOk1 retTys hRO.1 hROI vals sMid hRun1
  | rev bytes cp =>
      rw [hRun1] at hOut1
      rcases hOut1 with ⟨hExec1, hSnap⟩
      rw [hExec1]
      exact ⟨⟨rfl, hSnap⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel =>
      rw [hRun1] at hOut1
      exact False.elim hOut1

theorem verifyStmt_skip_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody lmap lmap fuel initialWorld [.skip] [] := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt_skip, Proofs.ControlFlow.execStmtList_nil]
  exact ⟨⟨dState, rfl, hRef⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_block_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn lmapInner : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {ss : List SolStmt} {vStmts : List Stmt}
    (hInner : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapInner.toLocalMap fuel initialWorld ss vStmts) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (lmapIn.inter lmapInner).toLocalMap fuel initialWorld [.block ss] vStmts := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_block]
  rcases hInner sState dState hUnchk hRef with ⟨hOut, hMeta, hNoRet, hRetOk⟩
  refine ⟨solOutcomeRefinesStmtOutcome_weaken_localMap (LocalBindings.inter_submap_right lmapIn lmapInner) hOut,
    hMeta, ?_, ?_⟩
  · intro hNR hNRI
    simp only [stmtListHasReturn, stmtHasReturn, Bool.or_false] at hNR
    exact hNoRet hNR hNRI
  · intro retTys hRO hROI
    simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true] at hRO
    exact hRetOk retTys hRO hROI

theorem verifyStmt_uncheckedBlock_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn lmapInner : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {ss : List SolStmt} {vStmts : List Stmt}
    (hInner : StmtSliceSound fields c errs oracle assumed true innerBody
      lmapIn.toLocalMap lmapInner.toLocalMap fuel initialWorld ss vStmts) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (lmapIn.inter lmapInner).toLocalMap fuel initialWorld [.uncheckedBlock ss] vStmts := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt_uncheckedBlock]
  have hRefTrue : SolStateRefinesDenote lmapIn.toLocalMap errs
      { sState with inUnchecked := true } dState initialWorld := { hRef with }
  rcases hInner { sState with inUnchecked := true } dState rfl hRefTrue with ⟨hOut, hMeta, hNoRet, hRetOk⟩
  have hWeak := solOutcomeRefinesStmtOutcome_weaken_localMap (LocalBindings.inter_submap_right lmapIn lmapInner) hOut
  cases hRun : evalStmtList fuel c oracle assumed innerBody { sState with inUnchecked := true } ss with
  | cont sEnd =>
      rw [hRun] at hWeak hMeta
      rcases hWeak with ⟨dEnd, hExec, hRefEnd⟩
      exact ⟨⟨dEnd, hExec, { hRefEnd with }⟩,
        ⟨hMeta.1, hMeta.2.1, rfl⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | ret vals sEnd =>
      rw [hRun] at hWeak hMeta
      rcases hWeak with ⟨dEnd, hTerm, hWorld, hTx⟩
      refine ⟨⟨dEnd, hTerm, hWorld, hTx⟩, ⟨hMeta.1, hMeta.2.1, rfl⟩, ?_, ?_⟩
      · intro hNR hNRI v' st' hEq
        simp only [stmtListHasReturn, stmtHasReturn, Bool.or_false] at hNR
        exact hNoRet hNR hNRI vals sEnd hRun
      · intro retTys hRO hROI v' st' hEq
        simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true] at hRO
        injection hEq with hv _; subst hv
        exact hRetOk retTys hRO hROI vals sEnd hRun
  | rev bytes cp =>
      rw [hRun] at hWeak
      exact ⟨hWeak, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel =>
      rw [hRun] at hWeak
      exact False.elim hWeak

theorem verifyStmt_declLocalNone_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {solName verName : String} {ty : SolType}
    (hDisj : lmapIn.disjointTarget verName = true) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (lmapIn.insert solName verName).toLocalMap fuel initialWorld
      [.declLocal solName ty none] [.letVar verName (.literal 0)] := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt, Proofs.ControlFlow.execStmtList_singleton]
  have hLet : Denote.execStmt oracle fields dState (.letVar verName (.literal 0)) =
      .continue { dState with bindings := Denote.bindValue dState.bindings verName 0 } := rfl
  rw [hLet]
  rw [SolType.clean_zero]
  have hRef' := setLocal_insert_preserves_refines hRef solName Word.zero
    (LocalBindings.disjointTarget_sound hDisj)
  rw [← LocalBindings.toLocalMap_insert] at hRef'
  exact ⟨⟨_, rfl, hRef'⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_declLocalSome_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {solName verName : String} {ty : SolType} {initExpr : SolExpr}
    {vPre : List Stmt} {vInit vExpr : Expr}
    (hDisj : lmapIn.disjointTarget verName = true)
    (hClean : matchCleanedExpr ty initExpr vInit vExpr = true)
    (hExpr : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      initExpr vPre [vInit]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (lmapIn.insert solName verName).toLocalMap fuel initialWorld
      [.declLocal solName ty (some initExpr)] (vPre ++ [.letVar verName vExpr]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt]
  have h1 := hExpr.toOne sState dState hUnchk hRef
  cases hEval : (evalExpr fuel c oracle assumed sState initExpr).toOne with
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1
  | ok w sSt1 =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecPre, hRef1, hVerInit⟩
      have hVerClean := matchCleanedExpr_sound hClean hEval hVerInit
      have hLet : Denote.execStmt oracle fields dSt1 (.letVar verName vExpr) =
          .continue { dSt1 with bindings := Denote.bindValue dSt1.bindings verName (ty.clean w).val } := by
        unfold Denote.execStmt; rw [hVerClean]
      have hRef' := setLocal_insert_preserves_refines hRef1 solName (ty.clean w)
        (LocalBindings.disjointTarget_sound hDisj)
      rw [← LocalBindings.toLocalMap_insert] at hRef'
      refine ⟨⟨_, ?_, hRef'⟩, ⟨hAddr1, hTx1, hUn1⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      rw [execStmtList_append_continue _ hExecPre, Proofs.ControlFlow.execStmtList_singleton, hLet]

theorem verifyStmt_assignLocal_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {solName verName : String} {ty : SolType} {rhs : SolExpr}
    {vPre : List Stmt} {vRhs vExpr : Expr}
    (hMap : lmapIn.lookup solName = some verName)
    (hInj : lmapIn.injectiveOn = true)
    (hClean : matchCleanedExpr ty rhs vRhs vExpr = true)
    (hExpr : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      rhs vPre [vRhs]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.assignLocal solName ty rhs] (vPre ++ [.assignVar verName vExpr]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_assignLocal]
  have h1 := hExpr.toOne sState dState hUnchk hRef
  cases hEval : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1
  | ok w sSt1 =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecPre, hRef1, hVerRhs⟩
      have hVerClean := matchCleanedExpr_sound hClean hEval hVerRhs
      have hAsgn : Denote.execStmt oracle fields dSt1 (.assignVar verName vExpr) =
          .continue { dSt1 with bindings := Denote.bindValue dSt1.bindings verName (ty.clean w).val } := by
        unfold Denote.execStmt; rw [hVerClean]
      have hRef' := setLocal_preserves_refines hRef1 (ty.clean w) hMap (LocalBindings.injectiveOn_sound hInj)
      refine ⟨⟨_, ?_, hRef'⟩, ⟨hAddr1, hTx1, hUn1⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      rw [execStmtList_append_continue _ hExecPre, Proofs.ControlFlow.execStmtList_singleton, hAsgn]

private theorem evalExprList_denote_len
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState} :
    ∀ {es : List Expr} {ns : List Nat},
      Denote.evalExprList oracle fields dState es = some ns → es.length = ns.length
  | [], _, h => by rw [denoteEvalExprList_nil] at h; injection h with hEq; subst hEq; rfl
  | e :: rest, ns, h => by
      rw [denoteEvalExprList_cons] at h
      cases hE : Denote.evalExpr oracle fields dState e with
      | none => rw [hE] at h; cases h
      | some v =>
          rw [hE] at h; dsimp only at h
          cases hR : Denote.evalExprList oracle fields dState rest with
          | none => rw [hR] at h; cases h
          | some vs =>
              rw [hR] at h; injection h with hEq; subst hEq
              exact congrArg Nat.succ (evalExprList_denote_len hR)

private theorem bindTupleLocals_zip_sound
    {oracle : DenoteOracle} {fields : List Field}
    {localMap : LocalMap} {errors : List ErrorDef} {initialWorld : Verity.ContractState}
    (hInj : localMap.injectiveOn)
    {solNames verNames : List (Option String)}
    (hTargets : TupleTargetsAligned localMap solNames verNames) :
    ∀ {sSt : SolState} {dSt : DenoteState} {vals : List Word} {vExprs : List Expr},
      SolStateRefinesDenote localMap errors sSt dSt initialWorld →
      Denote.evalExprList oracle fields dSt vExprs = some (vals.map (·.val)) →
      (∀ vOpt ∈ verNames, ∀ vn, vOpt = some vn → ∀ e ∈ vExprs, exprFreeOfLocal vn e = true) →
      ∃ dStEnd,
        Denote.execStmtList oracle fields dSt (zipTupleAssignStmts verNames vExprs) = .continue dStEnd ∧
        SolStateRefinesDenote localMap errors
          { sSt with exec := bindTupleLocals sSt.exec solNames vals } dStEnd initialWorld := by
  induction hTargets with
  | nil => intro sSt dSt vals vExprs hRef _ _; cases vals <;> exact ⟨dSt, rfl, hRef⟩
  | @cons_none solRest verRest _ ih =>
      intro sSt dSt vals vExprs hRef hEval hFree
      cases vExprs with
      | nil =>
          rw [denoteEvalExprList_nil] at hEval; injection hEval with hM
          cases vals with
          | nil => exact ⟨dSt, rfl, hRef⟩
          | cons _ _ => cases hM
      | cons e eRest =>
          rw [denoteEvalExprList_cons] at hEval
          cases hd : Denote.evalExpr oracle fields dSt e with
          | none => rw [hd] at hEval; cases hEval
          | some v =>
              rw [hd] at hEval; dsimp only at hEval
              cases ht : Denote.evalExprList oracle fields dSt eRest with
              | none => rw [ht] at hEval; cases hEval
              | some vs =>
                  rw [ht] at hEval; injection hEval with hM
                  cases vals with
                  | nil => cases hM
                  | cons w wRest =>
                      simp only [List.map_cons, List.cons.injEq] at hM
                      exact ih hRef (hM.2 ▸ ht) (fun vOpt hv vn hS ex he =>
                        hFree vOpt (List.Mem.tail _ hv) vn hS ex (List.Mem.tail _ he))
  | @cons_some solName verName solRest verRest hMapSol _ ih =>
      intro sSt dSt vals vExprs hRef hEval hFree
      cases vExprs with
      | nil =>
          rw [denoteEvalExprList_nil] at hEval; injection hEval with hM
          cases vals with
          | nil => exact ⟨dSt, rfl, hRef⟩
          | cons _ _ => cases hM
      | cons e eRest =>
          rw [denoteEvalExprList_cons] at hEval
          cases hd : Denote.evalExpr oracle fields dSt e with
          | none => rw [hd] at hEval; cases hEval
          | some v =>
              rw [hd] at hEval; dsimp only at hEval
              cases ht : Denote.evalExprList oracle fields dSt eRest with
              | none => rw [ht] at hEval; cases hEval
              | some vs =>
                  rw [ht] at hEval; injection hEval with hM
                  cases vals with
                  | nil => cases hM
                  | cons w wRest =>
                      simp only [List.map_cons, List.cons.injEq] at hM
                      rcases hM with ⟨rfl, hVsEq⟩
                      let dStNext : DenoteState :=
                        { dSt with bindings := Denote.bindValue dSt.bindings verName w.val }
                      have hStep : Denote.execStmt oracle fields dSt (.assignVar verName e) = .continue dStNext := by
                        unfold Denote.execStmt; rw [hd]
                      have hRefNext := setLocal_preserves_refines hRef w hMapSol hInj
                      have hRestEval : Denote.evalExprList oracle fields dStNext eRest =
                          some (wRest.map (·.val)) := by
                        rw [← hVsEq, ← ht]
                        have hEqL : ∀ es : List Expr,
                            (∀ ex ∈ es, exprFreeOfLocal verName ex = true) →
                            Denote.evalExprList oracle fields dStNext es =
                              Denote.evalExprList oracle fields dSt es := by
                          intro es hAll
                          induction es with
                          | nil => rfl
                          | cons ex exs ihL =>
                              rw [denoteEvalExprList_cons, denoteEvalExprList_cons,
                                  evalExpr_bindValue_of_free oracle fields dSt verName w.val ex
                                    (hAll ex (List.Mem.head _)),
                                  ihL (fun y hy => hAll y (List.Mem.tail _ hy))]
                        exact hEqL eRest (fun ex he =>
                          hFree (some verName) (List.Mem.head _) verName rfl ex (List.Mem.tail _ he))
                      rcases ih hRefNext hRestEval (fun vOpt hv vn hS ex he =>
                        hFree vOpt (List.Mem.tail _ hv) vn hS ex (List.Mem.tail _ he)) with
                        ⟨dStEnd, hRestExec, hEndRef⟩
                      exact ⟨dStEnd, by
                        rw [zipTupleAssignStmts, Proofs.ControlFlow.execStmtList_cons, hStep]
                        exact hRestExec,
                        hEndRef⟩

theorem verifyStmt_assignTuple_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {solNames verNames : List (Option String)} {rhs : SolExpr}
    {vPre : List Stmt} {vExprs : List Expr}
    (hInj : lmapIn.injectiveOn = true)
    (hTargets : tupleTargetsAlignedBool lmapIn solNames verNames = true)
    (hLen : vExprs.length = verNames.length)
    (hFree : verNames.all (fun vOpt => match vOpt with | none => true | some vn => vExprs.all (exprFreeOfLocal vn)) = true)
    (hMulti : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      rhs vPre vExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.assignTuple solNames rhs] (vPre ++ zipTupleAssignStmts verNames vExprs) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_assignTuple]
  have h1 := hMulti sState dState hUnchk hRef
  cases hEval : evalExpr fuel c oracle assumed sState rhs with
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1
  | ok vals sSt1 =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecPre, hRef1, hEvalList⟩
      have hTA := tupleTargetsAlignedBool_sound hTargets
      have hValsLen : vals.length = solNames.length := by
        have hL1 := evalExprList_denote_len hEvalList
        have hL2 := hTA.length_eq
        rw [List.length_map] at hL1; omega
      have hBeq : (vals.length == solNames.length) = true := beq_iff_eq.mpr hValsLen
      rw [if_pos hBeq]
      have hFree' : ∀ vOpt ∈ verNames, ∀ vn, vOpt = some vn → ∀ e ∈ vExprs, exprFreeOfLocal vn e = true := by
        intro vOpt hv vn hS e he
        rw [List.all_eq_true] at hFree
        have h := hFree vOpt hv
        rw [hS, List.all_eq_true] at h
        exact h e he
      rcases bindTupleLocals_zip_sound (LocalBindings.injectiveOn_sound hInj) hTA
          hRef1 hEvalList hFree' with ⟨dStEnd, hZip, hRefEnd⟩
      refine ⟨⟨dStEnd, (execStmtList_append_continue _ hExecPre).trans hZip, hRefEnd⟩,
        ⟨(bindTupleLocals_contractAddress sSt1.exec solNames vals).trans hAddr1, hTx1, hUn1⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_storageWriteUnpacked_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {rawField : String} {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {slotSol rhs : SolExpr} {ty : SolType}
    {preSlot preVal : List Stmt} {vSlotExpr vRawVal vValExpr : Expr}
    (hRaw : HasRawStorageField fields rawField)
    (hPres : exprPreservedAcrossStmts preSlot vValExpr = true)
    (hClean : matchCleanedExpr ty rhs vRawVal vValExpr = true)
    (hSlot : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      slotSol preSlot [vSlotExpr])
    (hVal : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      rhs preVal [vRawVal]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.storageWrite slotSol none ty rhs]
      ((preVal ++ preSlot) ++ [.setStorageArrayElement rawField vSlotExpr vValExpr]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton]
  have h1 := hVal.toOne sState dState hUnchk hRef
  cases hEvalV : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | rev bytes cp =>
      rw [hEvalV] at h1
      rw [evalStmt_storageWrite, hEvalV]
      rw [List.append_assoc]
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalV] at h1; exact False.elim h1
  | ok valW sSt1 =>
      rw [hEvalV] at h1
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecV, hRef1, hVerV1⟩
      have h2 := hSlot.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEvalS : (evalExpr fuel c oracle assumed sSt1 slotSol).toOne with
      | rev bytes cp =>
          rw [hEvalS] at h2
          rw [evalStmt_storageWrite, hEvalV]; dsimp only; rw [hEvalS]
          rw [hAddr1] at h2
          rw [List.append_assoc, execStmtList_append_continue _ hExecV]
          exact ⟨⟨execStmtList_append_revertWithData _ h2.1, h2.2⟩, trivial,
            fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      | outOfFuel => rw [hEvalS] at h2; exact False.elim h2
      | ok slotW sSt2 =>
          rw [hEvalS] at h2
          rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hExecS, hRef2, hVerS2⟩
          have hVerVal2 : Denote.evalExpr oracle fields dSt2 vValExpr = some (ty.clean valW).val := by
            rw [exprPreservedAcrossStmts_sound hPres hExecS hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact matchCleanedExpr_sound hClean hEvalV hVerV1
          rcases storageWrite_unpacked_refines innerBody hRaw hEvalV hEvalS hRef2 hVerS2 hVerVal2 with
            ⟨hSol, ⟨dStEnd, hExecW, hRefEnd⟩, _⟩
          rw [hSol]
          refine ⟨⟨dStEnd, ?_, hRefEnd⟩, ⟨hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1⟩,
            fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          rw [execStmtList_append_continue _ ((execStmtList_append_continue _ hExecV).trans hExecS),
              Proofs.ControlFlow.execStmtList_singleton, hExecW]

/-- A named top-level field write: the model's `setStorage fieldName v` after `vPre`
    refines `storageWrite (topSlot slot ty) packed ty rhs` when `fieldName` resolves to `slot`
    with the same packing (`directFieldWriteOk`). -/
theorem verifyStmt_directStorageWrite_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {fieldName : String} {slotConst : Word} {packed : Option PackedBits} {ty : SolType}
    {rhs : SolExpr} {vPre : List Stmt} {vRawVal vValExpr : Expr}
    (hField : directFieldWriteOk fields fieldName slotConst packed = true)
    (hClean : matchCleanedExpr ty rhs vRawVal vValExpr = true)
    (hVal : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      rhs vPre [vRawVal]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.storageWrite (.topSlot slotConst ty) packed ty rhs]
      (vPre ++ [.setStorage fieldName vValExpr]) := by
  rcases directFieldWriteOk_sound hField with ⟨field, hFind, hTr, hAl, hPk⟩
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton]
  have h2 := hVal.toOne sState dState hUnchk hRef
  cases hEvalV : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | rev bytes cp =>
      rw [hEvalV] at h2
      rw [evalStmt_storageWrite, hEvalV]
      exact ⟨⟨execStmtList_append_revertWithData _ h2.1, h2.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalV] at h2; exact False.elim h2
  | ok valW sSt2 =>
      rw [hEvalV] at h2
      rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hExecV, hRef2, hVerV2⟩
      have hVerVal2 := matchCleanedExpr_sound hClean hEvalV hVerV2
      cases packed with
      | none =>
          rcases directStorageWrite_unpacked_refines innerBody hFind hTr hPk hAl hEvalV hRef2
              hVerVal2 with ⟨hSol, ⟨dEnd, hExecW, hRefEnd⟩, _⟩
          rw [hSol]
          refine ⟨⟨dEnd, ?_, hRefEnd⟩, ⟨hAddr2, hTx2, hUn2⟩,
            fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          rw [execStmtList_append_continue _ hExecV, Proofs.ControlFlow.execStmtList_singleton,
            hExecW]
      | some pb =>
          rcases directStorageWrite_packed_refines innerBody hFind hTr hPk hAl hEvalV hRef2
              hVerVal2 with ⟨hSol, dEnd, hExecW, hRefEnd⟩
          rw [hSol]
          refine ⟨⟨dEnd, ?_, hRefEnd⟩, ⟨hAddr2, hTx2, hUn2⟩,
            fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
          rw [execStmtList_append_continue _ hExecV, Proofs.ControlFlow.execStmtList_singleton,
            hExecW]

theorem verifyStmt_storageWritePacked_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {rawField : String} {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {slotSol rhs : SolExpr} {pb : PackedBits} {ty : SolType}
    {slotTmp curTmp : String} {offsetZeroSimplified : Bool}
    {preSlot preVal tailStmts : List Stmt} {vSlotExpr vRawVal vValExpr spliceExpr : Expr}
    (hRaw : HasRawStorageField fields rawField)
    (hValid : Denote.packedBitsValid pb = true)
    (hSplice : checkPackedSpliceExpr pb ty offsetZeroSimplified curTmp vValExpr spliceExpr = true)
    (hPres : exprPreservedAcrossStmts preSlot vValExpr = true)
    (hClean : matchCleanedExpr ty rhs vRawVal vValExpr = true)
    (hSlot : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      slotSol preSlot [vSlotExpr])
    (hVal : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      rhs preVal [vRawVal])
    (hTail :
      (tailStmts = [.letVar slotTmp vSlotExpr,
                    .letVar curTmp (.storageArrayElement rawField (.localVar slotTmp)),
                    .setStorageArrayElement rawField (.localVar slotTmp) spliceExpr] ∧
        curTmp ≠ slotTmp ∧
        lmapIn.disjointTarget slotTmp = true ∧ lmapIn.disjointTarget curTmp = true ∧
        exprIndependentOfBinding slotTmp vValExpr = true ∧
        exprIndependentOfBinding curTmp vValExpr = true) ∨
      (tailStmts = [.letVar curTmp (.storageArrayElement rawField vSlotExpr),
                    .setStorageArrayElement rawField vSlotExpr spliceExpr] ∧
        lmapIn.disjointTarget curTmp = true ∧
        exprIndependentOfBinding curTmp vSlotExpr = true ∧
        exprIndependentOfBinding curTmp vValExpr = true)) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.storageWrite slotSol (some pb) ty rhs] ((preVal ++ preSlot) ++ tailStmts) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton]
  have h1 := hVal.toOne sState dState hUnchk hRef
  cases hEvalV : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | rev bytes cp =>
      rw [hEvalV] at h1
      rw [evalStmt_storageWrite, hEvalV, List.append_assoc]
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalV] at h1; exact False.elim h1
  | ok valW sSt1 =>
      rw [hEvalV] at h1
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecV, hRef1, hVerV1⟩
      have h2 := hSlot.toOne sSt1 dSt1 (hUn1.trans hUnchk) hRef1
      cases hEvalS : (evalExpr fuel c oracle assumed sSt1 slotSol).toOne with
      | rev bytes cp =>
          rw [hEvalS] at h2
          rw [evalStmt_storageWrite, hEvalV]; dsimp only; rw [hEvalS]
          rw [hAddr1] at h2
          rw [List.append_assoc, execStmtList_append_continue _ hExecV]
          exact ⟨⟨execStmtList_append_revertWithData _ h2.1, h2.2⟩, trivial,
            fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      | outOfFuel => rw [hEvalS] at h2; exact False.elim h2
      | ok slotW sSt2 =>
          rw [hEvalS] at h2
          rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hExecS, hRef2, hVerS2⟩
          have hVerVal2 : Denote.evalExpr oracle fields dSt2 vValExpr = some (ty.clean valW).val := by
            rw [exprPreservedAcrossStmts_sound hPres hExecS hRef1.txEnv_aligned
              (hTx2 ▸ hRef2.txEnv_aligned)]
            exact matchCleanedExpr_sound hClean hEvalV hVerV1
          have hSpliceEvalGen : ∀ (dB : DenoteState),
              Denote.evalExpr oracle fields dB (.localVar curTmp) = some (sSt2.exec.sload slotW).val →
              Denote.evalExpr oracle fields dB vValExpr = some (ty.clean valW).val →
              Denote.evalExpr oracle fields dB spliceExpr =
                some (packedWriteWord (sSt2.exec.sload slotW) (ty.clean valW) (some pb)).val := by
            intro dB hCurB hValB
            unfold checkPackedSpliceExpr at hSplice
            rcases Bool.or_eq_true_iff.mp hSplice with hSplice | hPre
            · cases offsetZeroSimplified with
              | true =>
                  simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hSplice
                  rw [exprEq_eq spliceExpr hSplice.2]
                  exact packedWriteExprOffsetZero_eq_packedWriteWord oracle fields dB hValid
                    hSplice.1 hCurB hValB
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hSplice
                  rw [exprEq_eq spliceExpr hSplice]
                  exact (packedWriteExpr_eq_packedWriteWord oracle fields dB hValid hCurB hValB).1
            · simp only [Bool.and_eq_true] at hPre
              rw [exprEq_eq spliceExpr hPre.2]
              exact packedWritePrecleanedExpr_eq_packedWriteWord oracle fields dB hValid
                (cleanFitsWidth_sound hPre.1 valW) hCurB hValB
          rcases hTail with ⟨rfl, hNe, hDisjS, hDisjC, hIndS, hIndC⟩ | ⟨rfl, hDisjC, hIndSlot, hIndVal⟩
          · -- 3-statement packed write
            let curWord := sSt2.exec.sload slotW
            let updatedWord := packedWriteWord curWord (ty.clean valW) (some pb)
            have hSol : evalStmt fuel c oracle assumed innerBody sState (.storageWrite slotSol (some pb) ty rhs) =
                .cont { sSt2 with exec := sSt2.exec.sstore slotW updatedWord } := by
              rw [evalStmt_storageWrite, hEvalV]; dsimp only; rw [hEvalS]
            let dStA : DenoteState := { dSt2 with bindings := Denote.bindValue dSt2.bindings slotTmp slotW.val }
            have hRefA := bindTemp_preserves_refines hRef2 slotW.val (LocalBindings.disjointTarget_sound hDisjS)
            have hExec1 : Denote.execStmt oracle fields dSt2 (.letVar slotTmp vSlotExpr) = .continue dStA := by
              unfold Denote.execStmt; rw [hVerS2]
            have hSlotLocalA : Denote.evalExpr oracle fields dStA (.localVar slotTmp) = some slotW.val := by
              simp [Denote.evalExpr, dStA, Proofs.ModularCalls.lookupValue_bindValue_same]
            have hReadA := rawStorageRead_refines hRefA hRaw hSlotLocalA
            let dStB : DenoteState := { dStA with bindings := Denote.bindValue dStA.bindings curTmp curWord.val }
            have hRefB := bindTemp_preserves_refines hRefA curWord.val (LocalBindings.disjointTarget_sound hDisjC)
            have hExec2 : Denote.execStmt oracle fields dStA
                (.letVar curTmp (.storageArrayElement rawField (.localVar slotTmp))) = .continue dStB := by
              unfold Denote.execStmt; rw [hReadA]
            have hSlotLocalB : Denote.evalExpr oracle fields dStB (.localVar slotTmp) = some slotW.val := by
              simp [Denote.evalExpr, dStB, dStA,
                Proofs.ModularCalls.lookupValue_bindValue_other _ _ (Ne.symm hNe),
                Proofs.ModularCalls.lookupValue_bindValue_same]
            have hCurLocalB : Denote.evalExpr oracle fields dStB (.localVar curTmp) = some curWord.val := by
              simp [Denote.evalExpr, dStB, Proofs.ModularCalls.lookupValue_bindValue_same]
            have hValB : Denote.evalExpr oracle fields dStB vValExpr = some (ty.clean valW).val := by
              rw [evalExpr_bindValue_of_indep oracle fields dStA curTmp curWord.val vValExpr hIndC,
                  evalExpr_bindValue_of_indep oracle fields dSt2 slotTmp slotW.val vValExpr hIndS]
              exact hVerVal2
            have hSpliceB := hSpliceEvalGen dStB hCurLocalB hValB
            rcases rawStorageWrite_preserves_refines hRefB hRaw hSlotLocalB hSpliceB with ⟨dStEnd, hExec3, hRefEnd⟩
            rw [hSol]
            refine ⟨⟨dStEnd, ?_, hRefEnd⟩, ⟨hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1⟩,
              fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
            rw [execStmtList_append_continue _ ((execStmtList_append_continue _ hExecV).trans hExecS),
                Proofs.ControlFlow.execStmtList_cons, hExec1]
            dsimp only
            rw [Proofs.ControlFlow.execStmtList_cons, hExec2]
            dsimp only
            rw [Proofs.ControlFlow.execStmtList_singleton, hExec3]
          · -- 2-statement direct packed write
            let dB : DenoteState :=
              { dSt2 with bindings := Denote.bindValue dSt2.bindings curTmp (sSt2.exec.sload slotW).val }
            have hCurB : Denote.evalExpr oracle fields dB (.localVar curTmp) = some (sSt2.exec.sload slotW).val := by
              simp [Denote.evalExpr, dB, Proofs.ModularCalls.lookupValue_bindValue_same]
            have hValB : Denote.evalExpr oracle fields dB vValExpr = some (ty.clean valW).val := by
              rw [evalExpr_bindValue_of_indep oracle fields dSt2 curTmp (sSt2.exec.sload slotW).val vValExpr hIndVal]
              exact hVerVal2
            rcases storageWrite_packed_direct_refines innerBody hRaw hEvalV hEvalS hRef2 hVerS2 hIndSlot
                (LocalBindings.disjointTarget_sound hDisjC) (hSpliceEvalGen dB hCurB hValB) with
              ⟨hSol, ⟨dStEnd, hExecDirect, hRefEnd⟩, _⟩
            rw [hSol]
            refine ⟨⟨dStEnd, ?_, hRefEnd⟩, ⟨hAddr2.trans hAddr1, hTx2.trans hTx1, hUn2.trans hUn1⟩,
              fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
            exact (execStmtList_append_continue _ ((execStmtList_append_continue _ hExecV).trans hExecS)).trans hExecDirect

theorem verifyStmt_ifStmt_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn lmapThen lmapElse : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {thenBr elseBr : List SolStmt}
    {vCondPre vThen vElse : List Stmt} {vCondExpr : Expr}
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr])
    (hThen : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapThen.toLocalMap fuel initialWorld thenBr vThen)
    (hElse : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapElse.toLocalMap fuel initialWorld elseBr vElse) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (lmapThen.inter lmapElse).toLocalMap fuel initialWorld
      [.ifStmt cond thenBr elseBr] (vCondPre ++ [.ite vCondExpr vThen vElse]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_ifStmt]
  have h1 := hCond.toOne sState dState hUnchk hRef
  cases hEvalC : (evalExpr fuel c oracle assumed sState cond).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecC, hRef1, hVerC⟩
      rw [execStmtList_append_continue _ hExecC, Proofs.ControlFlow.execStmtList_singleton]
      by_cases hnz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hnz
        rw [if_pos hnz]
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr vThen vElse) =
            Denote.execStmtList oracle fields dSt1 vThen := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only; rw [if_pos hBne]
        rw [hIte]
        rcases hThen sSt1 dSt1 (hUn1.trans hUnchk) hRef1 with ⟨hOutT, hMetaT, hNoRetT, hRetOkT⟩
        rw [hAddr1] at hOutT
        refine ⟨solOutcomeRefinesStmtOutcome_weaken_localMap (LocalBindings.inter_submap_left lmapThen lmapElse) hOutT,
          ?_, ?_, ?_⟩
        · cases hRun : evalStmtList fuel c oracle assumed innerBody sSt1 thenBr with
          | cont st2 => rw [hRun] at hMetaT; exact ⟨hMetaT.1.trans hAddr1, hMetaT.2.1.trans hTx1, hMetaT.2.2.trans hUn1⟩
          | ret _ st2 => rw [hRun] at hMetaT; exact ⟨hMetaT.1.trans hAddr1, hMetaT.2.1.trans hTx1, hMetaT.2.2.trans hUn1⟩
          | rev _ _ => trivial
          | outOfFuel => trivial
        · intro hNR hNRI
          simp only [stmtListHasReturn, stmtHasReturn, Bool.or_false, Bool.or_eq_false_iff] at hNR
          exact hNoRetT hNR.1 hNRI
        · intro retTys hRO hROI
          simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true] at hRO
          exact hRetOkT retTys hRO.1 hROI
      · have hz : wC.val = 0 := Classical.not_not.mp hnz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        rw [if_neg hnz]
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr vThen vElse) =
            Denote.execStmtList oracle fields dSt1 vElse := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only; rw [if_neg hNotBne]
        rw [hIte]
        rcases hElse sSt1 dSt1 (hUn1.trans hUnchk) hRef1 with ⟨hOutE, hMetaE, hNoRetE, hRetOkE⟩
        rw [hAddr1] at hOutE
        refine ⟨solOutcomeRefinesStmtOutcome_weaken_localMap (LocalBindings.inter_submap_right lmapThen lmapElse) hOutE,
          ?_, ?_, ?_⟩
        · cases hRun : evalStmtList fuel c oracle assumed innerBody sSt1 elseBr with
          | cont st2 => rw [hRun] at hMetaE; exact ⟨hMetaE.1.trans hAddr1, hMetaE.2.1.trans hTx1, hMetaE.2.2.trans hUn1⟩
          | ret _ st2 => rw [hRun] at hMetaE; exact ⟨hMetaE.1.trans hAddr1, hMetaE.2.1.trans hTx1, hMetaE.2.2.trans hUn1⟩
          | rev _ _ => trivial
          | outOfFuel => trivial
        · intro hNR hNRI
          simp only [stmtListHasReturn, stmtHasReturn, Bool.or_false, Bool.or_eq_false_iff] at hNR
          exact hNoRetE hNR.2 hNRI
        · intro retTys hRO hROI
          simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true] at hRO
          exact hRetOkE retTys hRO.2 hROI

/-- `require(cond)` (no message) against the model's `if cond {} else revert(0, 0)`. -/
theorem verifyStmt_reqEmptyIte_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {vCondPre : List Stmt} {vCondExpr : Expr}
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqEmpty cond] (vCondPre ++ [.ite vCondExpr [] [.revertEmpty]]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_reqEmpty]
  have h1 := hCond.toOne sState dState hUnchk hRef
  cases hEvalC : (evalExpr fuel c oracle assumed sState cond).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecC, hRef1, hVerC⟩
      rw [execStmtList_append_continue _ hExecC, Proofs.ControlFlow.execStmtList_singleton]
      unfold Denote.execStmt
      rw [hVerC]
      dsimp only
      by_cases hnz : wC.val ≠ 0
      · rw [if_pos (bne_iff_ne.mpr hnz), Proofs.ControlFlow.execStmtList_nil]
        try rw [if_pos hnz]
        exact ⟨⟨dSt1, rfl, hRef1⟩, ⟨hAddr1, hTx1, hUn1⟩,
          fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      · have hz : wC.val = 0 := Classical.not_not.mp hnz
        have hb : (wC.val != 0) = false := by simp [hz]
        have hRe : Denote.execStmt oracle fields dSt1 .revertEmpty = .revertWithData [] := by
          unfold Denote.execStmt; rfl
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Proofs.ControlFlow.execStmtList_singleton, hRe]
        try rw [if_neg hnz]
        have hSnap := hRef1.checkpointMatches; rw [hAddr1] at hSnap
        exact ⟨⟨rfl, hSnap⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

/-- `revert()` against the model's `revert(0, 0)`. -/
theorem verifyStmt_revertEmpty_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {w : Word} (hw : w.val = 0) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqEmpty (.lit w .bool)] [.revertEmpty] := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt_reqEmpty]
  have hLit : (evalExpr fuel c oracle assumed sState (.lit w .bool)).toOne =
      .ok (SolType.bool.clean w) sState := by
    simp [ExprOutcome.toOne]
  rw [hLit]
  have hClean : (SolType.bool.clean w).val = 0 := by simp [SolType.clean, hw]
  dsimp only
  rw [if_neg (by simp [hClean]), Proofs.ControlFlow.execStmtList_singleton]
  unfold Denote.execStmt
  exact ⟨⟨rfl, hRef.checkpointMatches⟩, trivial, fun _ _ _ _ h => (by cases h),
    fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_reqString_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {msg : String} {vCondPre : List Stmt} {vCondExpr : Expr}
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqString cond msg] (vCondPre ++ [.require vCondExpr msg]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_reqString]
  have h1 := hCond.toOne sState dState hUnchk hRef
  cases hEvalC : (evalExpr fuel c oracle assumed sState cond).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecC, hRef1, hVerC⟩
      rw [execStmtList_append_continue _ hExecC, Proofs.ControlFlow.execStmtList_singleton]
      by_cases hnz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hnz
        rw [if_pos hnz]
        have hReq : Denote.execStmt oracle fields dSt1 (.require vCondExpr msg) = .continue dSt1 := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only; rw [if_pos hBne]
        rw [hReq]
        exact ⟨⟨dSt1, rfl, hRef1⟩, ⟨hAddr1, hTx1, hUn1⟩,
          fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      · have hz : wC.val = 0 := Classical.not_not.mp hnz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        rw [if_neg hnz]
        have hReq : Denote.execStmt oracle fields dSt1 (.require vCondExpr msg) =
            .revertWithData (Denote.errorStringBytes msg) := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only; rw [if_neg hNotBne]
        rw [hReq]
        have hSnap := hRef1.checkpointMatches; rw [hAddr1] at hSnap
        exact ⟨⟨rfl, hSnap⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

/-- Error arguments with an empty Verity prelude cannot revert on the `SolAST` side
    and end in a state that still refines the Verity state they started from. -/
theorem exprListSound_nil_pre_ok
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {args : List SolExpr} {vArgExprs : List Expr}
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmap fuel initialWorld
      args [] vArgExprs)
    {sSt : SolState} {dSt : DenoteState} (hUn : sSt.inUnchecked = inUnchecked)
    (hRef : SolStateRefinesDenote lmap errs sSt dSt initialWorld) :
    ∃ argWords sSt2, evalExprList fuel c oracle assumed sSt args = .ok argWords sSt2 ∧
      sSt2.exec.contractAddress = sSt.exec.contractAddress ∧ sSt2.txEnv = sSt.txEnv ∧
      sSt2.inUnchecked = sSt.inUnchecked ∧
      SolStateRefinesDenote lmap errs sSt2 dSt initialWorld ∧
      Denote.evalExprList oracle fields dSt vArgExprs = some (argWords.map (·.val)) := by
  have h2 := hArgs sSt dSt hUn hRef
  cases hEvalA : evalExprList fuel c oracle assumed sSt args with
  | ok argWords sSt2 =>
      rw [hEvalA] at h2
      rcases h2 with ⟨hAddr2, hTx2, hUn2, dSt2, hExecNil, hRef2, hEvalArgs⟩
      simp only [Proofs.ControlFlow.execStmtList_nil, StmtOutcome.continue.injEq] at hExecNil
      subst hExecNil
      exact ⟨argWords, sSt2, rfl, hAddr2, hTx2, hUn2, hRef2, hEvalArgs⟩
  | rev bytes cp =>
      rw [hEvalA] at h2; simp only [Proofs.ControlFlow.execStmtList_nil] at h2; cases h2.1
  | outOfFuel => rw [hEvalA] at h2; exact False.elim h2

/-- Final step of `require(cond, Err(args))` after `cond` and the arguments: continue on
    a nonzero condition, revert with the custom-error payload on zero. -/
theorem reqError_final_sound
    {c : SolContract} {oracle : DenoteOracle} {lmap : LocalMap}
    {initialWorld : Verity.ContractState} {errName : String} {args : List SolExpr}
    {argWords : List Word} {sState sSt2 : SolState} {dSt : DenoteState} {w : Word}
    (hValidErr : validCustomErrorBool c.errors errName args.length = true)
    (hTab : errorTableAgreesAt c.errors errs errName = true)
    (hLen : argWords.length = args.length)
    (hAddr : sSt2.exec.contractAddress = sState.exec.contractAddress)
    (hTx : sSt2.txEnv = sState.txEnv) (hUn : sSt2.inUnchecked = sState.inUnchecked)
    (hRef : SolStateRefinesDenote lmap errs sSt2 dSt initialWorld) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress lmap errs initialWorld
      (if w.val ≠ 0 then .cont sSt2 else
        .rev ((Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD [])
          sSt2.exec.checkpoint)
      (if w.val ≠ 0 then .continue dSt else
        match Denote.customErrorBytes oracle dSt.errors errName (argWords.map (·.val)) with
        | some bytes => .revertWithData bytes
        | none => .revert) ∧
    SolOutcomePreservesMeta sState
      (if w.val ≠ 0 then .cont sSt2 else
        .rev ((Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD [])
          sSt2.exec.checkpoint) ∧
    (∀ vals st1, (if w.val ≠ 0 then SolOutcome.cont sSt2 else
        .rev ((Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD [])
          sSt2.exec.checkpoint) ≠ .ret vals st1) := by
  by_cases hNz : w.val ≠ 0
  · simp only [if_pos hNz]
    exact ⟨⟨dSt, rfl, hRef⟩, ⟨hAddr, hTx, hUn⟩, fun _ _ h => (by cases h)⟩
  · simp only [if_neg hNz]
    rcases customErrorBytes_isSome_of_valid (vals := argWords.map (·.val))
        (validCustomErrorBool_sound hValidErr) oracle
        (by rw [List.length_map]; exact hLen) with ⟨bytes, hBytes⟩
    rw [← hRef.errors_eq, ← customErrorBytes_of_agreesAt oracle _ hTab, hBytes]
    have hSnap := hRef.checkpointMatches
    rw [hAddr] at hSnap
    exact ⟨⟨rfl, hSnap⟩, trivial, fun _ _ h => (by cases h)⟩

/-- Shared soundness of both certified `require(cond, Err(args))` shapes: `SolAST`
    evaluates `cond`, then the arguments (eagerly, as `solc 0.8.35` does), then tests;
    the Verity side runs `vCondPre` and a last statement `vLast` that continues on a
    nonzero condition and reverts with the custom-error payload otherwise. The
    arguments must have an empty Verity prelude: they cannot revert or change state,
    so the lazily evaluating Verity statement agrees with the eager source. -/
theorem verifyStmt_reqError_of_last_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Expr} {vArgExprs : List Expr} {vLast : Stmt}
    (hValidErr : validCustomErrorBool c.errors errName args.length = true)
    (hTab : errorTableAgreesAt c.errors errs errName = true)
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr])
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args [] vArgExprs)
    (hLast : ∀ (dSt : DenoteState) (w : Word) (vals : List Nat),
      Denote.evalExpr oracle fields dSt vCondExpr = some w.val →
      Denote.evalExprList oracle fields dSt vArgExprs = some vals →
      Denote.execStmt oracle fields dSt vLast =
        if w.val ≠ 0 then .continue dSt else
          match Denote.customErrorBytes oracle dSt.errors errName vals with
          | some bytes => .revertWithData bytes
          | none => .revert) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqError cond errName args] (vCondPre ++ [vLast]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_reqError]
  have h1 := hCond.toOne sState dState hUnchk hRef
  cases hEvalC : (evalExpr fuel c oracle assumed sState cond).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecC, hRef1, hVerC⟩
      rcases exprListSound_nil_pre_ok hArgs (hUn1.trans hUnchk) hRef1 with
        ⟨argWords, sSt2, hEvalA, hAddr2, hTx2, hUn2, hRef2, hEvalArgs⟩
      rw [execStmtList_append_continue _ hExecC, Proofs.ControlFlow.execStmtList_singleton,
        hEvalA]
      dsimp only
      rw [hLast dSt1 wC _ hVerC hEvalArgs]
      obtain ⟨hO, hM, hNoRet⟩ := reqError_final_sound (oracle := oracle) (w := wC) hValidErr hTab
        (evalExprList_ok_length hEvalA) (hAddr2.trans hAddr1) (hTx2.trans hTx1)
        (hUn2.trans hUn1) hRef2
      exact ⟨hO, hM, fun _ _ => hNoRet, fun _ _ _ vals st1 h => absurd h (hNoRet vals st1)⟩

/-- `require(cond, Err(args))` certified against a Verity `if`
    (`vCondPre ++ [.ite vCondExpr [] [.revertError errName vArgExprs]]`), pure arguments. -/
theorem verifyStmt_reqErrorIte_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Expr} {vArgExprs : List Expr}
    (hValidErr : validCustomErrorBool c.errors errName args.length = true)
    (hTab : errorTableAgreesAt c.errors errs errName = true)
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr])
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args [] vArgExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqError cond errName args]
      (vCondPre ++ [.ite vCondExpr [] [.revertError errName vArgExprs]]) := by
  refine verifyStmt_reqError_of_last_sound hValidErr hTab hCond hArgs ?_
  intro dSt w vals hC hA
  unfold Denote.execStmt
  rw [hC]
  dsimp only
  by_cases hNz : w.val ≠ 0
  · rw [if_pos (bne_iff_ne.mpr hNz), if_pos hNz, Proofs.ControlFlow.execStmtList_nil]
  · have hz : w.val = 0 := Classical.not_not.mp hNz
    rw [if_neg (by simp [hz]), if_neg hNz, Proofs.ControlFlow.execStmtList_singleton]
    unfold Denote.execStmt
    rw [hA]
    rfl

/-- `require(cond, Err(args))` certified against Verity's `Stmt.requireError`, pure
    arguments (Verity evaluates them lazily, `solc` eagerly). -/
theorem verifyStmt_reqErrorDirect_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Expr} {vArgExprs : List Expr}
    (hValidErr : validCustomErrorBool c.errors errName args.length = true)
    (hTab : errorTableAgreesAt c.errors errs errName = true)
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr])
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args [] vArgExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.reqError cond errName args] (vCondPre ++ [.requireError vCondExpr errName vArgExprs]) := by
  refine verifyStmt_reqError_of_last_sound hValidErr hTab hCond hArgs ?_
  intro dSt w vals hC hA
  unfold Denote.execStmt
  rw [hC]
  dsimp only
  by_cases hNz : w.val ≠ 0
  · rw [if_pos (bne_iff_ne.mpr hNz), if_pos hNz]
  · have hz : w.val = 0 := Classical.not_not.mp hNz
    rw [if_neg (by simp [hz]), if_neg hNz, hA]
    rfl

theorem verifyStmt_revertError_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {errName : String} {args : List SolExpr} {vArgsPre : List Stmt} {vArgExprs : List Expr}
    (hValidErr : validCustomErrorBool c.errors errName args.length = true)
    (hTab : errorTableAgreesAt c.errors errs errName = true)
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args vArgsPre vArgExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.revertError errName args] (vArgsPre ++ [.revertError errName vArgExprs]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_revertError]
  have h1 := hArgs sState dState hUnchk hRef
  cases hEvalA : evalExprList fuel c oracle assumed sState args with
  | rev bytes cp =>
      rw [hEvalA] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalA] at h1; exact False.elim h1
  | ok argWords sSt1 =>
      rw [hEvalA] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, _, _, dSt1, hExecA, hRef1, hEvalArgs⟩
      rcases customErrorBytes_isSome_of_valid (vals := argWords.map (·.val))
          (validCustomErrorBool_sound hValidErr) oracle
          (by rw [List.length_map]; exact evalExprList_ok_length hEvalA) with ⟨bytes, hBytes⟩
      have hBytesD := hRef1.errors_eq ▸ (customErrorBytes_of_agreesAt oracle _ hTab) ▸ hBytes
      have hRev : Denote.execStmt oracle fields dSt1 (.revertError errName vArgExprs) = .revertWithData bytes := by
        unfold Denote.execStmt; rw [hEvalArgs]; dsimp only; rw [hBytesD]
      rw [execStmtList_append_continue _ hExecA, Proofs.ControlFlow.execStmtList_singleton, hRev]
      have hSnap := hRef1.checkpointMatches; rw [hAddr1] at hSnap
      refine ⟨?_, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      dsimp only [SolOutcomeRefinesStmtOutcome]
      rw [hBytes]
      exact ⟨rfl, hSnap⟩

theorem verifyStmt_assertStmt_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {vCondPre : List Stmt} {vCondExpr : Expr}
    (hCond : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      cond vCondPre [vCondExpr]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.assertStmt cond] (vCondPre ++ [.ite vCondExpr [] [.panicCode (.literal 0x01)]]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_assertStmt]
  have h1 := hCond.toOne sState dState hUnchk hRef
  cases hEvalC : (evalExpr fuel c oracle assumed sState cond).toOne with
  | rev bytes cp =>
      rw [hEvalC] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalC] at h1; exact False.elim h1
  | ok wC sSt1 =>
      rw [hEvalC] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecC, hRef1, hVerC⟩
      rw [execStmtList_append_continue _ hExecC, Proofs.ControlFlow.execStmtList_singleton]
      by_cases hnz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hnz
        rw [if_pos hnz]
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr [] [.panicCode (.literal 0x01)]) =
            .continue dSt1 := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only; rw [if_pos hBne, Proofs.ControlFlow.execStmtList_nil]
        rw [hIte]
        exact ⟨⟨dSt1, rfl, hRef1⟩, ⟨hAddr1, hTx1, hUn1⟩,
          fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      · have hz : wC.val = 0 := Classical.not_not.mp hnz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        rw [if_neg hnz]
        have hNorm1 : Denote.wordNormalize 0x01 = 0x01 :=
          wordNormalize_eq_of_lt (Nat.one_lt_two_pow (by decide))
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr [] [.panicCode (.literal 0x01)]) =
            .revertWithData (Denote.panicBytes 0x01) := by
          unfold Denote.execStmt; rw [hVerC]; dsimp only
          rw [if_neg hNotBne, Proofs.ControlFlow.execStmtList_singleton]
          unfold Denote.execStmt Denote.evalExpr; rw [hNorm1]
        rw [hIte]
        have hSnap := hRef1.checkpointMatches; rw [hAddr1] at hSnap
        exact ⟨⟨rfl, hSnap⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_emitEvent_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {eventName : String} {args : List SolExpr} {vArgsPre : List Stmt} {vArgExprs : List Expr}
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args vArgsPre vArgExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.emitEvent eventName args] (vArgsPre ++ [.emit eventName vArgExprs]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_emitEvent]
  have h1 := hArgs sState dState hUnchk hRef
  cases hEvalA : evalExprList fuel c oracle assumed sState args with
  | rev bytes cp =>
      rw [hEvalA] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalA] at h1; exact False.elim h1
  | ok argWords sSt1 =>
      rw [hEvalA] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecA, hRef1, hEvalArgs⟩
      let ev : Verity.Event :=
        { name := eventName, args := Denote.valuesAsEventArgs (argWords.map (·.val)), indexedArgs := [] }
      have hEmit : Denote.execStmt oracle fields dSt1 (.emit eventName vArgExprs) =
          .continue { dSt1 with world := { dSt1.world with events := dSt1.world.events ++ [ev] } } := by
        unfold Denote.execStmt; rw [hEvalArgs]
      let nameHash := Word.ofNatModulo (Denote.oracleBytesHash oracle eventName.toUTF8.data.toList)
      refine ⟨⟨_, (execStmtList_append_continue _ hExecA).trans (by rw [Proofs.ControlFlow.execStmtList_singleton, hEmit]),
          emitLog_preserves_refines hRef1 argWords nameHash ev⟩,
        ⟨(emitLog_contractAddress sSt1.exec argWords nameHash).trans hAddr1, hTx1, hUn1⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩

theorem verifyStmt_exprStmt_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vStmts : List Stmt} {vExprs : List Expr}
    (hExpr : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      e vStmts vExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld [.exprStmt e] vStmts := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_exprStmt]
  have h1 := hExpr sState dState hUnchk hRef
  cases hEval : evalExpr fuel c oracle assumed sState e with
  | ok vals sSt1 =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExec1, hRef1, _⟩
      exact ⟨⟨dSt1, hExec1, hRef1⟩, ⟨hAddr1, hTx1, hUn1⟩,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨h1, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1

theorem verifyStmt_returnEmptyStop_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmap lmap fuel initialWorld [.returnStmts []] [.stop] := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts, evalExprList_nil, Proofs.ControlFlow.execStmtList_singleton]
  have hStop : Denote.execStmt oracle fields dState .stop = .stop { dState with observedStop := true } := rfl
  rw [hStop]
  refine ⟨⟨{ dState with observedStop := true }, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, hRef.worldMatches,
      hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩,
    ⟨rfl, rfl, rfl⟩, fun hNR => by simp [stmtListHasReturn, stmtHasReturn] at hNR, ?_⟩
  intro retTys hRO _ vals st1 hEq
  simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, List.length_nil] at hRO
  injection hEq with hV _; subst hV
  have hNil : retTys = [] := List.eq_nil_of_length_eq_zero hRO.1.symm
  subst hNil; exact ⟨rfl, rfl⟩

theorem verifyStmt_returnEmptyValues_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmap : LocalMap) (fuel : Nat) (initialWorld : Verity.ContractState) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmap lmap fuel initialWorld [.returnStmts []] [.returnValues []] := by
  intro sState dState _ hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts, evalExprList_nil, Proofs.ControlFlow.execStmtList_singleton]
  have hRet : Denote.execStmt oracle fields dState (.returnValues []) =
      .stop { dState with observedReturnWords := some [], observedStop := false } := rfl
  rw [hRet]
  refine ⟨⟨{ dState with observedReturnWords := some [], observedStop := false },
      Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, hRef.worldMatches,
      hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩,
    ⟨rfl, rfl, rfl⟩, fun hNR => by simp [stmtListHasReturn, stmtHasReturn] at hNR, ?_⟩
  intro retTys hRO _ vals st1 hEq
  simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq, List.length_nil] at hRO
  injection hEq with hV _; subst hV
  have hNil : retTys = [] := List.eq_nil_of_length_eq_zero hRO.1.symm
  subst hNil; exact ⟨rfl, rfl⟩

theorem verifyStmt_returnSingle_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (hExpr : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      e vPre [vExpr]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.returnStmts [e]] (vPre ++ [.return vExpr]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts, evalExprList_cons]
  have h1 := hExpr.toOne sState dState hUnchk hRef
  cases hEval : (evalExpr fuel c oracle assumed sState e).toOne with
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1
  | ok w sSt1 =>
      rw [hEval] at h1
      dsimp only
      rw [evalExprList_nil]
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecPre, hRef1, hVerE⟩
      let dStEnd : DenoteState := { dSt1 with world := dSt1.world.writePhysicalMemoryValue 0 w.val }
      have hRet : Denote.execStmt oracle fields dSt1 (.return vExpr) = .return w.val dStEnd := by
        unfold Denote.execStmt; rw [hVerE]
      have hRefEnd := writeMemory_preserves_refines hRef1 0 w.val
      refine ⟨⟨dStEnd, Or.inl ⟨w, rfl, by
          rw [execStmtList_append_continue _ hExecPre, Proofs.ControlFlow.execStmtList_singleton, hRet]⟩,
          hRefEnd.worldMatches, hRefEnd.txEnv_aligned⟩,
        ⟨hAddr1, hTx1, hUn1⟩, fun hNR => by simp [stmtListHasReturn, stmtHasReturn] at hNR, ?_⟩
      intro retTys hRO _ vals st1 hEq
      simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq, List.length_singleton] at hRO
      injection hEq with hV _; subst hV
      rcases retTys with _ | ⟨ty, _ | _⟩ <;> try cases hRO.1
      simp only [List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true] at hRO
      exact ⟨rfl, by simp [solExprAlwaysCleanFor_sound hRO.2 hEval]⟩

theorem verifyStmt_returnMultiValues_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {es : List SolExpr} {vPre : List Stmt} {vExprs : List Expr}
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      es vPre vExprs) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.returnStmts es] (vPre ++ [.returnValues vExprs]) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts]
  have h1 := hArgs sState dState hUnchk hRef
  cases hEval : evalExprList fuel c oracle assumed sState es with
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEval] at h1; exact False.elim h1
  | ok retWords sSt1 =>
      rw [hEval] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecPre, hRef1, hEvalExprs⟩
      have hNormWords : (retWords.map (·.val)).map Denote.wordNormalize = retWords.map (·.val) := by
        clear hEval hEvalExprs
        induction retWords with
        | nil => rfl
        | cons w ws ih => simp only [List.map_cons, List.cons.injEq]; exact ⟨wordNormalize_eq_of_lt w.isLt, ih⟩
      let dStEnd : DenoteState :=
        { dSt1 with observedReturnWords := some (retWords.map (·.val)), observedStop := false }
      have hRet : Denote.execStmt oracle fields dSt1 (.returnValues vExprs) = .stop dStEnd := by
        unfold Denote.execStmt; rw [hEvalExprs]; dsimp only; rw [hNormWords]
      refine ⟨⟨dStEnd, Or.inr ⟨by
          rw [execStmtList_append_continue _ hExecPre, Proofs.ControlFlow.execStmtList_singleton, hRet],
          Or.inr ⟨rfl, rfl⟩⟩, hRef1.worldMatches,
          hRef1.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩,
        ⟨hAddr1, hTx1, hUn1⟩, fun hNR => by simp [stmtListHasReturn, stmtHasReturn] at hNR, ?_⟩
      intro retTys hRO _ vals st1 hEq
      simp only [stmtListReturnArityAndCleanOk, stmtReturnArityAndCleanOk, Bool.and_true, Bool.and_eq_true,
        beq_iff_eq] at hRO
      injection hEq with hV _; subst hV
      exact evalExprList_clean_zipWith hRO.1 hRO.2 hEval

theorem verifyStmt_returnSingleValues_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExpr : Expr}
    (hExpr : ExprCoreSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      e vPre [vExpr]) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapIn.toLocalMap fuel initialWorld
      [.returnStmts [e]] (vPre ++ [.returnValues [vExpr]]) := by
  have hList : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      [e] vPre [vExpr] := by
    have hC := exprListSound_cons (by rfl) hExpr
      (exprListSound_nil fields c oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld)
    simpa only [List.append_nil] using hC
  exact verifyStmt_returnMultiValues_sound hList

theorem verifyStmt_modifierWrap_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmapIn lmapMid1 lmapMid2 lmapOut : LocalMap}
    {fuel' : Nat} {initialWorld : Verity.ContractState}
    {modPrefix innerBody modSuffix : List SolStmt} {vPrefix vInner vSuffix : List Stmt}
    (hNoPhPre : stmtListHasPlaceholder modPrefix = false)
    (hNoPhSuf : stmtListHasPlaceholder modSuffix = false)
    (hPre : StmtSliceSound fields c errs oracle assumed inUnchecked none
      lmapIn lmapMid1 (fuel' + 1) initialWorld modPrefix vPrefix)
    (hIn : StmtSliceSound fields c errs oracle assumed inUnchecked none
      lmapMid1 lmapMid2 fuel' initialWorld innerBody vInner)
    (hSuf : StmtSliceSound fields c errs oracle assumed inUnchecked none
      lmapMid2 lmapOut (fuel' + 1) initialWorld modSuffix vSuffix) :
    StmtSliceSound fields c errs oracle assumed inUnchecked (some innerBody)
      lmapIn lmapOut (fuel' + 1) initialWorld
      (modPrefix ++ [.placeholder] ++ modSuffix) (vPrefix ++ vInner ++ vSuffix) := by
  intro sState dState hUnchk hRef
  rw [List.append_assoc, List.append_assoc, Proofs.ControlFlow.evalStmtList_append, Proofs.ControlFlow.execStmtList_append]
  rw [evalStmtList_innerBody_irrelevant (fuel' + 1) c oracle assumed (some innerBody) none sState modPrefix hNoPhPre]
  rcases hPre sState dState hUnchk hRef with ⟨hOut1, hMeta1, hNoRet1, hRetOk1⟩
  cases hRun1 : evalStmtList (fuel' + 1) c oracle assumed none sState modPrefix with
  | rev bytes cp =>
      rw [hRun1] at hOut1
      rw [hOut1.1]
      exact ⟨⟨rfl, hOut1.2⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hRun1] at hOut1; exact False.elim hOut1
  | ret vals sMid1 =>
      rw [hRun1] at hOut1 hMeta1
      rcases hOut1 with ⟨dMid, hTerm, hWorld, hTx⟩
      refine ⟨⟨dMid, ?_, hWorld, hTx⟩, hMeta1, ?_, ?_⟩
      · rcases hTerm with ⟨w, hV, hExec⟩ | ⟨hExec, hStop⟩
        · rw [hExec]; exact Or.inl ⟨w, hV, rfl⟩
        · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
      · intro hNR _ v' st' hEq
        simp only [stmtListHasReturn_append, Bool.or_eq_false_iff] at hNR
        injection hEq with hv hst; subst hv; subst hst
        exact hNoRet1 hNR.1 trivial vals sMid1 hRun1
      · intro retTys hRO _ v' st' hEq
        simp only [stmtListReturnArityAndCleanOk_append, Bool.and_eq_true] at hRO
        injection hEq with hv hst; subst hv; subst hst
        exact hRetOk1 retTys hRO.1 trivial vals sMid1 hRun1
  | cont sMid1 =>
      rw [hRun1] at hOut1 hMeta1
      dsimp only
      rcases hOut1 with ⟨dMid1, hExec1, hRef1⟩
      rw [hExec1]
      dsimp only
      rw [Proofs.ControlFlow.evalStmtList_append, Proofs.ControlFlow.execStmtList_append]
      have hPh : evalStmtList (fuel' + 1) c oracle assumed (some innerBody) sMid1 [.placeholder] =
          evalStmtList fuel' c oracle assumed none sMid1 innerBody := by
        rw [evalStmtList_singleton, evalStmt]
      rw [hPh]
      rcases hIn sMid1 dMid1 (hMeta1.2.2.trans hUnchk) hRef1 with ⟨hOut2, hMeta2, hNoRet2, hRetOk2⟩
      cases hRun2 : evalStmtList fuel' c oracle assumed none sMid1 innerBody with
      | rev bytes cp =>
          rw [hRun2] at hOut2; dsimp only; rw [hOut2.1]; rw [hMeta1.1] at hOut2
          exact ⟨⟨rfl, hOut2.2⟩, trivial, fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
      | outOfFuel => rw [hRun2] at hOut2; exact False.elim hOut2
      | ret vals sMid2 =>
          rw [hRun2] at hOut2 hMeta2
          rcases hOut2 with ⟨dMid2, hTerm, hWorld, hTx⟩
          refine ⟨⟨dMid2, ?_, hWorld, hTx⟩,
            ⟨hMeta2.1.trans hMeta1.1, hMeta2.2.1.trans hMeta1.2.1, hMeta2.2.2.trans hMeta1.2.2⟩, ?_, ?_⟩
          · rcases hTerm with ⟨w, hV, hExec⟩ | ⟨hExec, hStop⟩
            · rw [hExec]; exact Or.inl ⟨w, hV, rfl⟩
            · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
          · intro _ hNRI v' st' hEq
            injection hEq with hv hst; subst hv; subst hst
            exact hNoRet2 hNRI trivial vals sMid2 hRun2
          · intro retTys _ hROI v' st' hEq
            injection hEq with hv hst; subst hv; subst hst
            exact hRetOk2 retTys hROI trivial vals sMid2 hRun2
      | cont sMid2 =>
          rw [hRun2] at hOut2 hMeta2
          dsimp only
          rcases hOut2 with ⟨dMid2, hExec2, hRef2⟩
          rw [hExec2]
          dsimp only
          rw [evalStmtList_innerBody_irrelevant (fuel' + 1) c oracle assumed (some innerBody) none sMid2 modSuffix hNoPhSuf]
          rcases hSuf sMid2 dMid2 ((hMeta2.2.2.trans hMeta1.2.2).trans hUnchk) hRef2 with
            ⟨hOut3, hMeta3, hNoRet3, hRetOk3⟩
          rw [hMeta2.1, hMeta1.1] at hOut3
          refine ⟨hOut3, ?_, ?_, ?_⟩
          · cases hRun3 : evalStmtList (fuel' + 1) c oracle assumed none sMid2 modSuffix with
            | cont sEnd =>
                rw [hRun3] at hMeta3
                exact ⟨(hMeta3.1.trans hMeta2.1).trans hMeta1.1,
                       (hMeta3.2.1.trans hMeta2.2.1).trans hMeta1.2.1,
                       (hMeta3.2.2.trans hMeta2.2.2).trans hMeta1.2.2⟩
            | ret _ sEnd =>
                rw [hRun3] at hMeta3
                exact ⟨(hMeta3.1.trans hMeta2.1).trans hMeta1.1,
                       (hMeta3.2.1.trans hMeta2.2.1).trans hMeta1.2.1,
                       (hMeta3.2.2.trans hMeta2.2.2).trans hMeta1.2.2⟩
            | rev _ _ => trivial
            | outOfFuel => trivial
          · intro hNR _
            simp only [stmtListHasReturn_append, stmtListHasReturn, stmtHasReturn, Bool.or_false,
              Bool.false_or, Bool.or_eq_false_iff] at hNR
            exact hNoRet3 hNR.2 trivial
          · intro retTys hRO _
            simp only [stmtListReturnArityAndCleanOk_append, stmtListReturnArityAndCleanOk,
              stmtReturnArityAndCleanOk, Bool.and_true, Bool.true_and, Bool.and_eq_true] at hRO
            exact hRetOk3 retTys hRO.2 trivial

theorem verifyStmt_deadTempLet_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {lmapOut : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {tmpName : String} {rhs : Expr} {sStmts : List SolStmt} {vRest : List Stmt}
    (hDisj : lmapIn.disjointTarget tmpName = true)
    (hEv : exprAlwaysEvaluates rhs = true)
    (hRest : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapOut fuel initialWorld sStmts vRest) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapOut fuel initialWorld sStmts (.letVar tmpName rhs :: vRest) := by
  intro sState dState hUnchk hRef
  rcases exprAlwaysEvaluates_sound oracle fields dState rhs hEv with ⟨v, hV⟩
  rcases deadTemp_letVar_preserves hRef (LocalBindings.disjointTarget_sound hDisj) hV with ⟨hLet, hRef1⟩
  rw [Proofs.ControlFlow.execStmtList_cons, hLet]
  exact hRest sState _ hUnchk hRef1

theorem verifyStmt_deadTempAssign_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn : LocalBindings} {lmapOut : LocalMap} {fuel : Nat} {initialWorld : Verity.ContractState}
    {tmpName : String} {rhs : Expr} {sStmts : List SolStmt} {vRest : List Stmt}
    (hDisj : lmapIn.disjointTarget tmpName = true)
    (hEv : exprAlwaysEvaluates rhs = true)
    (hRest : StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapOut fuel initialWorld sStmts vRest) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap lmapOut fuel initialWorld sStmts (.assignVar tmpName rhs :: vRest) := by
  intro sState dState hUnchk hRef
  rcases exprAlwaysEvaluates_sound oracle fields dState rhs hEv with ⟨v, hV⟩
  rcases deadTemp_assignVar_preserves hRef (LocalBindings.disjointTarget_sound hDisj) hV with ⟨hAsgn, hRef1⟩
  rw [Proofs.ControlFlow.execStmtList_cons, hAsgn]
  exact hRest sState _ hUnchk hRef1

theorem verifyStmt_assumedStmt_sound
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {innerBody : Option (List SolStmt)}
    {lmapIn outLocalMap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {outLocals : List String}
    {vArgsPre vBody : List Stmt} {vArgExprs : List Expr}
    (hArgs : ExprListSound fields c errs oracle assumed inUnchecked lmapIn.toLocalMap fuel initialWorld
      args vArgsPre vArgExprs)
    (hAssumed : AssumedStmtRefines assumed c errs oracle fields lmapIn.toLocalMap
      (LocalBindings.toLocalMap outLocalMap) initialWorld tag outLocals vBody)
    (hMetaNoRet : ∀ (argWords : List Word) (sState : SolState),
      SolOutcomePreservesMeta sState (assumed.evalStmt tag argWords outLocals sState) ∧
      ∀ vals st1, assumed.evalStmt tag argWords outLocals sState ≠ .ret vals st1) :
    StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
      lmapIn.toLocalMap (LocalBindings.toLocalMap outLocalMap) fuel initialWorld
      [.assumedStmt tag args outLocals] (vArgsPre ++ vBody) := by
  intro sState dState hUnchk hRef
  rw [evalStmtList_singleton, evalStmt_assumedStmt]
  have h1 := hArgs sState dState hUnchk hRef
  cases hEvalA : evalExprList fuel c oracle assumed sState args with
  | rev bytes cp =>
      rw [hEvalA] at h1
      dsimp only
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial,
        fun _ _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h)⟩
  | outOfFuel => rw [hEvalA] at h1; exact False.elim h1
  | ok argWords sSt1 =>
      rw [hEvalA] at h1
      dsimp only
      rcases h1 with ⟨hAddr1, hTx1, hUn1, dSt1, hExecA, hRef1, _⟩
      rw [execStmtList_append_continue _ hExecA]
      rcases hAssumed argWords sSt1 dSt1 hRef1 trivial with ⟨hOut, _⟩
      rcases hMetaNoRet argWords sSt1 with ⟨hMetaA, hNoRetA⟩
      rw [hAddr1] at hOut
      refine ⟨hOut, ?_, fun _ _ => hNoRetA, fun _ _ _ vals st1 hEq => False.elim (hNoRetA vals st1 hEq)⟩
      cases hAOut : assumed.evalStmt tag argWords outLocals sSt1 with
      | cont st2 => rw [hAOut] at hMetaA; exact ⟨hMetaA.1.trans hAddr1, hMetaA.2.1.trans hTx1, hMetaA.2.2.trans hUn1⟩
      | ret _ st2 => exact False.elim (hNoRetA _ st2 hAOut)
      | rev _ _ => trivial
      | outOfFuel => trivial

/-! ## 7. Mutual Structural Soundness (`verifyExprCoreWithFields_sound`, `verifyStmtCertWithFields_sound`) -/

theorem split_take_drop_last {α : Type} {xs : List α} {x : α}
    (hLen : 1 ≤ xs.length) (hDrop : xs.drop (xs.length - 1) = [x]) :
    xs = xs.take (xs.length - 1) ++ [x] := by
  rw [← hDrop, List.take_append_drop]

private theorem split_take_drop_last2 {α : Type} {xs : List α} {x y : α}
    (hLen : 2 ≤ xs.length) (hDrop : xs.drop (xs.length - 2) = [x, y]) :
    xs = xs.take (xs.length - 2) ++ [x, y] := by
  rw [← hDrop, List.take_append_drop]

private theorem split_take_drop_last3 {α : Type} {xs : List α} {x y z : α}
    (hLen : 3 ≤ xs.length) (hDrop : xs.drop (xs.length - 3) = [x, y, z]) :
    xs = xs.take (xs.length - 3) ++ [x, y, z] := by
  rw [← hDrop, List.take_append_drop]

private theorem split_zero_let_prefix (initPre : List Stmt) (dest : String) :
    let pair :=
      if decide (1 ≤ initPre.length) then
        match initPre.drop (initPre.length - 1) with
        | [.letVar dt z] =>
            if dt == dest && exprEq z (.literal 0) then
              (initPre.take (initPre.length - 1), true)
            else
              (initPre, false)
        | _ => (initPre, false)
      else
        (initPre, false)
    initPre = if pair.2 then pair.1 ++ [.letVar dest (.literal 0)] else pair.1 := by
  dsimp only
  by_cases h1 : 1 ≤ initPre.length
  · simp only [h1, decide_true, ↓reduceIte]
    cases hD : initPre.drop (initPre.length - 1) with
    | nil => simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    | cons st rest =>
        cases rest with
        | cons _ _ => simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
        | nil =>
            cases st <;> try simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
            case letVar dt z =>
              by_cases hC : (dt == dest && exprEq z (.literal 0)) = true
              · simp only [hC, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hC
                rw [← hC.1, ← exprEq_eq z hC.2]
                exact split_take_drop_last h1 hD
              · simp only [hC, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.append_nil]

private theorem split_zero_let_prefix_if (initPre : List Stmt) (dest : String) :
    let (preArg, hadZeroLet) :=
      if decide (1 ≤ initPre.length) then
        match initPre.drop (initPre.length - 1) with
        | [.letVar dt z] =>
            if dt == dest && exprEq z (.literal 0) then
              (initPre.take (initPre.length - 1), true)
            else
              (initPre, false)
        | _ => (initPre, false)
      else
        (initPre, false)
    initPre = if hadZeroLet then preArg ++ [.letVar dest (.literal 0)] else preArg := by
  have h := split_zero_let_prefix initPre dest
  dsimp only at h ⊢
  generalize (if decide (1 ≤ initPre.length) then _ else _) = pr at h ⊢
  rcases pr with ⟨l, b⟩
  cases b <;> simpa using h

private theorem split_zero_let_prefix_eq (initPre : List Stmt) (dest : String)
    (pr : List Stmt × Bool)
    (hPr : pr = if decide (1 ≤ initPre.length) then
      match initPre.drop (initPre.length - 1) with
      | [.letVar dt z] =>
          if (dt == dest) = true ∧ exprEq z (.literal 0) = true then
            (initPre.take (initPre.length - 1), true)
          else (initPre, false)
      | _ => (initPre, false)
    else (initPre, false)) :
    initPre = if pr.2 then pr.1 ++ [.letVar dest (.literal 0)] else pr.1 := by
  have hPr' : pr = if decide (1 ≤ initPre.length) then
      match initPre.drop (initPre.length - 1) with
      | [.letVar dt z] =>
          if dt == dest && exprEq z (.literal 0) then
            (initPre.take (initPre.length - 1), true)
          else (initPre, false)
      | _ => (initPre, false)
    else (initPre, false) := by
    simpa only [Bool.and_eq_true] using hPr
  subst hPr'
  exact split_zero_let_prefix_if initPre dest

private theorem solTypeList_beq_eq {xs ys : List SolType} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xr ih =>
      cases ys with
      | nil => cases h
      | cons y yr =>
          simp only [BEq.beq, List.beq, Bool.and_eq_true] at h
          rw [solType_beq_eq h.1, ih h.2]

private theorem assumedTag_beq_eq {a b : AssumedTag} (h : (a == b) = true) : a = b := by
  rcases a with ⟨i1, c1, n1, s1⟩; rcases b with ⟨i2, c2, n2, s2⟩
  change (i1 == i2 && (c1 == c2 && (n1 == n2 && s1 == s2))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, hc, rfl, hs⟩
  have hce : c1 = c2 := by cases c1 <;> cases c2 <;> first | rfl | cases hc
  have hse : s1 = s2 := by cases s1 <;> cases s2 <;> first | rfl | cases hs
  subst hce; subst hse; rfl

private theorem verifyExpr_binOpCheckedArith_none_step
    {fields : List Field} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {inUnchecked : Bool} {lmap : LocalBindings} {fuel : Nat} {initialWorld : Verity.ContractState}
    {op : SolBinOp} {ty : SolType} {checked : Bool} {sA sB : SolExpr}
    {preA preB : List Stmt} {vA vB : Expr} {destTmp : String} {guardStmt : Stmt}
    (hadZeroLet : Bool)
    (hNotAnd : op ≠ .logAnd) (hNotOr : op ≠ .logOr)
    (hDisj : lmap.toLocalMap.disjointTarget destTmp)
    (hFree : hadZeroLet = true → exprFreeOfLocal destTmp vA = true ∧ exprFreeOfLocal destTmp vB = true)
    (hCleanA : solExprAlwaysCleanFor ty sA = true)
    (hCleanB : solExprAlwaysCleanFor ty sB = true)
    (hGuard : checkCheckedBinOpGuard op ty checked inUnchecked destTmp sA sB vA vB guardStmt = true)
    (hPres : exprPreservedAcrossStmts preB vA = true)
    (hA : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sA preA [vA])
    (hB : ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sB preB [vB]) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      (.binOp op ty checked sA sB)
      (preA ++ preB ++ ((if hadZeroLet then [.letVar destTmp (.literal 0)] else []) ++ [guardStmt]))
      [.localVar destTmp] := by
  refine verifyExpr_binOpCheckedArith_sound hNotAnd hNotOr hPres hA hB ?_
  intro wA wB sSt0 sSt1 sSt2 dSt2 hUnEq hRef2 hSolA hSolB hVerA hVerB
  have hStepInit : ∃ dSt2',
      Denote.execStmtList oracle fields dSt2 (if hadZeroLet then [.letVar destTmp (.literal 0)] else []) =
        .continue dSt2' ∧
      SolStateRefinesDenote lmap.toLocalMap errs sSt2 dSt2' initialWorld ∧
      Denote.evalExpr oracle fields dSt2' vA = some wA.val ∧
      Denote.evalExpr oracle fields dSt2' vB = some wB.val := by
    cases hadZeroLet with
    | false => exact ⟨dSt2, rfl, hRef2, hVerA, hVerB⟩
    | true =>
        rcases deadTemp_letVar_preserves hRef2 hDisj
          (show Denote.evalExpr oracle fields dSt2 (.literal 0) = some 0 from rfl) with ⟨hLet0, hRef2'⟩
        rcases hFree rfl with ⟨hFA, hFB⟩
        refine ⟨_, by simp only [↓reduceIte, Proofs.ControlFlow.execStmtList_singleton, hLet0], hRef2', ?_, ?_⟩
        · rw [evalExpr_bindValue_of_free oracle fields dSt2 destTmp 0 vA hFA]; exact hVerA
        · rw [evalExpr_bindValue_of_free oracle fields dSt2 destTmp 0 vB hFB]; exact hVerB
  rcases hStepInit with ⟨dSt2', hExecInit, hRef2', hVerA', hVerB'⟩
  have hG2 : checkCheckedBinOpGuard op ty checked sSt2.inUnchecked destTmp sA sB vA vB guardStmt = true := by
    rw [hUnEq]; exact hGuard
  have hStep := checkCheckedBinOpGuard_sound hRef2' hDisj hCleanA hCleanB hG2 hSolA hSolB hVerA' hVerB'
  cases hOp : evalPureBinOp op ty (checked && !sSt2.inUnchecked) wA wB with
  | ok res =>
      rw [hOp] at hStep
      rcases hStep with ⟨dSt3, hExecG, hRef3, hEvalD⟩
      exact ⟨dSt3, by
        rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton, hExecG],
        hRef3, hEvalD⟩
  | error bytes =>
      rw [hOp] at hStep
      rw [execStmtList_append_continue _ hExecInit, Proofs.ControlFlow.execStmtList_singleton, hStep]

set_option maxHeartbeats 800000 in
mutual

theorem verifyExprCoreWithFields_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (rawField : String) (initialWorld : Verity.ContractState)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle) :
    ∀ (cert : ExprCert) (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
      (sExpr : SolExpr) (vPre : List Stmt) (vExprs : List Expr) (isMulti : Bool),
      (certUsesRawStorageExpr cert = true → HasRawStorageField fields rawField) →
      AssumedConsistentExpr assumed c errs oracle fields initialWorld cert →
      verifyExprCoreWithFields fields c errs rawField inUnchecked lmap fuel sExpr vPre vExprs isMulti cert = true →
      ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sExpr vPre vExprs
  | .lit, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_lit_sound hVer
  | .var verName cleaned, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_var_sound hVer
  | .immutable cleaned, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_immutable_sound hVer
  | .env, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_env_sound hVer
  | .erc7201Root, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_erc7201Root_sound hVer
  | .topSlot, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_topSlot_sound hVer
  | .structFieldSlot baseCert explicitAddZero, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case structFieldSlot baseSol wordOffset ft =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        by_cases hZero : (wordOffset == 0 && !explicitAddZero) = true
        · simp only [hZero, ↓reduceIte] at hVer
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hZero
          exact verifyExpr_structFieldSlot_sound rfl rfl
            (Or.inl ⟨hZero.1, hZero.2,
              verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                baseCert inUnchecked lmap fuel baseSol vPre [vExpr] false hRaw hAss hVer⟩)
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hVer
          cases vExpr <;> try cases hVer
          case add vBase offLit =>
            simp only [Bool.and_eq_true] at hVer
            exact verifyExpr_structFieldSlot_sound (explicitAddZero := explicitAddZero) rfl rfl
              (Or.inr ⟨vBase, by rw [exprEq_eq offLit hVer.1],
                verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  baseCert inUnchecked lmap fuel baseSol vPre [vBase] false hRaw hAss hVer.2⟩)
  | .mapIndex baseCert keyCert slotTmp baseCaptureTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case mapIndex baseSol keySol keyTy valTy =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hVer
        rcases hVer with ⟨⟨⟨hVEq, hDisjS⟩, hLen3⟩, hTail⟩
        rw [exprEq_eq vExpr hVEq]
        cases hD3 : vPre.drop (vPre.length - 3) with
        | nil => rw [hD3] at hTail; simp at hTail
        | cons s1 r1 =>
            rcases r1 with _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩ <;> try (rw [hD3] at hTail; simp at hTail; done)
            cases s1 <;> try (rw [hD3] at hTail; simp at hTail; done)
            case mstore z0 keyExpr =>
              cases s2 <;> try (rw [hD3] at hTail; simp at hTail; done)
              case mstore z32 baseSlotExpr =>
                cases s3 <;> try (rw [hD3] at hTail; simp at hTail; done)
                case letVar st kec =>
                  cases kec <;> try (rw [hD3] at hTail; simp at hTail; done)
                  case keccak256 k0 k64 =>
                    rw [hD3] at hTail
                    simp only [Bool.and_eq_true, beq_iff_eq] at hTail
                    rcases hTail with ⟨⟨⟨⟨⟨rfl, hz0⟩, hz32⟩, hk0⟩, hk64⟩, hCap⟩
                    rw [exprEq_eq z0 hz0, exprEq_eq z32 hz32, exprEq_eq k0 hk0, exprEq_eq k64 hk64] at hD3
                    have hVPreEq := split_take_drop_last3 hLen3 hD3
                    have hRawB : certUsesRawStorageExpr baseCert = true → HasRawStorageField fields rawField :=
                      fun hb => hRaw (by simp [certUsesRawStorageExpr, hb])
                    have hRawK : certUsesRawStorageExpr keyCert = true → HasRawStorageField fields rawField :=
                      fun hk => hRaw (by simp [certUsesRawStorageExpr, hk])
                    cases baseCaptureTmp with
                    | none =>
                        dsimp only at hCap
                        simp only [Bool.and_eq_true, anyUpTo_eq_true_iff] at hCap
                        rcases hCap with ⟨hIndMem, i, _, ⟨hPres, hBase⟩, hKey⟩
                        have hPreSplit : vPre =
                            (vPre.take (vPre.length - 3)).take i ++ (vPre.take (vPre.length - 3)).drop i ++
                            mappingSlotStmts st keyExpr baseSlotExpr := by
                          rw [List.take_append_drop]; exact hVPreEq
                        rw [hPreSplit]
                        exact verifyExpr_mapIndex_none_sound hK hM
                          (LocalBindings.disjointTarget_sound hDisjS) hIndMem hPres
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            baseCert inUnchecked lmap fuel baseSol _ [baseSlotExpr] false hRawB hAss.1 hBase)
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            keyCert inUnchecked lmap fuel keySol _ [keyExpr] false hRawK hAss.2 hKey)
                    | some baseTmp =>
                        simp only [Bool.and_eq_true, decide_eq_true_eq, anyUpTo_eq_true_iff] at hCap
                        rcases hCap with ⟨⟨⟨hDisjB, hBaseEq⟩, _⟩, i, _, hDrop⟩
                        rw [exprEq_eq baseSlotExpr hBaseEq] at hVPreEq
                        cases hDI : (vPre.take (vPre.length - 3)).drop i with
                        | nil => rw [hDI] at hDrop; simp at hDrop
                        | cons stB keyPre =>
                            cases stB <;> try (rw [hDI] at hDrop; simp at hDrop; done)
                            case letVar bt baseExpr =>
                              rw [hDI] at hDrop
                              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hDrop
                              rcases hDrop with ⟨⟨⟨rfl, hNotAsgn⟩, hBase⟩, hKey⟩
                              have hPreSplit : vPre =
                                  (vPre.take (vPre.length - 3)).take i ++ (.letVar bt baseExpr :: keyPre) ++
                                  mappingSlotStmts st keyExpr (.localVar bt) := by
                                unfold mappingSlotStmts
                                conv => lhs; rw [hVPreEq]
                                conv => lhs; rw [← List.take_append_drop i (vPre.take (vPre.length - 3)), hDI]
                              rw [hPreSplit]
                              exact verifyExpr_mapIndex_captured_sound hK hM
                                (LocalBindings.disjointTarget_sound hDisjS)
                                (LocalBindings.disjointTarget_sound hDisjB) hNotAsgn
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  baseCert inUnchecked lmap fuel baseSol _ [baseExpr] false hRawB hAss.1 hBase)
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  keyCert inUnchecked lmap fuel keySol _ [keyExpr] false hRawK hAss.2 hKey)
  | .storageReadUnpacked slotCert cleaned, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case storageRead slotSol packed ty =>
        cases packed <;> try cases hVer
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        dsimp only at hVer
        cases hExt : extractStorageReadSlot? rawField ty cleaned vExpr with
        | none => rw [hExt] at hVer; simp at hVer
        | some vSlotExpr =>
            rw [hExt] at hVer
            exact verifyExpr_storageReadUnpacked_sound (hRaw (by simp [certUsesRawStorageExpr])) hExt
              (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                slotCert inUnchecked lmap fuel slotSol vPre [vSlotExpr] false
                (fun _ => hRaw (by simp [certUsesRawStorageExpr])) hAss hVer)
  | .storageReadPacked slotCert offsetZeroSimplified, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case storageRead slotSol packed ty =>
        cases packed <;> try cases hVer
        case some pb =>
          rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
          dsimp only at hVer
          cases hExt : extractPackedReadSlot? rawField pb ty offsetZeroSimplified vExpr with
          | none => rw [hExt] at hVer; simp at hVer
          | some vSlotExpr =>
              rw [hExt] at hVer
              exact verifyExpr_storageReadPacked_sound (hRaw (by simp [certUsesRawStorageExpr])) hExt
                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  slotCert inUnchecked lmap fuel slotSol vPre [vSlotExpr] false
                  (fun _ => hRaw (by simp [certUsesRawStorageExpr])) hAss hVer)
  | .directStorageRead fieldName, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, _, _, hVer => by
      unfold verifyExprCoreWithFields at hVer
      exact verifyExpr_directStorageRead_sound hVer
  | .unOpPure argCert, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case unOp op ty checked sArg =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        cases op with
        | bitNot =>
            rw [anyList_eq_true_iff] at hVer
            rcases hVer with ⟨eA, _, hB⟩
            simp only [Bool.and_eq_true] at hB
            exact verifyExpr_unOpPure_sound
              (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                argCert inUnchecked lmap fuel sArg vPre [eA] false hRaw hAss hB.2)
              ⟨exprEq_eq vExpr hB.1.1, hB.1.2⟩
        | logNot =>
            cases vExpr <;> try cases hVer
            case logicalNot vArg =>
              simp only [Bool.and_eq_true] at hVer
              exact verifyExpr_unOpPure_sound
                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  argCert inUnchecked lmap fuel sArg vPre [vArg] false hRaw hAss hVer.2)
                ⟨rfl, hVer.1⟩
        | neg =>
            simp only [Bool.and_eq_true] at hVer
            rcases hVer with ⟨hUnchk, hTy⟩
            cases ty <;> try cases hTy
            case intN bits =>
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hTy
              rcases hTy with ⟨⟨⟨hPos, hLe⟩, hMod8⟩, hV⟩
              cases vExpr <;> try cases hV
              case signextend idx inner =>
                cases inner <;> try cases hV
                case sub z eA =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hV
                  rcases hV with ⟨⟨⟨⟨hLt, hIdx⟩, hZ⟩, hCl⟩, hRec⟩
                  rw [exprEq_eq idx hIdx, exprEq_eq z hZ]
                  exact verifyExpr_unOpPure_sound
                    (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                      argCert inUnchecked lmap fuel sArg vPre [eA] false hRaw hAss hRec)
                    ⟨hUnchk, hPos, hLe, hMod8, Or.inl ⟨hLt, rfl, hCl⟩⟩
              case sub z eA =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hV
                rcases hV with ⟨⟨h256, hZ⟩, hRec⟩
                rw [exprEq_eq z hZ]
                exact verifyExpr_unOpPure_sound
                  (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                    argCert inUnchecked lmap fuel sArg vPre [eA] false hRaw hAss hRec)
                  ⟨hUnchk, hPos, hLe, hMod8, Or.inr ⟨h256, rfl⟩⟩
  | .unOpCheckedNeg argCert destTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case unOp op ty checked sArg =>
        cases op <;> try cases hVer
        cases ty <;> try cases hVer
        case intN bits =>
          cases checked <;> try cases hVer
          rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
          simp only [Bool.and_eq_true] at hVer
          rcases hVer with ⟨⟨⟨⟨⟨⟨hUn, hPosLe⟩, hMod8⟩, hDisj⟩, hVEq⟩, hLen1⟩, hLast⟩
          simp only [Bool.not_eq_true'] at hUn
          simp only [decide_eq_true_eq] at hPosLe hLen1
          rcases hPosLe with ⟨hPos, hLe⟩
          simp only [beq_iff_eq] at hMod8
          rw [exprEq_eq vExpr hVEq]
          cases hD1 : vPre.drop (vPre.length - 1) with
          | nil => rw [hD1] at hLast; simp at hLast
          | cons st rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hLast; simp at hLast
              | nil =>
                  cases st <;> try (rw [hD1] at hLast; simp at hLast; done)
                  case ite cond tBr eBr =>
                    cases cond <;> try (rw [hD1] at hLast; simp at hLast; done)
                    case eq eA minLit =>
                      rcases tBr with _ | ⟨pStmt, _ | _⟩ <;> try (rw [hD1] at hLast; simp at hLast; done)
                      rcases eBr with _ | ⟨asgn, _ | _⟩ <;> try (rw [hD1] at hLast; simp at hLast; done)
                      cases asgn <;> try (rw [hD1] at hLast; simp at hLast; done)
                      case assignVar dst negE =>
                        rw [hD1] at hLast
                        dsimp only at hLast
                        generalize hPr : (if decide (1 ≤ (vPre.take (vPre.length - 1)).length) then _ else _) = pr at hLast
                        have hInitEq := split_zero_let_prefix_eq (vPre.take (vPre.length - 1)) destTmp pr hPr.symm
                        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hLast
                        rcases hLast with ⟨⟨⟨⟨⟨⟨hDst, hP⟩, hMin⟩, hFree⟩, hNeg⟩, hCl⟩, hRec⟩
                        rw [hDst, exprEq_eq minLit hMin, exprEq_eq negE hNeg] at hD1
                        have hVPreEq := split_take_drop_last hLen1 hD1
                        rw [hInitEq] at hVPreEq
                        rw [hVPreEq]
                        exact verifyExpr_unOpCheckedNeg_sound hUn hPos hLe hMod8
                          (LocalBindings.disjointTarget_sound hDisj) (isPanicStmtBool_sound hP)
                          (fun ht => hFree.elim (fun hf => by rw [ht] at hf; cases hf) id)
                          rfl hCl
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            argCert inUnchecked lmap fuel sArg _ [eA] false hRaw hAss hRec)
  | .binOpPure lhsCert rhsCert, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case binOp op ty checked sA sB =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        simp only [Bool.and_eq_true, bne_iff_ne, anyUpTo_eq_true_iff] at hVer
        rcases hVer with ⟨⟨hNotAnd, hNotOr⟩, i, _, hPair⟩
        rw [anyList_eq_true_iff] at hPair
        rcases hPair with ⟨⟨vA, vB⟩, _, hBody⟩
        dsimp only at hBody
        simp only [Bool.and_eq_true] at hBody
        rcases hBody with ⟨⟨⟨hPres, hShape⟩, hL⟩, hR⟩
        rw [← List.take_append_drop i vPre]
        have hRawL : certUsesRawStorageExpr lhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        have hRawR : certUsesRawStorageExpr rhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        exact verifyExpr_binOpPure_sound
          (by intro h; rw [h] at hNotAnd; cases hNotAnd)
          (by intro h; rw [h] at hNotOr; cases hNotOr) hPres hShape
          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            lhsCert inUnchecked lmap fuel sA _ [vA] false hRawL hAss.1 hL)
          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            rhsCert inUnchecked lmap fuel sB _ [vB] false hRawR hAss.2 hR)
  | .binOpCheckedArith lhsCert rhsCert destTmp auxTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case binOp op ty checked sA sB =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        simp only [Bool.and_eq_true, bne_iff_ne] at hVer
        rcases hVer with ⟨⟨⟨⟨hNotAnd, hNotOr⟩, hVEq⟩, hDisj⟩, hAux⟩
        rw [exprEq_eq vExpr hVEq]
        have hRawL : certUsesRawStorageExpr lhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        have hRawR : certUsesRawStorageExpr rhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        cases auxTmp with
        | some auxVar =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hAux
            rcases hAux with ⟨hLen3, hTail⟩
            cases hD3 : vPre.drop (vPre.length - 3) with
            | nil => rw [hD3] at hTail; simp at hTail
            | cons s1 r1 =>
                rcases r1 with _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩ <;> try (rw [hD3] at hTail; simp at hTail; done)
                cases s1 <;> try (rw [hD3] at hTail; simp at hTail; done)
                case letVar sv rhs1 =>
                  cases rhs1 <;> try (rw [hD3] at hTail; simp at hTail; done)
                  case add eA eB =>
                    rw [hD3] at hTail
                    simp only [Bool.and_eq_true, anyUpTo_eq_true_iff] at hTail
                    rcases hTail with ⟨⟨⟨hChk, hClA⟩, hClB⟩, i, _, ⟨hPres, hL⟩, hR⟩
                    have hSplit : vPre = (vPre.take (vPre.length - 3)).take i ++
                        (vPre.take (vPre.length - 3)).drop i ++ [.letVar sv (.add eA eB), s2, s3] := by
                      rw [List.take_append_drop]; exact split_take_drop_last3 hLen3 hD3
                    rw [hSplit]
                    exact verifyExpr_binOpCheckedArith_sound
                      (by intro h; rw [h] at hNotAnd; cases hNotAnd)
                      (by intro h; rw [h] at hNotOr; cases hNotOr) hPres
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        lhsCert inUnchecked lmap fuel sA _ [eA] false hRawL hAss.1 hL)
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        rhsCert inUnchecked lmap fuel sB _ [eB] false hRawR hAss.2 hR)
                      (fun wA wB sSt0 sSt1 sSt2 dSt2 hUnEq hRef2 hSolA hSolB hVerA hVerB =>
                        checkCheckedSignedNarrowTail_sound hRef2 hClA hClB (hUnEq ▸ hChk) hSolA hSolB hVerA hVerB)
                  case sub eA eB =>
                    rw [hD3] at hTail
                    simp only [Bool.and_eq_true, anyUpTo_eq_true_iff] at hTail
                    rcases hTail with ⟨⟨⟨hChk, hClA⟩, hClB⟩, i, _, ⟨hPres, hL⟩, hR⟩
                    have hSplit : vPre = (vPre.take (vPre.length - 3)).take i ++
                        (vPre.take (vPre.length - 3)).drop i ++ [.letVar sv (.sub eA eB), s2, s3] := by
                      rw [List.take_append_drop]; exact split_take_drop_last3 hLen3 hD3
                    rw [hSplit]
                    exact verifyExpr_binOpCheckedArith_sound
                      (by intro h; rw [h] at hNotAnd; cases hNotAnd)
                      (by intro h; rw [h] at hNotOr; cases hNotOr) hPres
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        lhsCert inUnchecked lmap fuel sA _ [eA] false hRawL hAss.1 hL)
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        rhsCert inUnchecked lmap fuel sB _ [eB] false hRawR hAss.2 hR)
                      (fun wA wB sSt0 sSt1 sSt2 dSt2 hUnEq hRef2 hSolA hSolB hVerA hVerB =>
                        checkCheckedSignedNarrowTail_sound hRef2 hClA hClB (hUnEq ▸ hChk) hSolA hSolB hVerA hVerB)
        | none =>
            simp only [Bool.and_eq_true] at hAux
            rcases hAux with ⟨hLen1, hLast⟩
            simp only [decide_eq_true_eq] at hLen1
            cases hD1 : vPre.drop (vPre.length - 1) with
            | nil => rw [hD1] at hLast; simp at hLast
            | cons guardStmt rest =>
                cases rest with
                | cons _ _ => rw [hD1] at hLast; simp at hLast
                | nil =>
                    rw [hD1] at hLast
                    dsimp only at hLast
                    split at hLast
                    · cases hLast
                    rename_i vA vB _
                    generalize hPr : (if decide (1 ≤ (vPre.take (vPre.length - 1)).length) then _ else _) = pr at hLast
                    have hInitEq : vPre.take (vPre.length - 1) =
                        if pr.2 then pr.1 ++ [.letVar destTmp (.literal 0)] else pr.1 := by
                      rw [← hPr]
                      by_cases h1 : 1 ≤ (vPre.take (vPre.length - 1)).length
                      · simp only [h1, decide_true, ↓reduceIte]
                        cases hDD : (vPre.take (vPre.length - 1)).drop ((vPre.take (vPre.length - 1)).length - 1) with
                        | nil => simp only [Bool.false_eq_true, ↓reduceIte]
                        | cons s rs =>
                            cases rs with
                            | cons _ _ => simp only [Bool.false_eq_true, ↓reduceIte]
                            | nil =>
                                cases s with
                                | letVar dt z =>
                                    by_cases h2 : (dt == destTmp) = true ∧ exprEq z (.literal 0) = true
                                    · simp only [h2, ↓reduceIte]
                                      rw [beq_iff_eq.mp h2.1, exprEq_eq z h2.2] at hDD
                                      exact split_take_drop_last h1 hDD
                                    · simp only [h2, ↓reduceIte, Bool.false_eq_true]
                                | _ => simp only [Bool.false_eq_true, ↓reduceIte]
                      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
                    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', anyUpTo_eq_true_iff] at hLast
                    rcases hLast with ⟨⟨⟨⟨hFree, hClA⟩, hClB⟩, hGuard⟩, i, _, ⟨hPres, hL⟩, hR⟩
                    have hVPreEq := split_take_drop_last hLen1 hD1
                    rw [hInitEq] at hVPreEq
                    have hSplit : vPre = pr.1.take i ++ pr.1.drop i ++
                        ((if pr.2 then [.letVar destTmp (.literal 0)] else []) ++ [guardStmt]) := by
                      rw [hVPreEq]
                      cases pr.2
                      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
                        rw [List.take_append_drop]
                      · simp only [↓reduceIte, List.append_assoc]
                        rw [← List.append_assoc (pr.1.take i), List.take_append_drop]
                    rw [hSplit]
                    exact verifyExpr_binOpCheckedArith_none_step pr.2
                      (by intro h; rw [h] at hNotAnd; cases hNotAnd)
                      (by intro h; rw [h] at hNotOr; cases hNotOr)
                      (LocalBindings.disjointTarget_sound hDisj)
                      (fun ht => hFree.elim (fun hf => by rw [ht] at hf; cases hf) id)
                      hClA hClB hGuard hPres
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        lhsCert inUnchecked lmap fuel sA _ [vA] false hRawL hAss.1 hL)
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        rhsCert inUnchecked lmap fuel sB _ [vB] false hRawR hAss.2 hR)
  | .binOpShortCircuit lhsCert rhsCert destTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case binOp op ty checked lhs rhs =>
        have hRawL : certUsesRawStorageExpr lhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        have hRawR : certUsesRawStorageExpr rhsCert = true → HasRawStorageField fields rawField :=
          fun h => hRaw (by simp [certUsesRawStorageExpr, h])
        cases op <;> try cases hVer
        case logAnd =>
          rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hVer
          rcases hVer with ⟨⟨hVEq, hDisj⟩, hPat1 | hPat2⟩
          · rw [exprEq_eq vExpr hVEq]
            cases vPre with
            | nil => cases hPat1
            | cons st0 rest =>
                cases st0 <;> try cases hPat1
                case letVar dt z =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPat1
                  rcases hPat1 with ⟨⟨⟨hDt, hZ⟩, hLen1⟩, hRest⟩
                  cases hD1 : rest.drop (rest.length - 1) with
                  | nil => rw [hD1] at hRest; simp at hRest
                  | cons sIte rIte =>
                      cases rIte with
                      | cons _ _ => rw [hD1] at hRest; simp at hRest
                      | nil =>
                          cases sIte <;> try (rw [hD1] at hRest; simp at hRest; done)
                          case ite vLhs rhsBr eBr =>
                            cases eBr with
                            | cons _ _ => rw [hD1] at hRest; simp at hRest
                            | nil =>
                                rw [hD1] at hRest
                                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hRest
                                rcases hRest with ⟨⟨hNotAsgn, hLenR⟩, hRBr⟩
                                cases hDR : rhsBr.drop (rhsBr.length - 1) with
                                | nil => rw [hDR] at hRBr; simp at hRBr
                                | cons sAsgn rAsgn =>
                                    cases rAsgn with
                                    | cons _ _ => rw [hDR] at hRBr; simp at hRBr
                                    | nil =>
                                        cases sAsgn <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                        case assignVar dt2 eNot =>
                                          cases eNot <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                          case logicalNot eEq =>
                                            cases eEq <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                            case eq vRhs z2 =>
                                              rw [hDR] at hRBr
                                              simp only [Bool.and_eq_true, beq_iff_eq] at hRBr
                                              rcases hRBr with ⟨⟨⟨hDt2, hZ2⟩, hL⟩, hR⟩
                                              rw [hDt2, exprEq_eq z2 hZ2] at hDR
                                              have hRhsEq := split_take_drop_last hLenR hDR
                                              rw [hRhsEq] at hD1
                                              have hRestEq := split_take_drop_last hLen1 hD1
                                              exact verifyExpr_binOpShortCircuit_logAnd_sound
                                                (LocalBindings.disjointTarget_sound hDisj)
                                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                                  lhsCert inUnchecked lmap fuel lhs _ [vLhs] false hRawL hAss.1 hL)
                                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                                  rhsCert inUnchecked lmap fuel rhs _ [vRhs] false hRawR hAss.2 hR)
                                                (Or.inl hNotAsgn)
                                                _ (Or.inl ⟨by rw [hDt, exprEq_eq z hZ]; congr 1, hNotAsgn⟩)
          · rw [exprEq_eq vExpr hVEq]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPat2
            rcases hPat2 with ⟨hLen2, hD2⟩
            cases hDrop2 : vPre.drop (vPre.length - 2) with
            | nil => rw [hDrop2] at hD2; simp at hD2
            | cons s1 r1 =>
                rcases r1 with _ | ⟨s2, _ | _⟩ <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                cases s1 <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                case letVar dt vLhs =>
                  cases s2 <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                  case ite vLhs2 rhsBr eBr =>
                    cases eBr with
                    | cons _ _ => rw [hDrop2] at hD2; simp at hD2
                    | nil =>
                        rw [hDrop2] at hD2
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hD2
                        rcases hD2 with ⟨⟨⟨⟨⟨hDt, hLEq⟩, hFree⟩, hClR⟩, hLenR⟩, hRBr⟩
                        cases hDR : rhsBr.drop (rhsBr.length - 1) with
                        | nil => rw [hDR] at hRBr; simp at hRBr
                        | cons sAsgn rAsgn =>
                            cases rAsgn with
                            | cons _ _ => rw [hDR] at hRBr; simp at hRBr
                            | nil =>
                                cases sAsgn <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                case assignVar dt2 vRhs =>
                                  rw [hDR] at hRBr
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hRBr
                                  rcases hRBr with ⟨⟨hDt2, hL⟩, hR⟩
                                  rw [hDt2] at hDR
                                  have hRhsEq := split_take_drop_last hLenR hDR
                                  rw [hDt, ← exprEq_eq vLhs hLEq, hRhsEq] at hDrop2
                                  exact verifyExpr_binOpShortCircuit_logAnd_sound
                                    (LocalBindings.disjointTarget_sound hDisj)
                                    (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                      lhsCert inUnchecked lmap fuel lhs _ [vLhs] false hRawL hAss.1 hL)
                                    (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                      rhsCert inUnchecked lmap fuel rhs _ [vRhs] false hRawR hAss.2 hR)
                                    (Or.inr ⟨hFree, hClR⟩)
                                    _ (Or.inr ⟨split_take_drop_last2 hLen2 hDrop2, hFree, hClR⟩)
        case logOr =>
          rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
          simp only [Bool.and_eq_true, Bool.or_eq_true] at hVer
          rcases hVer with ⟨⟨hVEq, hDisj⟩, hPat1 | hPat2⟩
          · rw [exprEq_eq vExpr hVEq]
            cases vPre with
            | nil => cases hPat1
            | cons st0 rest =>
                cases st0 <;> try cases hPat1
                case letVar dt o =>
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPat1
                  rcases hPat1 with ⟨⟨⟨hDt, hO⟩, hLen1⟩, hRest⟩
                  cases hD1 : rest.drop (rest.length - 1) with
                  | nil => rw [hD1] at hRest; simp at hRest
                  | cons sIte rIte =>
                      cases rIte with
                      | cons _ _ => rw [hD1] at hRest; simp at hRest
                      | nil =>
                          cases sIte <;> try (rw [hD1] at hRest; simp at hRest; done)
                          case ite vLhs tBr rhsBr =>
                            cases tBr with
                            | cons _ _ => rw [hD1] at hRest; simp at hRest
                            | nil =>
                                rw [hD1] at hRest
                                simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hRest
                                rcases hRest with ⟨⟨hNotAsgn, hLenR⟩, hRBr⟩
                                cases hDR : rhsBr.drop (rhsBr.length - 1) with
                                | nil => rw [hDR] at hRBr; simp at hRBr
                                | cons sAsgn rAsgn =>
                                    cases rAsgn with
                                    | cons _ _ => rw [hDR] at hRBr; simp at hRBr
                                    | nil =>
                                        cases sAsgn <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                        case assignVar dt2 eNot =>
                                          cases eNot <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                          case logicalNot eEq =>
                                            cases eEq <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                            case eq vRhs z2 =>
                                              rw [hDR] at hRBr
                                              simp only [Bool.and_eq_true, beq_iff_eq] at hRBr
                                              rcases hRBr with ⟨⟨⟨hDt2, hZ2⟩, hL⟩, hR⟩
                                              rw [hDt2, exprEq_eq z2 hZ2] at hDR
                                              have hRhsEq := split_take_drop_last hLenR hDR
                                              rw [hRhsEq] at hD1
                                              have hRestEq := split_take_drop_last hLen1 hD1
                                              exact verifyExpr_binOpShortCircuit_logOr_sound
                                                (LocalBindings.disjointTarget_sound hDisj)
                                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                                  lhsCert inUnchecked lmap fuel lhs _ [vLhs] false hRawL hAss.1 hL)
                                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                                  rhsCert inUnchecked lmap fuel rhs _ [vRhs] false hRawR hAss.2 hR)
                                                _ (Or.inl ⟨by rw [hDt, exprEq_eq o hO]; congr 1, hNotAsgn⟩)
          · rw [exprEq_eq vExpr hVEq]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hPat2
            rcases hPat2 with ⟨hLen2, hD2⟩
            cases hDrop2 : vPre.drop (vPre.length - 2) with
            | nil => rw [hDrop2] at hD2; simp at hD2
            | cons s1 r1 =>
                rcases r1 with _ | ⟨s2, _ | _⟩ <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                cases s1 <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                case letVar dt vLhs =>
                  cases s2 <;> try (rw [hDrop2] at hD2; simp at hD2; done)
                  case ite vLhs2 tBr rhsBr =>
                    cases tBr with
                    | cons _ _ => rw [hDrop2] at hD2; simp at hD2
                    | nil =>
                        rw [hDrop2] at hD2
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hD2
                        rcases hD2 with ⟨⟨⟨⟨⟨⟨hDt, hLEq⟩, hFree⟩, hClL⟩, hClR⟩, hLenR⟩, hRBr⟩
                        cases hDR : rhsBr.drop (rhsBr.length - 1) with
                        | nil => rw [hDR] at hRBr; simp at hRBr
                        | cons sAsgn rAsgn =>
                            cases rAsgn with
                            | cons _ _ => rw [hDR] at hRBr; simp at hRBr
                            | nil =>
                                cases sAsgn <;> try (rw [hDR] at hRBr; simp at hRBr; done)
                                case assignVar dt2 vRhs =>
                                  rw [hDR] at hRBr
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hRBr
                                  rcases hRBr with ⟨⟨hDt2, hL⟩, hR⟩
                                  rw [hDt2] at hDR
                                  have hRhsEq := split_take_drop_last hLenR hDR
                                  rw [hDt, ← exprEq_eq vLhs hLEq, hRhsEq] at hDrop2
                                  exact verifyExpr_binOpShortCircuit_logOr_sound
                                    (LocalBindings.disjointTarget_sound hDisj)
                                    (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                      lhsCert inUnchecked lmap fuel lhs _ [vLhs] false hRawL hAss.1 hL)
                                    (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                      rhsCert inUnchecked lmap fuel rhs _ [vRhs] false hRawR hAss.2 hR)
                                    _ (Or.inr ⟨split_take_drop_last2 hLen2 hDrop2, hFree, hClL, hClR⟩)
  | .castScalar argCert, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case cast fromTy toTy sArg =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        rw [anyList_eq_true_iff] at hVer
        rcases hVer with ⟨vArg, _, hB⟩
        simp only [Bool.and_eq_true] at hB
        exact verifyExpr_castScalar_sound hB.1
          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            argCert inUnchecked lmap fuel sArg vPre [vArg] false hRaw hAss hB.2)
  | .castEnum argCert destTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case cast fromTy toTy sArg =>
        cases toTy <;> try cases hVer
        case enumTy maxVal =>
          rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hVer
          rcases hVer with ⟨⟨⟨hNotB, hMaxLt⟩, hCl⟩, hDest⟩
          cases destTmp with
          | none =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hDest
              rcases hDest with ⟨hLen1, hLast⟩
              cases hD1 : vPre.drop (vPre.length - 1) with
              | nil => rw [hD1] at hLast; simp at hLast
              | cons st rest =>
                  cases rest with
                  | cons _ _ => rw [hD1] at hLast; simp at hLast
                  | nil =>
                      cases st <;> try (rw [hD1] at hLast; simp at hLast; done)
                      case ite cond tBr eBr =>
                        cases cond <;> try (rw [hD1] at hLast; simp at hLast; done)
                        case lt eIn lim =>
                          cases tBr with
                          | cons _ _ => rw [hD1] at hLast; simp at hLast
                          | nil =>
                              rcases eBr with _ | ⟨pStmt, _ | _⟩ <;> try (rw [hD1] at hLast; simp at hLast; done)
                              rw [hD1] at hLast
                              simp only [Bool.and_eq_true] at hLast
                              rcases hLast with ⟨⟨⟨hLim, hP⟩, hInEq⟩, hRec⟩
                              rw [exprEq_eq lim hLim, exprEq_eq eIn hInEq] at hD1
                              rw [split_take_drop_last hLen1 hD1]
                              exact (verifyExpr_castEnum_sound (fun n h => by rw [h] at hNotB; cases hNotB) hMaxLt hCl (isPanicStmtBool_sound hP)
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  argCert inUnchecked lmap fuel sArg _ [vExpr] false hRaw hAss hRec)).1
          | some dest =>
              simp only [Bool.and_eq_true] at hDest
              rcases hDest with ⟨⟨⟨hDisj, hVEq⟩, hLen1⟩, hLast⟩
              simp only [decide_eq_true_eq] at hLen1
              rw [exprEq_eq vExpr hVEq]
              cases hD1 : vPre.drop (vPre.length - 1) with
              | nil => rw [hD1] at hLast; simp at hLast
              | cons st rest =>
                  cases rest with
                  | cons _ _ => rw [hD1] at hLast; simp at hLast
                  | nil =>
                      cases st <;> try (rw [hD1] at hLast; simp at hLast; done)
                      case ite cond tBr eBr =>
                        cases cond <;> try (rw [hD1] at hLast; simp at hLast; done)
                        case lt eIn lim =>
                          rcases tBr with _ | ⟨asgn, _ | _⟩ <;> try (rw [hD1] at hLast; simp at hLast; done)
                          cases asgn <;> try (rw [hD1] at hLast; simp at hLast; done)
                          case assignVar dst eIn2 =>
                            rcases eBr with _ | ⟨pStmt, _ | _⟩ <;> try (rw [hD1] at hLast; simp at hLast; done)
                            rw [hD1] at hLast
                            dsimp only at hLast
                            generalize hPr : (if 1 ≤ (vPre.take (vPre.length - 1)).length then _ else _) = pr at hLast
                            have hInitEq : vPre.take (vPre.length - 1) =
                                if pr.2 then pr.1 ++ [.letVar dest (.literal 0)] else pr.1 := by
                              rw [← hPr]
                              by_cases h1 : 1 ≤ (vPre.take (vPre.length - 1)).length
                              · simp only [h1, ↓reduceIte]
                                cases hDD : (vPre.take (vPre.length - 1)).drop ((vPre.take (vPre.length - 1)).length - 1) with
                                | nil => simp only [Bool.false_eq_true, ↓reduceIte]
                                | cons s rs =>
                                    cases rs with
                                    | cons _ _ => simp only [Bool.false_eq_true, ↓reduceIte]
                                    | nil =>
                                        cases s with
                                        | letVar dt z =>
                                            by_cases h2 : dt = dest ∧ exprEq z (.literal 0) = true
                                            · simp [h2]
                                              rw [h2.1, exprEq_eq z h2.2] at hDD
                                              simpa using split_take_drop_last h1 hDD
                                            · simp [h2]
                                        | _ => simp only [Bool.false_eq_true, ↓reduceIte]
                              · simp only [h1, ↓reduceIte, Bool.false_eq_true]
                            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hLast
                            rcases hLast with ⟨⟨⟨⟨⟨hDst, hE2⟩, hLim⟩, hP⟩, hFree⟩, hRec⟩
                            rw [hDst, ← exprEq_eq eIn hE2, exprEq_eq lim hLim] at hD1
                            have hVPreEq := split_take_drop_last hLen1 hD1
                            rw [hInitEq] at hVPreEq
                            rw [hVPreEq]
                            exact (verifyExpr_castEnum_sound (fun n h => by rw [h] at hNotB; cases hNotB) hMaxLt hCl (isPanicStmtBool_sound hP)
                              (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                argCert inUnchecked lmap fuel sArg pr.1 [eIn] false hRaw hAss hRec)).2
                              dest pr.2 (LocalBindings.disjointTarget_sound hDisj)
                              (fun ht => hFree.elim (fun hf => by rw [ht] at hf; cases hf) id)
  | .condPure condCert thenCert elseCert, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case cond condE thenE elseE =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try (simp at hVer; done)
        cases vExpr <;> try (simp at hVer; done)
        case ite vCond vThen vElse =>
          simp only [Bool.and_eq_true] at hVer
          rcases hVer with ⟨⟨⟨⟨hPT, hPE⟩, hC⟩, hT⟩, hE⟩
          exact verifyExpr_condPure_sound hPT hPE
            (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
              condCert inUnchecked lmap fuel condE vPre [vCond] false
              (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.1 hC)
            (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
              thenCert inUnchecked lmap fuel thenE [] [vThen] false
              (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.2.1 hT)
            (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
              elseCert inUnchecked lmap fuel elseE [] [vElse] false
              (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.2.2 hE)
  | .condBranch condCert thenCert elseCert destTmp, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case cond condE thenE elseE =>
        rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
        simp only [Bool.and_eq_true] at hVer
        rcases hVer with ⟨⟨⟨hDisj, hVEq⟩, hLen1⟩, hLast⟩
        simp only [decide_eq_true_eq] at hLen1
        rw [exprEq_eq vExpr hVEq]
        cases hD1 : vPre.drop (vPre.length - 1) with
        | nil => rw [hD1] at hLast; simp at hLast
        | cons st rest =>
            cases rest with
            | cons _ _ => rw [hD1] at hLast; simp at hLast
            | nil =>
                cases st <;> try (rw [hD1] at hLast; simp at hLast; done)
                case ite vCond tBr eBr =>
                  rw [hD1] at hLast
                  dsimp only at hLast
                  generalize hPr : (if decide (1 ≤ (vPre.take (vPre.length - 1)).length) then _ else _) = pr at hLast
                  have hInitEq := split_zero_let_prefix_eq (vPre.take (vPre.length - 1)) destTmp pr hPr.symm
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hLast
                  rcases hLast with ⟨⟨⟨hFree, hLenT⟩, hLenE⟩, hBr⟩
                  cases hDT : tBr.drop (tBr.length - 1) with
                  | nil => rw [hDT] at hBr; simp at hBr
                  | cons sT rT =>
                      cases rT with
                      | cons _ _ => rw [hDT] at hBr; simp at hBr
                      | nil =>
                          cases sT <;> try (rw [hDT] at hBr; simp at hBr; done)
                          case assignVar dtT vThen =>
                            cases hDE : eBr.drop (eBr.length - 1) with
                            | nil => rw [hDT, hDE] at hBr; simp at hBr
                            | cons sE rE =>
                                cases rE with
                                | cons _ _ => rw [hDT, hDE] at hBr; simp at hBr
                                | nil =>
                                    cases sE <;> try (rw [hDT, hDE] at hBr; simp at hBr; done)
                                    case assignVar dtE vElse =>
                                      rw [hDT, hDE] at hBr
                                      simp only [Bool.and_eq_true, beq_iff_eq] at hBr
                                      rcases hBr with ⟨⟨⟨⟨hDtT, hDtE⟩, hC⟩, hT⟩, hE⟩
                                      rw [hDtT] at hDT; rw [hDtE] at hDE
                                      rw [split_take_drop_last hLenT hDT, split_take_drop_last hLenE hDE] at hD1
                                      have hVPreEq := split_take_drop_last hLen1 hD1
                                      rw [hInitEq] at hVPreEq
                                      rw [hVPreEq]
                                      exact verifyExpr_condBranch_sound
                                        (LocalBindings.disjointTarget_sound hDisj)
                                        (fun ht => hFree.elim (fun hf => by rw [ht] at hf; cases hf) id)
                                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                          condCert inUnchecked lmap fuel condE _ [vCond] false
                                          (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.1 hC)
                                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                          thenCert inUnchecked lmap fuel thenE _ [vThen] false
                                          (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.2.1 hT)
                                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                          elseCert inUnchecked lmap fuel elseE _ [vElse] false
                                          (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.2.2 hE)
  | .internalCall argCerts calleeParamVerNames calleeRetVerNames bodyCert,
    inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      simp only [Bool.and_eq_true] at hVer
      rcases hVer with ⟨_, hBody⟩
      cases fuel with
      | zero => cases hBody
      | succ fuel' =>
          cases sExpr <;> try cases hBody
          case internalCall callee args retTys =>
            dsimp only at hBody
            cases hFind : c.findFn? callee with
            | none => rw [hFind] at hBody; simp at hBody
            | some calleeFn =>
                rw [hFind] at hBody
                dsimp only at hBody
                cases hPrep : prepareModifiedBody c calleeFn.modifiers calleeFn.body with
                | none => rw [hPrep] at hBody; simp at hBody
                | some pair =>
                    rcases pair with ⟨outerStmts, innerBody?⟩
                    rw [hPrep] at hBody
                    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', anyUpTo_eq_true_iff] at hBody
                    rcases hBody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hVExprs, hRetTys⟩, hRetLen⟩, hParamLen⟩, hArgsLen⟩,
                      hNoDup⟩, hFrameDisj⟩, hNoRetO⟩, hNoRetI⟩, hRetsOk⟩, i, _, hSplit⟩
                    rw [exprListEq_eq vExprs hVExprs]
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hSplit
                    rcases hSplit with ⟨hInitLen, hWritesDisj, hExt⟩
                    cases hInit : extractCalleeInitArgExprs? calleeFn.params args
                        calleeRetVerNames calleeParamVerNames
                        ((vPre.drop i).take (calleeRetVerNames ++ calleeParamVerNames).length) with
                    | none => rw [hInit] at hExt; simp at hExt
                    | some expectedArgExprs =>
                        rw [hInit] at hExt
                        simp only [Bool.and_eq_true] at hExt
                        rcases hExt with ⟨hArgsOk, hStmt⟩
                        cases hBodyVer : verifyStmtCertWithFields fields c errs rawField false innerBody?
                                (LocalBindings.buildParamsBindings
                                  (LocalBindings.buildParamsBindings [] calleeFn.returns calleeRetVerNames)
                                  calleeFn.params calleeParamVerNames)
                                fuel' outerStmts
                                ((vPre.drop i).drop (calleeRetVerNames ++ calleeParamVerNames).length) bodyCert with
                            | none => rw [hBodyVer] at hStmt; simp at hStmt
                            | some calleeLmapOut =>
                                rw [hBodyVer] at hStmt
                                have hPreSplit : vPre = vPre.take i ++
                                    (vPre.drop i).take (calleeRetVerNames ++ calleeParamVerNames).length ++
                                    (vPre.drop i).drop (calleeRetVerNames ++ calleeParamVerNames).length := by
                                  rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
                                rw [hPreSplit]
                                exact verifyExpr_internalCall_sound hFind hPrep (solTypeList_beq_eq hRetTys) hRetLen hParamLen hArgsLen
                                  hNoDup hFrameDisj hNoRetO (by cases innerBody? <;> simpa using hNoRetI) hRetsOk hWritesDisj hInit
                                  (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                                    argCerts inUnchecked lmap (fuel' + 1) args (vPre.take i) expectedArgExprs
                                    (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.1 hArgsOk)
                                  (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                    bodyCert false innerBody? _ calleeLmapOut fuel' outerStmts _
                                    (fun h => hRaw (by simp [certUsesRawStorageExpr, h])) hAss.2 hBodyVer)
                                  hStmt
  | .assumedExpr tag argCerts certPre certExprs, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      cases sExpr <;> try cases hVer
      case assumedExpr tag' args retTys =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Option.isSome_iff_exists] at hVer
        rcases hVer with ⟨hLeft, hDropEq, ⟨vArgExprs, hArgsVer⟩⟩
        rcases hLeft with ⟨⟨⟨⟨⟨_, hTag⟩, _⟩, hVExprs⟩, hLen⟩, _⟩
        have hTagEq := assumedTag_beq_eq hTag
        subst hTagEq
        rw [exprListEq_eq vExprs hVExprs]
        have hPreSplit : vPre = vPre.take (vPre.length - certPre.length) ++ certPre := by
          conv => rhs; arg 2; rw [← stmtListEq_eq _ hDropEq]
          exact (List.take_append_drop (vPre.length - certPre.length) vPre).symm
        rw [hPreSplit]
        rcases hAss.2 lmap.toLocalMap retTys hLen with ⟨hAssRef, hMeta⟩
        exact verifyExpr_assumedExpr_sound hLen
          (verifyExprCertListWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            argCerts inUnchecked lmap fuel args _ vArgExprs hRaw hAss.1 hArgsVer)
          hAssRef hMeta
  | .withDeadTempLet tmpName rhs inner, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hVer
      rcases hVer with ⟨hDisj, hP1 | hP2⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hP1
        rcases hP1 with ⟨⟨hVEq, hLen1⟩, hLast⟩
        cases hD1 : vPre.drop (vPre.length - 1) with
        | nil => rw [hD1] at hLast; simp at hLast
        | cons st rest =>
            cases rest with
            | cons _ _ => rw [hD1] at hLast; simp at hLast
            | nil =>
                cases st <;> try (rw [hD1] at hLast; simp at hLast; done)
                case letVar tn rhs' =>
                  rw [hD1] at hLast
                  simp only [Bool.and_eq_true, beq_iff_eq] at hLast
                  rcases hLast with ⟨⟨hTn, hRhsEq⟩, hRec⟩
                  rw [hTn, exprEq_eq rhs' hRhsEq] at hD1
                  exact verifyExpr_withDeadTempLet_sound (LocalBindings.disjointTarget_sound hDisj)
                    (Or.inl ⟨exprEq_eq vExpr hVEq, hLen1, hD1,
                      verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        inner inUnchecked lmap fuel sExpr _ [rhs] false hRaw hAss hRec⟩)
      · cases vPre with
        | nil => cases hP2
        | cons st innerPre =>
            cases st <;> try cases hP2
            case letVar tn rhs' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hP2
              rcases hP2 with ⟨⟨⟨hTn, hRhsEq⟩, hEv⟩, hRec⟩
              exact verifyExpr_withDeadTempLet_sound (LocalBindings.disjointTarget_sound hDisj)
                (Or.inr ⟨innerPre, by rw [hTn, exprEq_eq rhs' hRhsEq], hEv,
                  verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                    inner inUnchecked lmap fuel sExpr innerPre [vExpr] false hRaw hAss hRec⟩)
  | .inlinedCall inner, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, isMulti, hRaw, hAss,
    hVer => by
      unfold verifyExprCoreWithFields at hVer
      rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> cases sExpr <;> try (simp at hVer; done)
      case cons.nil.internalCall f args retTys =>
        dsimp only at hVer
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hVer
        obtain ⟨⟨hU, hF⟩, hRest⟩ := hVer
        subst hU
        cases hFind : c.findFn? f with
        | none => rw [hFind] at hRest; cases hRest
        | some fn =>
          rw [hFind] at hRest
          dsimp only at hRest
          cases hσ : Inline.paramSubstOf fn.params args with
          | none => rw [hσ] at hRest; cases hRest
          | some σ =>
            rw [hσ] at hRest
            dsimp only at hRest
            cases hInl : Inline.inlineCallee fn σ with
            | none => rw [hInl] at hRest; cases hRest
            | some e' =>
              rw [hInl] at hRest
              dsimp only at hRest
              simp only [Bool.and_eq_true] at hRest
              obtain ⟨⟨hOk, hCl⟩, hRec⟩ := hRest
              exact verifyExpr_inlinedCall_sound hFind hσ hInl hOk hCl hF
                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  inner false lmap fuel e' vPre [vExpr] isMulti hRaw hAss hRec)
  | .cleaned ty inner, inUnchecked, lmap, fuel, sExpr, vPre, vExprs, _, hRaw, hAss, hVer => by
      unfold verifyExprCoreWithFields at hVer
      rcases vExprs with _ | ⟨vExpr, _ | _⟩ <;> try cases hVer
      simp only [Bool.and_eq_true, anyList_eq_true_iff] at hVer
      obtain ⟨hAC, v, _, hEq, hRec⟩ := hVer
      exact verifyExpr_cleaned_sound hAC hEq
        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
          inner inUnchecked lmap fuel sExpr vPre [v] false hRaw hAss hRec)

theorem verifyExprCertListWithFields_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (rawField : String) (initialWorld : Verity.ContractState)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle) :
    ∀ (certs : ExprCertList) (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
      (es : List SolExpr) (vArgsPre : List Stmt) (vArgExprs : List Expr),
      (certUsesRawStorageExprList certs = true → HasRawStorageField fields rawField) →
      AssumedConsistentExprList assumed c errs oracle fields initialWorld certs →
      verifyExprCertListWithFields fields c errs rawField inUnchecked lmap fuel es vArgsPre certs = some vArgExprs →
      ExprListSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld es vArgsPre vArgExprs
  | .nil, inUnchecked, lmap, fuel, es, vArgsPre, vArgExprs, _, _, hVer => by
      unfold verifyExprCertListWithFields at hVer
      split at hVer
      · rename_i hE
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hE
        injection hVer with hV; subst hV; rw [hE.1, hE.2]
        exact exprListSound_nil fields c oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
      · cases hVer
  | .cons hd tl, inUnchecked, lmap, fuel, es, vArgsPre, vArgExprs, hRaw, hAss, hVer => by
      unfold verifyExprCertListWithFields at hVer
      cases es with
      | nil => cases hVer
      | cons e rest =>
          rcases findSomeUpTo_eq_some hVer with ⟨i, _, hList⟩
          rcases findSomeList_eq_some hList with ⟨cand, _, hCand⟩
          split at hCand
          · rename_i hCond
            simp only [Bool.and_eq_true] at hCond
            cases hTl : verifyExprCertListWithFields fields c errs rawField inUnchecked lmap fuel rest (vArgsPre.drop i) tl with
            | none => rw [hTl] at hCand; simp at hCand
            | some tailExprs =>
                rw [hTl] at hCand
                injection hCand with hEq; subst hEq
                rw [← List.take_append_drop i vArgsPre]
                exact exprListSound_cons hCond.1
                  (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                    hd inUnchecked lmap fuel e (vArgsPre.take i) [cand] false
                    (fun h => hRaw (by simp [certUsesRawStorageExprList, h])) hAss.1 hCond.2)
                  (verifyExprCertListWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                    tl inUnchecked lmap fuel rest (vArgsPre.drop i) tailExprs
                    (fun h => hRaw (by simp [certUsesRawStorageExprList, h])) hAss.2 hTl)
          · cases hCand

theorem checkExprCertListExplicit_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (rawField : String) (initialWorld : Verity.ContractState)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle) :
    ∀ (certs : ExprCertList) (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
      (es : List SolExpr) (vArgsPre : List Stmt) (vArgExprs : List Expr),
      (certUsesRawStorageExprList certs = true → HasRawStorageField fields rawField) →
      AssumedConsistentExprList assumed c errs oracle fields initialWorld certs →
      checkExprCertListExplicit fields c errs rawField inUnchecked lmap fuel es vArgsPre vArgExprs certs = true →
      ExprListSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld es vArgsPre vArgExprs
  | .nil, inUnchecked, lmap, fuel, es, vArgsPre, vArgExprs, _, _, hVer => by
      unfold checkExprCertListExplicit at hVer
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hVer
      rw [hVer.1.1, hVer.1.2, hVer.2]
      exact exprListSound_nil fields c oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld
  | .cons hd tl, inUnchecked, lmap, fuel, es, vArgsPre, vArgExprs, hRaw, hAss, hVer => by
      unfold checkExprCertListExplicit at hVer
      cases es <;> cases vArgExprs <;> try cases hVer
      case cons.cons e rest vE vRest =>
        rw [anyUpTo_eq_true_iff] at hVer
        rcases hVer with ⟨i, _, hBody⟩
        simp only [Bool.and_eq_true] at hBody
        rcases hBody with ⟨⟨hPres, hHd⟩, hTl⟩
        rw [← List.take_append_drop i vArgsPre]
        exact exprListSound_cons hPres
          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            hd inUnchecked lmap fuel e (vArgsPre.take i) [vE] false
            (fun h => hRaw (by simp [certUsesRawStorageExprList, h])) hAss.1 hHd)
          (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
            tl inUnchecked lmap fuel rest (vArgsPre.drop i) vRest
            (fun h => hRaw (by simp [certUsesRawStorageExprList, h])) hAss.2 hTl)

theorem verifyStmtCertWithFields_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (rawField : String) (initialWorld : Verity.ContractState)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle) :
    ∀ (cert : StmtCert) (inUnchecked : Bool) (innerBody : Option (List SolStmt))
      (lmapIn lmapOut : LocalBindings) (fuel : Nat)
      (sStmts : List SolStmt) (vStmts : List Stmt),
      (certUsesRawStorageStmt cert = true → HasRawStorageField fields rawField) →
      AssumedConsistentStmt assumed c errs oracle fields initialWorld cert →
      verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel sStmts vStmts cert = some lmapOut →
      StmtSliceSound fields c errs oracle assumed inUnchecked innerBody
        lmapIn.toLocalMap lmapOut.toLocalMap fuel initialWorld sStmts vStmts
  | .nil, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, _, _, hVer => by
      unfold verifyStmtCertWithFields at hVer
      split at hVer
      · rename_i hE
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hE
        injection hVer with hEq; subst hEq; rw [hE.1, hE.2]
        exact verifyStmt_nil_sound fields c oracle assumed inUnchecked innerBody lmapIn.toLocalMap fuel initialWorld
      · cases hVer
  | .seq headCert tailCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases findSomeUpTo_eq_some hVer with ⟨i, _, hJ⟩
      rcases findSomeUpTo_eq_some hJ with ⟨j, _, hBody⟩
      cases hHd : verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel
          (sStmts.take i) (vStmts.take j) headCert with
      | none => rw [hHd] at hBody; simp at hBody
      | some lmapMid =>
          rw [hHd] at hBody
          rw [← List.take_append_drop i sStmts, ← List.take_append_drop j vStmts]
          exact verifyStmt_seq_sound
            (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
              headCert inUnchecked innerBody lmapIn lmapMid fuel _ _
              (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.1 hHd)
            (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
              tailCert inUnchecked innerBody lmapMid lmapOut fuel _ _
              (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2 hBody)
  | .skip, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, _, _, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      dsimp only at hVer
      split at hVer
      · rename_i hE
        rw [List.isEmpty_iff] at hE; subst hE; injection hVer with hEq; subst hEq
        exact verifyStmt_skip_sound fields c oracle assumed inUnchecked innerBody lmapIn.toLocalMap fuel initialWorld
      · cases hVer
  | .block inner, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case block ss =>
        try dsimp only at hVer
        cases hIn : verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel ss vStmts inner with
        | none => rw [hIn] at hVer; simp at hVer
        | some lmapInner =>
            rw [hIn] at hVer; injection hVer with hEq; subst hEq
            exact verifyStmt_block_sound
              (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                inner inUnchecked innerBody lmapIn lmapInner fuel ss vStmts hRaw hAss hIn)
  | .uncheckedBlock inner, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case uncheckedBlock ss =>
        try dsimp only at hVer
        cases hIn : verifyStmtCertWithFields fields c errs rawField true innerBody lmapIn fuel ss vStmts inner with
        | none => rw [hIn] at hVer; simp at hVer
        | some lmapInner =>
            rw [hIn] at hVer; injection hVer with hEq; subst hEq
            exact verifyStmt_uncheckedBlock_sound
              (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                inner true innerBody lmapIn lmapInner fuel ss vStmts hRaw hAss hIn)
  | .declLocalNone verName, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, _, _, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case declLocal solName ty initOpt =>
        try dsimp only at hVer
        cases initOpt <;> try (simp at hVer; done)
        rcases vStmts with _ | ⟨vst, _ | _⟩ <;> try (simp at hVer; done)
        cases vst <;> try (simp at hVer; done)
        case letVar vn z =>
          try dsimp only at hVer
          split at hVer
          · rename_i hC
            simp only [Bool.and_eq_true, beq_iff_eq] at hC
            injection hVer with hEq; subst hEq
            rw [hC.1.1, exprEq_eq z hC.1.2]
            exact verifyStmt_declLocalNone_sound hC.2
          · cases hVer
  | .declLocalSome verName initCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case declLocal solName ty initOpt =>
        try dsimp only at hVer
        cases initOpt <;> try (simp at hVer; done)
        case some initExpr =>
          try dsimp only at hVer
          split at hVer
          · rename_i hDL
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hDL
            cases hD1 : vStmts.drop (vStmts.length - 1) with
            | nil => rw [hD1] at hVer; simp at hVer
            | cons vst rest =>
                cases rest with
                | cons _ _ => rw [hD1] at hVer; simp at hVer
                | nil =>
                    cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                    case letVar vn vExpr =>
                      rw [hD1] at hVer
                      dsimp only at hVer
                      split at hVer
                      · rename_i hVn
                        simp only [beq_iff_eq] at hVn
                        rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                        subst hEq
                        rw [anyList_eq_true_iff] at hOk
                        rcases hOk with ⟨vInit, _, hB⟩
                        simp only [Bool.and_eq_true] at hB
                        rw [hVn] at hD1
                        rw [split_take_drop_last hDL.2 hD1]
                        exact verifyStmt_declLocalSome_sound hDL.1 hB.1
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            initCert inUnchecked lmapIn fuel initExpr _ [vInit] false hRaw hAss hB.2)
                      · cases hVer
          · cases hVer
  | .assignLocal verName rhsCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case assignLocal solName ty rhs =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPre
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case assignVar vn vExpr =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    split at hVer
                    · rename_i hVn
                      simp only [beq_iff_eq] at hVn
                      rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                      subst hEq
                      rw [anyList_eq_true_iff] at hOk
                      rcases hOk with ⟨vRhs, _, hB⟩
                      simp only [Bool.and_eq_true] at hB
                      rw [hVn] at hD1
                      rw [split_take_drop_last hPre.2 hD1]
                      exact verifyStmt_assignLocal_sound hPre.1.1 hPre.1.2 hB.1
                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                          rhsCert inUnchecked lmapIn fuel rhs _ [vRhs] false hRaw hAss hB.2)
                    · cases hVer
        · cases hVer
  | .assignTuple verNames rhsCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case assignTuple solNames rhs =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true] at hPre
          split at hVer
          · rename_i hLen
            try dsimp only at hVer
            split at hVer
            · rename_i vExprs _
              split at hVer
              · rename_i hOk
                injection hVer with hEq; subst hEq
                simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                rcases hOk with ⟨⟨⟨hVLen, hTailEq⟩, hFree⟩, hMulti⟩
                have hSplit : vStmts = vStmts.take (vStmts.length - (verNames.filter Option.isSome).length) ++
                    zipTupleAssignStmts verNames vExprs := by
                  rw [← stmtListEq_eq _ hTailEq, List.take_append_drop]
                rw [hSplit]
                exact verifyStmt_assignTuple_sound hPre.1 hPre.2 hVLen hFree
                  (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                    rhsCert inUnchecked lmapIn fuel rhs _ vExprs true hRaw hAss hMulti)
              · cases hVer
            · cases hVer
          · cases hVer
        · cases hVer
  | .storageWriteUnpacked slotCert valCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case storageWrite slotSol packed ty rhs =>
        try dsimp only at hVer
        cases packed <;> try (simp at hVer; done)
        dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case setStorageArrayElement rf vSlotExpr vValExpr =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    simp only [Bool.and_eq_true, beq_iff_eq, anyUpTo_eq_true_iff] at hOk
                    rcases hOk with ⟨hRf, i, _, hBody⟩
                    rw [hRf] at hD1
                    simp only [Bool.and_eq_true, anyList_eq_true_iff] at hBody
                    rcases hBody with ⟨⟨hPres, hSlot⟩, vRawVal, _, hValB⟩
                    have hSplit : vStmts =
                        ((vStmts.take (vStmts.length - 1)).take i ++ (vStmts.take (vStmts.length - 1)).drop i) ++
                        [.setStorageArrayElement rawField vSlotExpr vValExpr] := by
                      rw [List.take_append_drop]; exact split_take_drop_last hLen1 hD1
                    rw [hSplit]
                    have hRawF := hRaw (by simp [certUsesRawStorageStmt])
                    exact verifyStmt_storageWriteUnpacked_sound hRawF hPres hValB.1
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        slotCert inUnchecked lmapIn fuel slotSol _ [vSlotExpr] false (fun _ => hRawF) hAss.1 hSlot)
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        valCert inUnchecked lmapIn fuel rhs _ [vRawVal] false (fun _ => hRawF) hAss.2 hValB.2)
        · cases hVer
  | .directStorageWrite fieldName valCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel,
    sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case storageWrite slotSol packed ty rhs =>
        cases slotSol <;> try (simp at hVer; done)
        case topSlot slotConst slotTy =>
          dsimp only at hVer
          split at hVer
          · rename_i hCond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
            rcases hCond with ⟨⟨hTyB, hFieldOk⟩, hLen1⟩
            have hTyEq : slotTy = ty := solType_beq_eq hTyB
            subst hTyEq
            cases hD1 : vStmts.drop (vStmts.length - 1) with
            | nil => rw [hD1] at hVer; simp at hVer
            | cons vst rest =>
                cases rest with
                | cons _ _ => rw [hD1] at hVer; simp at hVer
                | nil =>
                    cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                    case setStorage fn vValExpr =>
                      rw [hD1] at hVer
                      dsimp only at hVer
                      rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                      subst hEq
                      simp only [Bool.and_eq_true, beq_iff_eq, anyList_eq_true_iff] at hOk
                      rcases hOk with ⟨hFn, vRawVal, _, hValB⟩
                      subst hFn
                      rw [split_take_drop_last hLen1 hD1]
                      exact verifyStmt_directStorageWrite_sound hFieldOk hValB.1
                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField
                          initialWorld hK hM valCert inUnchecked lmapIn fuel rhs _ [vRawVal] false
                          (fun h => hRaw (by simp only [certUsesRawStorageStmt, h])) hAss hValB.2)
          · cases hVer
  | .storageWritePacked slotCert valCert slotTmp curTmp offsetZeroSimplified,
    inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      have hSW : ∃ slotSol pb ty rhs, sStmts = [.storageWrite slotSol (some pb) ty rhs] := by
        cases sStmts with
        | nil => cases hVer
        | cons st rest =>
            cases rest with
            | cons _ _ =>
                cases st <;> try (dsimp only at hVer; cases hVer; done)
                case storageWrite _ pk _ _ => cases pk <;> (dsimp only at hVer; cases hVer)
            | nil =>
                cases st <;> try (dsimp only at hVer; cases hVer; done)
                case storageWrite slotSol packed ty rhs =>
                  cases packed with
                  | none => dsimp only at hVer; cases hVer
                  | some pb => exact ⟨slotSol, pb, ty, rhs, rfl⟩
      rcases hSW with ⟨slotSol, pb, ty, rhs, rfl⟩
      dsimp only at hVer
      ·
          split at hVer
          · cases hVer
          rename_i hValidNotFalse
          have hValid : Denote.packedBitsValid pb = true := by
            cases hV : Denote.packedBitsValid pb with
            | true => rfl
            | false => exfalso; apply hValidNotFalse; simp [hV]
          try dsimp only at hVer
          rcases ite_some_eq_some hVer with ⟨hOk32, hEq⟩
          subst hEq
          ·
            have hRawF := hRaw (by simp [certUsesRawStorageStmt])
            simp only [Bool.or_eq_true] at hOk32
            rcases hOk32 with hOk3 | hOk2
            · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk3
              rcases hOk3 with ⟨⟨⟨⟨hLen3, hNe⟩, hDisjS⟩, hDisjC⟩, hD3B⟩
              cases hD3 : vStmts.drop (vStmts.length - 3) with
              | nil => rw [hD3] at hD3B; simp at hD3B
              | cons s1 r1 =>
                  rcases r1 with _ | ⟨s2, _ | ⟨s3, _ | _⟩⟩ <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                  cases s1 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                  case letVar st1 vSlotExpr =>
                    try dsimp only at hVer
                    cases s2 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                    case letVar ct1 rhs2 =>
                      try dsimp only at hVer
                      cases rhs2 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                      case storageArrayElement rf1 lv2 =>
                        try dsimp only at hVer
                        cases lv2 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                        case localVar st2 =>
                          try dsimp only at hVer
                          cases s3 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                          case setStorageArrayElement rf2 lv3 spliceExpr =>
                            try dsimp only at hVer
                            cases lv3 <;> try (rw [hD3] at hD3B; simp at hD3B; done)
                            case localVar st3 =>
                              try dsimp only at hVer
                              rw [hD3] at hD3B
                              simp only [Bool.and_eq_true, beq_iff_eq] at hD3B
                              rcases hD3B with ⟨⟨⟨⟨⟨⟨hSt1, hSt2⟩, hSt3⟩, hCt1⟩, hRf1⟩, hRf2⟩, hValC⟩
                              split at hValC
                              · cases hValC
                              rename_i vValExpr _
                              simp only [Bool.and_eq_true, anyUpTo_eq_true_iff] at hValC
                              rcases hValC with ⟨⟨⟨hSpl, hIndS⟩, hIndC⟩, i, _, hBody⟩
                              simp only [Bool.and_eq_true, anyList_eq_true_iff] at hBody
                              rcases hBody with ⟨⟨hPres, hSlot⟩, vRawVal, _, hValB⟩
                              rw [hSt1, hSt2, hSt3, hCt1, hRf1, hRf2] at hD3
                              have hSplit : vStmts =
                                  ((vStmts.take (vStmts.length - 3)).take i ++ (vStmts.take (vStmts.length - 3)).drop i) ++
                                  [.letVar slotTmp vSlotExpr,
                                   .letVar curTmp (.storageArrayElement rawField (.localVar slotTmp)),
                                   .setStorageArrayElement rawField (.localVar slotTmp) spliceExpr] := by
                                rw [List.take_append_drop]; exact split_take_drop_last3 hLen3 hD3
                              rw [hSplit]
                              exact verifyStmt_storageWritePacked_sound hRawF hValid hSpl hPres hValB.1
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  slotCert inUnchecked lmapIn fuel slotSol _ [vSlotExpr] false (fun _ => hRawF) hAss.1 hSlot)
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  valCert inUnchecked lmapIn fuel rhs _ [vRawVal] false (fun _ => hRawF) hAss.2 hValB.2)
                                (Or.inl ⟨rfl, hNe, hDisjS, hDisjC, hIndS, hIndC⟩)
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk2
              rcases hOk2 with ⟨⟨⟨_, hLen2⟩, hDisjC⟩, hD2B⟩
              cases hD2 : vStmts.drop (vStmts.length - 2) with
              | nil => rw [hD2] at hD2B; simp at hD2B
              | cons s1 r1 =>
                  rcases r1 with _ | ⟨s2, _ | _⟩ <;> try (rw [hD2] at hD2B; simp at hD2B; done)
                  cases s1 <;> try (rw [hD2] at hD2B; simp at hD2B; done)
                  case letVar ct1 rhs1 =>
                    try dsimp only at hVer
                    cases rhs1 <;> try (rw [hD2] at hD2B; simp at hD2B; done)
                    case storageArrayElement rf1 vSlotExpr =>
                      try dsimp only at hVer
                      cases s2 <;> try (rw [hD2] at hD2B; simp at hD2B; done)
                      case setStorageArrayElement rf2 vSlotExpr2 spliceExpr =>
                        try dsimp only at hVer
                        rw [hD2] at hD2B
                        simp only [Bool.and_eq_true, beq_iff_eq] at hD2B
                        rcases hD2B with ⟨⟨⟨⟨⟨hCt1, hRf1⟩, hRf2⟩, hSlotEq⟩, hIndSlot⟩, hValC⟩
                        split at hValC
                        · cases hValC
                        rename_i vValExpr _
                        simp only [Bool.and_eq_true, anyUpTo_eq_true_iff] at hValC
                        rcases hValC with ⟨⟨hSpl, hIndVal⟩, i, _, hBody⟩
                        simp only [Bool.and_eq_true, anyList_eq_true_iff] at hBody
                        rcases hBody with ⟨⟨hPres, hSlot⟩, vRawVal, _, hValB⟩
                        rw [hCt1, hRf1, hRf2, ← exprEq_eq vSlotExpr hSlotEq] at hD2
                        have hSplit : vStmts =
                            ((vStmts.take (vStmts.length - 2)).take i ++ (vStmts.take (vStmts.length - 2)).drop i) ++
                            [.letVar curTmp (.storageArrayElement rawField vSlotExpr),
                             .setStorageArrayElement rawField vSlotExpr spliceExpr] := by
                          rw [List.take_append_drop]; exact split_take_drop_last2 hLen2 hD2
                        rw [hSplit]
                        exact verifyStmt_storageWritePacked_sound (slotTmp := slotTmp) hRawF hValid hSpl hPres hValB.1
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            slotCert inUnchecked lmapIn fuel slotSol _ [vSlotExpr] false (fun _ => hRawF) hAss.1 hSlot)
                          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                            valCert inUnchecked lmapIn fuel rhs _ [vRawVal] false (fun _ => hRawF) hAss.2 hValB.2)
                          (Or.inr ⟨rfl, hDisjC, hIndSlot, hIndVal⟩)
  | .ifStmt condCert thenCert elseCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case ifStmt cond thenBr elseBr =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case ite vCondExpr vThen vElse =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    split at hVer
                    · rename_i hCond
                      cases hT : verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel thenBr vThen thenCert with
                      | none => rw [hT] at hVer; simp at hVer
                      | some lmapThen =>
                          cases hE : verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel elseBr vElse elseCert with
                          | none => rw [hT, hE] at hVer; cases hVer
                          | some lmapElse =>
                              rw [hT, hE] at hVer; injection hVer with hEq; subst hEq
                              rw [split_take_drop_last hLen1 hD1]
                              exact verifyStmt_ifStmt_sound
                                (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false
                                  (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.1 hCond)
                                (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  thenCert inUnchecked innerBody lmapIn lmapThen fuel thenBr vThen
                                  (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2.1 hT)
                                (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                                  elseCert inUnchecked innerBody lmapIn lmapElse fuel elseBr vElse
                                  (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2.2 hE)
                    · cases hVer
        · cases hVer
  | .reqString condCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case reqString cond msg =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case require vCondExpr msg' =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                    rw [← hOk.1] at hD1
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_reqString_sound
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false hRaw hAss hOk.2)
        · cases hVer
  | .reqEmptyIte condCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case reqEmpty cond =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case ite vCondExpr tBr eBr =>
                    rcases tBr with _ | ⟨_, _⟩ <;> try (rw [hD1] at hVer; simp at hVer; done)
                    rcases eBr with _ | ⟨rs, _ | ⟨_, _⟩⟩ <;> try (rw [hD1] at hVer; simp at hVer; done)
                    cases rs <;> try (rw [hD1] at hVer; simp at hVer; done)
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_reqEmptyIte_sound
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false hRaw hAss hOk)
        · cases hVer
  | .revertEmpty, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case reqEmpty cond =>
        cases cond <;> try (simp at hVer; done)
        case lit w ty =>
          cases ty <;> try (simp at hVer; done)
          rcases vStmts with _ | ⟨vs, _ | _⟩ <;> try (simp at hVer; done)
          cases vs <;> try (simp at hVer; done)
          simp only [beq_iff_eq] at hVer
          split at hVer
          · rename_i hw
            cases hVer
            exact verifyStmt_revertEmpty_sound hw
          · cases hVer
  | .reqErrorIte condCert argCerts, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case reqError cond errName args =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPre
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case ite vCondExpr tBr elseBr =>
                    rcases tBr with _ | ⟨_, _⟩ <;> try (rw [hD1] at hVer; simp at hVer; done)
                    rcases elseBr with _ | ⟨revSt, _ | ⟨_, _⟩⟩ <;>
                      try (rw [hD1] at hVer; simp at hVer; done)
                    cases revSt <;> try (rw [hD1] at hVer; simp at hVer; done)
                    case revertError errName' vArgExprs =>
                      rw [hD1] at hVer
                      dsimp only at hVer
                      rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                      subst hEq
                      simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                      rw [← hOk.1.1] at hD1
                      rw [split_take_drop_last hPre.2 hD1]
                      exact verifyStmt_reqErrorIte_sound hPre.1.1 hPre.1.2
                        (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                          condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false
                          (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.1 hOk.1.2)
                        (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                          argCerts inUnchecked lmapIn fuel args [] vArgExprs
                          (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2 hOk.2)
        · cases hVer
  | .reqErrorDirect condCert argCerts, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case reqError cond errName args =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPre
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case requireError vCondExpr errName' vArgExprs =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                    rw [← hOk.1.1] at hD1
                    rw [split_take_drop_last hPre.2 hD1]
                    exact verifyStmt_reqErrorDirect_sound hPre.1.1 hPre.1.2
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false
                        (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.1 hOk.1.2)
                      (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                        argCerts inUnchecked lmapIn fuel args [] vArgExprs
                        (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2 hOk.2)
        · cases hVer
  | .revertError argCerts, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case revertError errName args =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPre
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case revertError errName' vArgExprs =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                    rw [← hOk.1] at hD1
                    rw [split_take_drop_last hPre.2 hD1]
                    exact verifyStmt_revertError_sound hPre.1.1 hPre.1.2
                      (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                        argCerts inUnchecked lmapIn fuel args _ vArgExprs hRaw hAss hOk.2)
        · cases hVer
  | .assertStmt condCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case assertStmt cond =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case ite vCondExpr tBr eBr =>
                    try dsimp only at hVer
                    cases tBr with
                    | cons _ _ => rw [hD1] at hVer; simp at hVer
                    | nil =>
                        rcases eBr with _ | ⟨pSt, _ | _⟩ <;> try (rw [hD1] at hVer; simp at hVer; done)
                        cases pSt <;> try (rw [hD1] at hVer; simp at hVer; done)
                        case panicCode codeExpr =>
                          rw [hD1] at hVer
                          dsimp only at hVer
                          rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                          subst hEq
                          simp only [Bool.and_eq_true] at hOk
                          rw [exprEq_eq codeExpr hOk.1] at hD1
                          rw [split_take_drop_last hLen1 hD1]
                          exact verifyStmt_assertStmt_sound
                            (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                              condCert inUnchecked lmapIn fuel cond _ [vCondExpr] false hRaw hAss hOk.2)
        · cases hVer
  | .emitEvent argCerts, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case emitEvent eventName args =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case emit eventName' vArgExprs =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
                    subst hEq
                    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
                    rw [← hOk.1] at hD1
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_emitEvent_sound
                      (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                        argCerts inUnchecked lmapIn fuel args _ vArgExprs hRaw hAss hOk.2)
        · cases hVer
  | .exprStmt exprCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case exprStmt e =>
        dsimp only at hVer
        rcases ite_some_eq_some hVer with ⟨hOk, hEq⟩
        subst hEq
        rw [anyList_eq_true_iff] at hOk
        rcases hOk with ⟨vExprs, _, hE⟩
        exact verifyStmt_exprStmt_sound
          (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
            exprCert inUnchecked lmapIn fuel e vStmts vExprs true hRaw hAss hE)
  | .returnEmptyStop, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, _, _, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case returnStmts es =>
        try dsimp only at hVer
        cases es <;> try (simp at hVer; done)
        rcases vStmts with _ | ⟨vst, _ | _⟩ <;> try (simp at hVer; done)
        cases vst <;> try (simp at hVer; done)
        injection hVer with hEq; subst hEq
        exact verifyStmt_returnEmptyStop_sound fields c oracle assumed inUnchecked innerBody lmapIn.toLocalMap fuel initialWorld
  | .returnEmptyValues, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, _, _, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case returnStmts es =>
        try dsimp only at hVer
        cases es <;> try (simp at hVer; done)
        rcases vStmts with _ | ⟨vst, _ | _⟩ <;> try (simp at hVer; done)
        cases vst <;> try (simp at hVer; done)
        case returnValues ves =>
          try dsimp only at hVer
          cases ves <;> try (simp at hVer; done)
          injection hVer with hEq; subst hEq
          exact verifyStmt_returnEmptyValues_sound fields c oracle assumed inUnchecked innerBody lmapIn.toLocalMap fuel initialWorld
  | .returnSingle valCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case returnStmts es =>
        try dsimp only at hVer
        rcases es with _ | ⟨e, _ | _⟩ <;> try (simp at hVer; done)
        dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case «return» vExpr =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hE, hEq⟩
                    subst hEq
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_returnSingle_sound
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        valCert inUnchecked lmapIn fuel e _ [vExpr] false hRaw hAss hE)
        · cases hVer
  | .returnSingleValues valCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case returnStmts es =>
        try dsimp only at hVer
        rcases es with _ | ⟨e, _ | _⟩ <;> try (simp at hVer; done)
        dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case returnValues ves =>
                    try dsimp only at hVer
                    rcases ves with _ | ⟨vExpr, _ | _⟩ <;> try (rw [hD1] at hVer; simp at hVer; done)
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hE, hEq⟩
                    subst hEq
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_returnSingleValues_sound
                      (verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                        valCert inUnchecked lmapIn fuel e _ [vExpr] false hRaw hAss hE)
        · cases hVer
  | .returnMultiValues valCerts, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case returnStmts es =>
        try dsimp only at hVer
        split at hVer
        · rename_i hLen1
          simp only [decide_eq_true_eq] at hLen1
          cases hD1 : vStmts.drop (vStmts.length - 1) with
          | nil => rw [hD1] at hVer; simp at hVer
          | cons vst rest =>
              cases rest with
              | cons _ _ => rw [hD1] at hVer; simp at hVer
              | nil =>
                  cases vst <;> try (rw [hD1] at hVer; simp at hVer; done)
                  case returnValues vExprs =>
                    rw [hD1] at hVer
                    dsimp only at hVer
                    rcases ite_some_eq_some hVer with ⟨hE, hEq⟩
                    subst hEq
                    rw [split_take_drop_last hLen1 hD1]
                    exact verifyStmt_returnMultiValues_sound
                      (checkExprCertListExplicit_sound fields c oracle assumed rawField initialWorld hK hM
                        valCerts inUnchecked lmapIn fuel es _ vExprs hRaw hAss hE)
        · cases hVer
  | .modifierWrap prefixCert innerCert suffixCert, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      cases fuel <;> cases innerBody <;> try (simp at hVer; done)
      case succ.some fuel' ib =>
        try dsimp only at hVer
        cases hSplit : splitAtPlaceholder sStmts with
        | none => rw [hSplit] at hVer; simp at hVer
        | some pair =>
            rcases pair with ⟨modPrefix, modSuffix⟩
            rw [hSplit] at hVer
            dsimp only at hVer
            split at hVer
            · rename_i hNoPh
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNoPh
              rcases findSomeUpTo_eq_some hVer with ⟨i, _, hBodyI⟩
              cases hPre : verifyStmtCertWithFields fields c errs rawField inUnchecked none lmapIn (fuel' + 1)
                  modPrefix (vStmts.take i) prefixCert with
              | none => rw [hPre] at hBodyI; simp at hBodyI
              | some lmapMid1 =>
                  rw [hPre] at hBodyI
                  rcases findSomeUpTo_eq_some hBodyI with ⟨j, _, hBodyJ⟩
                  cases hIn : verifyStmtCertWithFields fields c errs rawField inUnchecked none lmapMid1 fuel'
                      ib ((vStmts.drop i).take j) innerCert with
                  | none => rw [hIn] at hBodyJ; simp at hBodyJ
                  | some lmapMid2 =>
                      rw [hIn] at hBodyJ
                      have hVSplit : vStmts = vStmts.take i ++ (vStmts.drop i).take j ++ (vStmts.drop i).drop j := by
                        rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
                      rw [splitAtPlaceholder_eq hSplit, hVSplit]
                      exact verifyStmt_modifierWrap_sound hNoPh.1 hNoPh.2
                        (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                          prefixCert inUnchecked none lmapIn lmapMid1 (fuel' + 1) modPrefix _
                          (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.1 hPre)
                        (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                          innerCert inUnchecked none lmapMid1 lmapMid2 fuel' ib _
                          (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2.1 hIn)
                        (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                          suffixCert inUnchecked none lmapMid2 lmapOut (fuel' + 1) modSuffix _
                          (fun h => hRaw (by simp [certUsesRawStorageStmt, h])) hAss.2.2 hBodyJ)
            · cases hVer
  | .deadTempLet tmpName rhs rest, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      cases vStmts with
      | nil => cases hVer
      | cons vst vRest =>
          cases vst <;> try (simp at hVer; done)
          case letVar tn rhs' =>
            try dsimp only at hVer
            split at hVer
            · rename_i hC
              simp only [Bool.and_eq_true, beq_iff_eq] at hC
              rw [hC.1.1.1, exprEq_eq rhs' hC.1.1.2]
              exact verifyStmt_deadTempLet_sound hC.1.2 hC.2
                (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  rest inUnchecked innerBody lmapIn lmapOut fuel sStmts vRest hRaw hAss hVer)
            · cases hVer
  | .deadTempAssign tmpName rhs rest, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      cases vStmts with
      | nil => cases hVer
      | cons vst vRest =>
          cases vst <;> try (simp at hVer; done)
          case assignVar tn rhs' =>
            try dsimp only at hVer
            split at hVer
            · rename_i hC
              simp only [Bool.and_eq_true, beq_iff_eq] at hC
              rw [hC.1.1.1, exprEq_eq rhs' hC.1.1.2]
              exact verifyStmt_deadTempAssign_sound hC.1.2 hC.2
                (verifyStmtCertWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                  rest inUnchecked innerBody lmapIn lmapOut fuel sStmts vRest hRaw hAss hVer)
            · cases hVer
  | .assumedStmt tag argCerts outLocalMap vBody, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw, hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case assumedStmt tag' args outLocals =>
        try dsimp only at hVer
        split at hVer
        · rename_i hPre
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hPre
          rcases hPre with ⟨⟨hTag, _⟩, hLenB⟩
          have hTagEq := assumedTag_beq_eq hTag
          subst hTagEq
          split at hVer
          · rename_i hOk
            injection hVer with hEq; subst hEq
            simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hOk
            rcases hOk with ⟨hDropEq, vArgExprs, hArgsVer⟩
            have hSplit : vStmts = vStmts.take (vStmts.length - vBody.length) ++ vBody := by
              conv => rhs; arg 2; rw [← stmtListEq_eq _ hDropEq]
              exact (List.take_append_drop (vStmts.length - vBody.length) vStmts).symm
            rw [hSplit]
            rcases hAss.2 lmapIn.toLocalMap outLocals with ⟨hAssRef, hMetaNoRet⟩
            exact verifyStmt_assumedStmt_sound
              (verifyExprCertListWithFields_sound fields c oracle assumed rawField initialWorld hK hM
                argCerts inUnchecked lmapIn fuel args _ vArgExprs hRaw hAss.1 hArgsVer)
              hAssRef hMetaNoRet
          · cases hVer
        · cases hVer
  | .inlinedVoidCall inner, inUnchecked, innerBody, lmapIn, lmapOut, fuel, sStmts, vStmts, hRaw,
    hAss, hVer => by
      unfold verifyStmtCertWithFields at hVer
      rcases sStmts with _ | ⟨st, _ | _⟩ <;> try (simp at hVer; done)
      cases st <;> try (simp at hVer; done)
      case exprStmt e =>
        cases e <;> try (simp at hVer; done)
        case internalCall f args retTys =>
          cases retTys with
          | cons _ _ => simp at hVer
          | nil =>
            dsimp only at hVer
            split at hVer
            · rename_i hPre
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hPre
              obtain ⟨hU, hF⟩ := hPre
              subst hU
              cases hFind : c.findFn? f with
              | none => rw [hFind] at hVer; cases hVer
              | some fn =>
                rw [hFind] at hVer
                dsimp only at hVer
                split at hVer
                · rename_i hOk
                  cases hσ : Inline.paramSubstOf fn.params args with
                  | none => rw [hσ] at hVer; cases hVer
                  | some σ =>
                    rw [hσ] at hVer
                    dsimp only at hVer
                    cases hSub : Inline.substStmts σ fn.body with
                    | none => rw [hSub] at hVer; cases hVer
                    | some body' =>
                      rw [hSub] at hVer
                      dsimp only at hVer
                      exact verifyStmt_inlinedVoidCall_sound hFind hOk hσ hSub hF
                        (verifyStmtCertWithFields_sound fields c oracle assumed rawField
                          initialWorld hK hM inner false innerBody lmapIn lmapOut fuel body' vStmts
                          hRaw hAss hVer)
                · cases hVer
            · cases hVer

end

/-- Single-word wrapper around `verifyExprCoreWithFields_sound`. -/
theorem verifyExprCertWithFields_sound
    (fields : List Field) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (rawField : String) (initialWorld : Verity.ContractState)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (cert : ExprCert) (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (sExpr : SolExpr) (vPre : List Stmt) (vExpr : Expr)
    (hRaw : certUsesRawStorageExpr cert = true → HasRawStorageField fields rawField)
    (hAss : AssumedConsistentExpr assumed c errs oracle fields initialWorld cert)
    (hVer : verifyExprCertWithFields fields c errs rawField inUnchecked lmap fuel sExpr vPre vExpr cert = true) :
    ExprCoreSound fields c errs oracle assumed inUnchecked lmap.toLocalMap fuel initialWorld sExpr vPre [vExpr] :=
  verifyExprCoreWithFields_sound fields c oracle assumed rawField initialWorld hK hM
    cert inUnchecked lmap fuel sExpr vPre [vExpr] false hRaw hAss hVer

/-! ## 8. Function & Contract Entry-Point Soundness (`verifyFnCert_sound`, `verifySolAstCert_sound`) -/

mutual
theorem evalStmt_alwaysExits_no_cont
    {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ (fuel : Nat) (innerBody : Option (List SolStmt)) (sState : SolState) (s : SolStmt),
      stmtAlwaysExits s = true →
      ∀ stEnd, evalStmt fuel c oracle assumed innerBody sState s ≠ .cont stEnd
  | fuel, innerBody, sState, .returnStmts es, _, stEnd => by
      rw [evalStmt_returnStmts]
      cases evalExprList fuel c oracle assumed sState es <;> intro h <;> cases h
  | fuel, innerBody, sState, .revertError errName args, _, stEnd => by
      rw [evalStmt_revertError]
      cases evalExprList fuel c oracle assumed sState args <;> intro h <;> cases h
  | fuel, innerBody, sState, .block ss, hEx, stEnd => by
      rw [evalStmt_block]
      exact evalStmtList_alwaysExits_no_cont fuel innerBody sState ss hEx stEnd
  | fuel, innerBody, sState, .uncheckedBlock ss, hEx, stEnd => by
      rw [evalStmt_uncheckedBlock]
      cases hRun : evalStmtList fuel c oracle assumed innerBody { sState with inUnchecked := true } ss with
      | cont st1 =>
          exact False.elim (evalStmtList_alwaysExits_no_cont fuel innerBody
            { sState with inUnchecked := true } ss hEx st1 hRun)
      | ret _ _ | rev _ _ | outOfFuel => intro h; cases h
  | fuel, innerBody, sState, .ifStmt cond tBr eBr, hEx, stEnd => by
      simp only [stmtAlwaysExits, Bool.and_eq_true] at hEx
      rw [evalStmt_ifStmt]
      cases (evalExpr fuel c oracle assumed sState cond).toOne with
      | rev _ _ | outOfFuel => intro h; cases h
      | ok wC sSt1 =>
          dsimp only
          by_cases hnz : wC.val ≠ 0
          · rw [if_pos hnz]; exact evalStmtList_alwaysExits_no_cont fuel innerBody sSt1 tBr hEx.1 stEnd
          · rw [if_neg hnz]; exact evalStmtList_alwaysExits_no_cont fuel innerBody sSt1 eBr hEx.2 stEnd
  | _, _, _, .skip, hEx, _ | _, _, _, .declLocal _ _ _, hEx, _
  | _, _, _, .assignLocal _ _ _, hEx, _ | _, _, _, .assignTuple _ _, hEx, _
  | _, _, _, .storageWrite _ _ _ _, hEx, _ | _, _, _, .reqString _ _, hEx, _
  | _, _, _, .reqError _ _ _, hEx, _ | _, _, _, .assertStmt _, hEx, _
  | _, _, _, .emitEvent _ _, hEx, _ | _, _, _, .exprStmt _, hEx, _
  | _, _, _, .placeholder, hEx, _ | _, _, _, .assumedStmt _ _ _, hEx, _ => by cases hEx

theorem evalStmtList_alwaysExits_no_cont
    {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics} :
    ∀ (fuel : Nat) (innerBody : Option (List SolStmt)) (sState : SolState) (ss : List SolStmt),
      stmtListAlwaysExits ss = true →
      ∀ stEnd, evalStmtList fuel c oracle assumed innerBody sState ss ≠ .cont stEnd
  | _, _, _, [], hEx, _ => by cases hEx
  | fuel, innerBody, sState, s :: rest, hEx, stEnd => by
      simp only [stmtListAlwaysExits, Bool.or_eq_true] at hEx
      rw [evalStmtList_cons]
      cases hS : evalStmt fuel c oracle assumed innerBody sState s with
      | cont sMid =>
          rcases hEx with hExS | hExR
          · exact False.elim (evalStmt_alwaysExits_no_cont fuel innerBody sState s hExS sMid hS)
          · exact evalStmtList_alwaysExits_no_cont fuel innerBody sMid rest hExR stEnd
      | ret _ _ | rev _ _ | outOfFuel => intro h; cases h
end

private theorem evalStmtList_placeholder_innerExits_no_cont
    {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fuel' : Nat} {pre suf ib : List SolStmt}
    (hEx : stmtListAlwaysExits ib = true) :
    ∀ (sState : SolState) (stEnd : SolState),
      evalStmtList (fuel' + 1) c oracle assumed (some ib) sState (pre ++ [.placeholder] ++ suf) ≠ .cont stEnd := by
  intro sState stEnd
  rw [List.append_assoc, Proofs.ControlFlow.evalStmtList_append]
  cases evalStmtList (fuel' + 1) c oracle assumed (some ib) sState pre with
  | ret _ _ | rev _ _ | outOfFuel => intro h; cases h
  | cont sMid1 =>
      dsimp only
      rw [Proofs.ControlFlow.evalStmtList_append, evalStmtList_singleton, evalStmt]
      cases hIn : evalStmtList fuel' c oracle assumed none sMid1 ib with
      | cont sMid2 =>
          exact False.elim (evalStmtList_alwaysExits_no_cont fuel' none sMid1 ib hEx sMid2 hIn)
      | ret _ _ | rev _ _ | outOfFuel => intro h; cases h

theorem initNamedReturns_contractAddress (exec : SolcoreExecState) :
    ∀ rs : List SolParam, (initNamedReturns exec rs).contractAddress = exec.contractAddress
  | [] => rfl
  | r :: rs => by
      simp only [initNamedReturns]
      rw [initNamedReturns_contractAddress]
      split <;> rfl

theorem bindParams_contractAddress (exec : SolcoreExecState) :
    ∀ (ps : List SolParam) (vs : List Word),
      (bindParams exec ps vs).contractAddress = exec.contractAddress
  | [], _ => rfl
  | _ :: _, [] => rfl
  | p :: ps, v :: vs => by
      simp only [bindParams]
      rw [bindParams_contractAddress]
      split <;> rfl

private theorem option_retOk_prop {α : Type} {P : α → Bool} :
    ∀ (o : Option α), (match o with | none => true | some x => P x) = true →
      match o with | none => True | some x => P x = true
  | none, _ => trivial
  | some _, h => h

/-- Function-level soundness theorem (`verifyFnCert_sound`):
    If `verifyFnCert c model fc = true`, then for every aligned initial world, decoded call,
    in-range argument words, and consistent `KeccakLocal` + `MappingSlotConsistent` +
    `AssumedOracleConsistent`, `executeBody` succeeds with `.ok frameRes`
    and `evalEntry fc.fuel c oracle assumed fn argWords sState` refines `frameRes`! -/
theorem verifyFnCertCore_sound
    {c : SolContract} {model : CompilationModel} {fc : FnCert}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hVer : verifyFnCertCore c model fc fn fnSpec = true)
    (hK : KeccakLocal oracle)
    (hM : MappingSlotConsistent oracle)
    (hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0) :
    ∃ frameRes,
      executeBody oracle (Denote.effectiveFields model) world bindings
        fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fc.fuel c oracle assumed fn argWords sState)
        frameRes := by
  unfold verifyFnCertCore at hVer
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hVer
  rcases hVer with ⟨⟨⟨⟨hRawOr, hFuelPos⟩, _⟩, _⟩, hGuard⟩
  have hRaw : certUsesRawStorageStmt fc.bodyCert = true →
      HasRawStorageField (Denote.effectiveFields model) fc.rawStorageField := by
    intro hUse
    rcases hRawOr with hF | hHas
    · rw [hUse] at hF; cases hF
    · exact hasRawStorageFieldBool_sound hHas
  -- Call-value alignment and entry prologue: `bodyAfterGuard` is `entryCoreBody`.
  obtain ⟨bodyAfterGuard, hCoreEq⟩ : ∃ b, entryCoreBody fc fn fnSpec = some b := by
    cases h : entryCoreBody fc fn fnSpec with
    | none => rw [h] at hGuard; cases hGuard
    | some b => exact ⟨b, rfl⟩
  rw [hCoreEq] at hGuard
  dsimp only at hGuard
  have hRest := hGuard
  simp only [Bool.and_eq_true, beq_iff_eq] at hRest
  rcases hRest with ⟨⟨⟨⟨⟨⟨⟨hParamLen, hScalarB⟩, hVerNoDupB⟩, hSolNoDupB⟩, hRetsUnnamedB⟩, hParamBindsOr⟩, _⟩, hPrepB⟩
  have hScalar : ∀ p ∈ fnSpec.bindingParams, DynamicAbi.ScalarHeadParamType p.ty := by
    intro p hp; rw [List.all_eq_true] at hScalarB; exact scalarHeadParamTypeBool_sound p.ty (hScalarB p hp)
  have hRetsUnnamed : ∀ r ∈ fn.returns, r.name.isEmpty = true := by
    intro r hr; rw [List.all_eq_true] at hRetsUnnamedB; exact hRetsUnnamedB r hr
  have hVerNoDup : ∀ i (hi : i < fnSpec.bindingParams.length) j (hj : j < i),
      fnSpec.bindingParams[j].name ≠ fnSpec.bindingParams[i].name := by
    have hND := listNoDupStrings_getElem_ne (fnSpec.bindingParams.map (·.name)) hVerNoDupB
    intro i hi j hj
    have h := hND i (by simpa using hi) j hj
    simpa using h
  have hSolNoDup := noDupNonEmptySolParams_sound hSolNoDupB
  have hParamMapEq : LocalBindings.toLocalMap fc.paramBindings =
      paramsLocalMap LocalMap.empty fn.params (fnSpec.bindingParams.map (·.name)) := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hParamBindsOr
    rcases hParamBindsOr with hP | hP
    · rw [hP]; exact expectedParamBindings_toLocalMap fn.params (fnSpec.bindingParams.map (·.name)) hSolNoDupB
    · rw [hP]; simp only [LocalBindings.toLocalMap_buildParamsBindings, LocalBindings.toLocalMap_empty]
  cases hPrep : prepareModifiedBody c fn.modifiers fn.body with
  | none => rw [hPrep] at hPrepB; simp at hPrepB
  | some pair =>
      rcases pair with ⟨outerStmts, innerBody?⟩
      rw [hPrep] at hPrepB
      dsimp only at hPrepB
      simp only [Bool.or_eq_true] at hPrepB
      rcases hPrepB with hDirect | hVoid
      · -- Case 1: direct exit (`stmtListAlwaysExits`)
        simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hDirect
        rcases hDirect with ⟨⟨⟨hRetOkO, hRetOkI⟩, hExOr⟩, lmapOut, hStmtVer⟩
        have hSlice := verifyStmtCertWithFields_sound (Denote.effectiveFields model) c oracle assumed
          fc.rawStorageField (beginTransaction world) hK hM
          fc.bodyCert false innerBody? fc.paramBindings lmapOut fc.fuel outerStmts bodyAfterGuard
          hRaw hAss hStmtVer
        exact CertEntry.evalEntry_refines_executeBody_entryCore
          (localMapEnd := lmapOut.toLocalMap)
          hInit hScalar hDecoded hRetsUnnamed hCoreEq hCallvalue hRange hParamLen hArgsEq
          hVerNoDup hSolNoDup hPrep (fun _ _ hEntryRef => by
            rw [← hParamMapEq] at hEntryRef
            have hS := fun hU => hSlice _ _ hU hEntryRef
            rcases hS rfl with ⟨hOutRef, _, _, hRetClean⟩
            have hAddrEq : (bindParams (initNamedReturns
                { sState.exec with locals := fun _ => none } fn.returns)
                fn.params argWords).contractAddress = sState.exec.contractAddress := by
              rw [bindParams_contractAddress, initNamedReturns_contractAddress]
            dsimp only at hOutRef
            rw [hAddrEq] at hOutRef
            have hNoCont : ∀ stEnd, evalStmtList fc.fuel c oracle assumed innerBody?
                { exec := bindParams (initNamedReturns
                    { sState.exec with locals := fun _ => none } fn.returns)
                    fn.params argWords,
                  txEnv := sState.txEnv } outerStmts ≠ .cont stEnd := by
              simp only [Bool.or_eq_true] at hExOr
              rcases hExOr with hExO | hExI
              · exact evalStmtList_alwaysExits_no_cont fc.fuel innerBody? _ outerStmts hExO
              · cases innerBody? with
                | none => cases hExI
                | some ib =>
                    simp only [Bool.and_eq_true] at hExI
                    rcases hExI with ⟨hExI1, hExI2⟩
                    cases hSp : splitAtPlaceholder outerStmts with
                    | none => rw [hSp] at hExI2; simp at hExI2
                    | some ps =>
                        rcases ps with ⟨pre, suf⟩
                        cases hF : fc.fuel with
                        | zero => omega
                        | succ fuel' =>
                            rw [splitAtPlaceholder_eq hSp]
                            exact evalStmtList_placeholder_innerExits_no_cont hExI1 _
            cases hRun : evalStmtList fc.fuel c oracle assumed innerBody? _ outerStmts with
            | cont stEnd => exact False.elim (hNoCont stEnd hRun)
            | rev bytes cp =>
                rw [hRun] at hOutRef
                simpa [normalizeEntryOutcome] using hOutRef
            | outOfFuel => rw [hRun] at hOutRef; exact False.elim hOutRef
            | ret vals stEnd =>
                rw [hRun] at hOutRef
                have ⟨hLenV, hZipV⟩ : vals.length = (fn.returns.map SolParam.ty).length ∧
                    List.zipWith SolType.clean (fn.returns.map SolParam.ty) vals = vals := by
                  cases innerBody? with
                  | none => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO trivial vals stEnd hRun
                  | some ib => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO hRetOkI vals stEnd hRun
                rw [List.length_map] at hLenV
                have hBne : (vals.length != fn.returns.length) = false := bne_eq_false_iff_eq.mpr hLenV
                have hIsEmpty : (vals.isEmpty && !fn.returns.isEmpty) = false := by
                  cases hE : vals.isEmpty with
                  | false => rfl
                  | true =>
                      rw [List.isEmpty_iff] at hE; subst hE
                      have hRNil : fn.returns = [] := List.eq_nil_of_length_eq_zero hLenV.symm
                      simp [hRNil]
                simpa [normalizeEntryOutcome, hIsEmpty, hBne, hZipV] using hOutRef)
      · -- Case 2: void fallthrough (`fn.returns = []`, trailing `.stop` or `.returnValues []`)
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hVoid
        rcases hVoid with ⟨⟨⟨hRetsNil, ⟨hRetOkO, hRetOkI⟩⟩, hLen1⟩, hLast⟩
        cases hD1 : bodyAfterGuard.drop (bodyAfterGuard.length - 1) with
        | nil => rw [hD1] at hLast; simp at hLast
        | cons tailSt tailR =>
            cases tailR with
            | cons _ _ => rw [hD1] at hLast; simp at hLast
            | nil =>
                cases tailSt <;> try (rw [hD1] at hLast; simp at hLast; done)
                case stop =>
                  rw [hD1] at hLast
                  rw [Option.isSome_iff_exists] at hLast
                  rcases hLast with ⟨lmapOut, hStmtVer⟩
                  have hSlice := verifyStmtCertWithFields_sound (Denote.effectiveFields model) c oracle assumed
                    fc.rawStorageField (beginTransaction world) hK hM
                    fc.bodyCert false innerBody? fc.paramBindings lmapOut fc.fuel outerStmts
                    (bodyAfterGuard.take (bodyAfterGuard.length - 1)) hRaw hAss hStmtVer
                  exact CertEntry.evalEntry_refines_executeBody_entryCore
                    (localMapEnd := lmapOut.toLocalMap)
                    hInit hScalar hDecoded hRetsUnnamed hCoreEq hCallvalue hRange hParamLen hArgsEq
                    hVerNoDup hSolNoDup hPrep (fun _ _ hEntryRef => by
                      rw [← hParamMapEq] at hEntryRef
                      have hS := fun hU => hSlice _ _ hU hEntryRef
                      rcases hS rfl with ⟨hOutRef, _, _, hRetClean⟩
                      have hAddrEq : (bindParams (initNamedReturns
                          { sState.exec with locals := fun _ => none } fn.returns)
                          fn.params argWords).contractAddress = sState.exec.contractAddress := by
                        rw [bindParams_contractAddress, initNamedReturns_contractAddress]
                      dsimp only at hOutRef
                      rw [hAddrEq] at hOutRef
                      rw [split_take_drop_last hLen1 hD1, Proofs.ControlFlow.execStmtList_append]
                      cases hRun : evalStmtList fc.fuel c oracle assumed innerBody? _ outerStmts with
                      | cont stEnd =>
                          rw [hRun] at hOutRef
                          rcases hOutRef with ⟨dEnd, hExecC, hRefEnd⟩
                          rw [hExecC]; dsimp only
                          rw [Proofs.ControlFlow.execStmtList_singleton]
                          have hStop : Denote.execStmt oracle (Denote.effectiveFields model) dEnd .stop =
                              .stop { dEnd with observedStop := true } := rfl
                          rw [hStop]
                          simp only [normalizeEntryOutcome, hRetsNil, List.isEmpty_nil, ↓reduceIte]
                          exact ⟨{ dEnd with observedStop := true }, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩,
                            hRefEnd.worldMatches,
                            hRefEnd.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
                      | ret vals stEnd =>
                          rw [hRun] at hOutRef
                          have ⟨hLenV, _⟩ : vals.length = (fn.returns.map SolParam.ty).length ∧
                              List.zipWith SolType.clean (fn.returns.map SolParam.ty) vals = vals := by
                            cases innerBody? with
                            | none => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO trivial vals stEnd hRun
                            | some ib => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO hRetOkI vals stEnd hRun
                          have hValsNil : vals = [] := List.eq_nil_of_length_eq_zero (by rw [hLenV, hRetsNil]; rfl)
                          subst hValsNil
                          simp only [normalizeEntryOutcome, hRetsNil, List.isEmpty_nil, Bool.not_true,
                            Bool.and_false, ↓reduceIte, List.map_nil, List.length_nil, bne_self_eq_false,
                            List.zipWith_nil_left]
                          rcases hOutRef with ⟨dEnd, hTerm, hWorld, hTx⟩
                          refine ⟨dEnd, ?_, hWorld, hTx⟩
                          rcases hTerm with ⟨w, hV, hExec⟩ | ⟨hExec, hStop⟩
                          · rw [hExec]; exact Or.inl ⟨w, hV, rfl⟩
                          · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
                      | rev bytes cp =>
                          rw [hRun] at hOutRef
                          rw [hOutRef.1]
                          exact ⟨rfl, hOutRef.2⟩
                      | outOfFuel => rw [hRun] at hOutRef; exact False.elim hOutRef)
                case returnValues ves =>
                  cases ves with
                  | cons _ _ => rw [hD1] at hLast; simp at hLast
                  | nil =>
                      rw [hD1] at hLast
                      rw [Option.isSome_iff_exists] at hLast
                      rcases hLast with ⟨lmapOut, hStmtVer⟩
                      have hSlice := verifyStmtCertWithFields_sound (Denote.effectiveFields model) c oracle assumed
                        fc.rawStorageField (beginTransaction world) hK hM
                        fc.bodyCert false innerBody? fc.paramBindings lmapOut fc.fuel outerStmts
                        (bodyAfterGuard.take (bodyAfterGuard.length - 1)) hRaw hAss hStmtVer
                      exact CertEntry.evalEntry_refines_executeBody_entryCore
                        (localMapEnd := lmapOut.toLocalMap)
                        hInit hScalar hDecoded hRetsUnnamed hCoreEq hCallvalue hRange hParamLen hArgsEq
                        hVerNoDup hSolNoDup hPrep (fun _ _ hEntryRef => by
                          rw [← hParamMapEq] at hEntryRef
                          have hS := fun hU => hSlice _ _ hU hEntryRef
                          rcases hS rfl with ⟨hOutRef, _, _, hRetClean⟩
                          have hAddrEq : (bindParams (initNamedReturns
                              { sState.exec with locals := fun _ => none } fn.returns)
                              fn.params argWords).contractAddress = sState.exec.contractAddress := by
                            rw [bindParams_contractAddress, initNamedReturns_contractAddress]
                          dsimp only at hOutRef
                          rw [hAddrEq] at hOutRef
                          rw [split_take_drop_last hLen1 hD1, Proofs.ControlFlow.execStmtList_append]
                          cases hRun : evalStmtList fc.fuel c oracle assumed innerBody? _ outerStmts with
                          | cont stEnd =>
                              rw [hRun] at hOutRef
                              rcases hOutRef with ⟨dEnd, hExecC, hRefEnd⟩
                              rw [hExecC]; dsimp only
                              rw [Proofs.ControlFlow.execStmtList_singleton]
                              have hRetV : Denote.execStmt oracle (Denote.effectiveFields model) dEnd (.returnValues []) =
                                  .stop { dEnd with observedReturnWords := some [], observedStop := false } := rfl
                              rw [hRetV]
                              simp only [normalizeEntryOutcome, hRetsNil, List.isEmpty_nil, ↓reduceIte]
                              exact ⟨{ dEnd with observedReturnWords := some [], observedStop := false },
                                Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩,
                                hRefEnd.worldMatches,
                                hRefEnd.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
                          | ret vals stEnd =>
                              rw [hRun] at hOutRef
                              have ⟨hLenV, _⟩ : vals.length = (fn.returns.map SolParam.ty).length ∧
                                  List.zipWith SolType.clean (fn.returns.map SolParam.ty) vals = vals := by
                                cases innerBody? with
                                | none => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO trivial vals stEnd hRun
                                | some ib => exact hRetClean (fn.returns.map SolParam.ty) hRetOkO hRetOkI vals stEnd hRun
                              have hValsNil : vals = [] := List.eq_nil_of_length_eq_zero (by rw [hLenV, hRetsNil]; rfl)
                              subst hValsNil
                              simp only [normalizeEntryOutcome, hRetsNil, List.isEmpty_nil, Bool.not_true,
                                Bool.and_false, ↓reduceIte, List.map_nil, List.length_nil, bne_self_eq_false,
                                List.zipWith_nil_left]
                              rcases hOutRef with ⟨dEnd, hTerm, hWorld, hTx⟩
                              refine ⟨dEnd, ?_, hWorld, hTx⟩
                              rcases hTerm with ⟨w, hV, hExec⟩ | ⟨hExec, hStop⟩
                              · rw [hExec]; exact Or.inl ⟨w, hV, rfl⟩
                              · rw [hExec]; exact Or.inr ⟨rfl, hStop⟩
                          | rev bytes cp =>
                              rw [hRun] at hOutRef
                              rw [hOutRef.1]
                              exact ⟨rfl, hOutRef.2⟩
                          | outOfFuel => rw [hRun] at hOutRef; exact False.elim hOutRef)

/-- The SolAST function a certificate is checked against has the same entry behaviour as the
    function of the contract (`Retype.evalEntry_retype`). -/
theorem retypedFn_spec {fc : FnCert} {fn fn' : SolFunction} (h : retypedFn fc fn = some fn') :
    fn'.params = fn.params ∧
      ∀ fuel c o a args st, evalEntry fuel c o a fn' args st = evalEntry fuel c o a fn args st := by
  unfold retypedFn at h
  split at h
  · cases h; exact ⟨rfl, fun _ _ _ _ _ _ => rfl⟩
  split at h
  · rename_i hOk
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hOk
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, fun fuel c o a args st =>
      Retype.evalEntry_retype fuel c o a fn fc.rawParams hOk.1 hOk.2 hb args st⟩
  · cases h

/-- Function-level soundness theorem (`verifyFnCert_sound`):
    If `verifyFnCert c model fc = true`, then for every aligned initial world, decoded call,
    in-range argument words, and consistent `KeccakLocal` + `MappingSlotConsistent` +
    `AssumedOracleConsistent`, `executeBody` succeeds with `.ok frameRes`
    and `evalEntry fc.fuel c oracle assumed fn argWords sState` refines `frameRes`. -/
theorem verifyFnCert_sound
    {c : SolContract} {model : CompilationModel} {fc : FnCert}
    {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hVer : verifyFnCert c model fc = true)
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hK : KeccakLocal oracle)
    (hM : MappingSlotConsistent oracle)
    (hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0) :
    ∃ frameRes,
      executeBody oracle (Denote.effectiveFields model) world bindings
        fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fc.fuel c oracle assumed fn argWords sState)
        frameRes := by
  unfold verifyFnCert at hVer
  rw [hFindSol, hFindVer] at hVer
  dsimp only at hVer
  cases hRt : retypedFn fc fn with
  | none => rw [hRt] at hVer; cases hVer
  | some fn' =>
      rw [hRt] at hVer
      obtain ⟨hParams, hEntry⟩ := retypedFn_spec hRt
      rw [← hEntry]
      exact verifyFnCertCore_sound hVer hK hM hAss hInit hDecoded (hParams ▸ hRange) hArgsEq
        hCallvalue

/-- Contract-level soundness theorem (`verifySolAstCert_sound`):
    Lifts `verifySolAstCert c model cert = true` to every `fc ∈ cert.fnCerts`. -/
theorem verifySolAstCert_sound
    {c : SolContract} {model : CompilationModel} {cert : ContractCert}
    (hVer : verifySolAstCert c model cert = true) :
    ∀ fc ∈ cert.fnCerts,
      verifyFnCert c model fc = true ∧
      ∀ {oracle : DenoteOracle} {assumed : AssumedSemantics}
        {fn : SolFunction} {fnSpec : FunctionSpec}
        {argWords : List Word} {sState : SolState}
        {world : Verity.ContractState} {bindings : Env}
        {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256},
        c.findFn? fc.fnName = some fn →
        model.functions.find? (·.name == fc.fnName) = some fnSpec →
        KeccakLocal oracle →
        MappingSlotConsistent oracle →
        AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
          (beginTransaction world) fc →
        InitialWorldAligned sState world immutables →
        DecodedCall fnSpec world bindings →
        paramsInRange fn.params argWords = true →
        (∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
          argWords[i].val = Denote.wordNormalize world.calldata[i]) →
        (fc.callvalueInDispatcher = true → world.msgValue.val = 0) →
        ∃ frameRes,
          executeBody oracle (Denote.effectiveFields model) world bindings
            fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
          SolOutcomeRefinesFrameResult sState.exec.contractAddress
            (evalEntry fc.fuel c oracle assumed fn argWords sState)
            frameRes := by
  unfold verifySolAstCert at hVer
  simp only [Bool.and_eq_true, List.all_eq_true] at hVer
  intro fc hMem
  have hFn := hVer.2 fc hMem
  exact ⟨hFn, fun hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq hCv =>
    verifyFnCert_sound hFn hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq hCv⟩

/-- `verifySolAstCert_sound` in its original form, for certificates whose call-value check is
    in the model body (every certificate written before `FnCert.callvalueInDispatcher`): the
    call-value hypothesis is then vacuous. -/
theorem verifySolAstCert_sound_bodyGuarded
    {c : SolContract} {model : CompilationModel} {cert : ContractCert}
    (hVer : verifySolAstCert c model cert = true)
    (hBodyGuarded : ∀ fc ∈ cert.fnCerts, fc.callvalueInDispatcher = false) :
    ∀ fc ∈ cert.fnCerts,
      verifyFnCert c model fc = true ∧
      ∀ {oracle : DenoteOracle} {assumed : AssumedSemantics}
        {fn : SolFunction} {fnSpec : FunctionSpec}
        {argWords : List Word} {sState : SolState}
        {world : Verity.ContractState} {bindings : Env}
        {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256},
        c.findFn? fc.fnName = some fn →
        model.functions.find? (·.name == fc.fnName) = some fnSpec →
        KeccakLocal oracle →
        MappingSlotConsistent oracle →
        AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
          (beginTransaction world) fc →
        InitialWorldAligned sState world immutables →
        DecodedCall fnSpec world bindings →
        paramsInRange fn.params argWords = true →
        (∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
          argWords[i].val = Denote.wordNormalize world.calldata[i]) →
        ∃ frameRes,
          executeBody oracle (Denote.effectiveFields model) world bindings
            fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
          SolOutcomeRefinesFrameResult sState.exec.contractAddress
            (evalEntry fc.fuel c oracle assumed fn argWords sState)
            frameRes := by
  intro fc hMem
  refine ⟨(verifySolAstCert_sound hVer fc hMem).1, ?_⟩
  intro _ _ _ _ _ _ _ _ _ _ hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq
  exact (verifySolAstCert_sound hVer fc hMem).2 hFindSol hFindVer hK hM hAss hInit hDecoded
    hRange hArgsEq (fun h => by rw [hBodyGuarded fc hMem] at h; cases h)

/-- An accepted certificate passes the core checks against some SolAST function. -/
theorem verifyFnCert_core {c : SolContract} {model : CompilationModel} {fc : FnCert}
    {fn : SolFunction} {fnSpec : FunctionSpec} (hV : verifyFnCert c model fc = true)
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec) :
    ∃ fn', verifyFnCertCore c model fc fn' fnSpec = true := by
  unfold verifyFnCert at hV
  rw [hFindSol, hFindVer] at hV
  dsimp only at hV
  cases hRt : retypedFn fc fn with
  | none => rw [hRt] at hV; cases hV
  | some fn' => rw [hRt] at hV; exact ⟨fn', hV⟩

/-- Zero-assumption `.proved` corollary (`verifyFnCert_sound_proved`):
    When `fc.assumedTags = []`, `verifyFnCert_sound` holds for EVERY `assumed : AssumedSemantics`
    with ZERO `AssumedOracleConsistent` hypothesis! -/
theorem verifyFnCert_sound_proved
    {c : SolContract} {model : CompilationModel} {fc : FnCert}
    {oracle : DenoteOracle} (assumed : AssumedSemantics)
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hVer : verifyFnCert c model fc = true)
    (hProved : fc.assumedTags = [])
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hK : KeccakLocal oracle)
    (hM : MappingSlotConsistent oracle)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0) :
    ∃ frameRes,
      executeBody oracle (Denote.effectiveFields model) world bindings
        fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry fc.fuel c oracle assumed fn argWords sState)
        frameRes := by
  have hBodyEmpty : collectAssumedTagsStmt fc.bodyCert = [] := by
    have hV := hVer
    obtain ⟨fn', hV⟩ := verifyFnCert_core hV hFindSol hFindVer
    unfold verifyFnCertCore at hV
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, hProved] at hV
    rcases hV.1.1.2 with hEq | hDedup
    · cases hL : collectAssumedTagsStmt fc.bodyCert with
      | nil => rfl
      | cons _ _ => rw [hL] at hEq; cases hEq
    · apply collectAssumedTags_eq_nil_of_dedup_nil
      cases hL : dedupAssumedTags (collectAssumedTagsStmt fc.bodyCert) with
      | nil => rfl
      | cons _ _ => rw [hL] at hDedup; cases hDedup
  have hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc :=
    assumedConsistentStmt_of_empty assumed c oracle (Denote.effectiveFields model)
      (beginTransaction world) fc.bodyCert hBodyEmpty
  exact verifyFnCert_sound hVer hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq
    hCallvalue

/-! ## 9. Anti-Cheating Theorems -/

/-- Anti-cheating theorem: `StmtCert.assumedStmt` unconditionally rejects core statements
    (`SolStmt.storageWrite`, `SolStmt.assignLocal`, `SolStmt.ifStmt`). -/
theorem verifyStmtCert_rejects_assumed_on_core
    (fields : List Field) (c : SolContract) (rawField : String)
    (inUnchecked : Bool) (innerBody : Option (List SolStmt))
    (lmapIn : LocalBindings) (fuel : Nat) (vStmts : List Stmt)
    (tag : AssumedTag) (argCerts : ExprCertList) (outLocalMap : LocalBindings) (vBody : List Stmt) :
    (∀ slot packed ty rhs,
      verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel
        [.storageWrite slot packed ty rhs] vStmts (.assumedStmt tag argCerts outLocalMap vBody) = none) ∧
    (∀ solName ty rhs,
      verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel
        [.assignLocal solName ty rhs] vStmts (.assumedStmt tag argCerts outLocalMap vBody) = none) ∧
    (∀ cond thenBr elseBr,
      verifyStmtCertWithFields fields c errs rawField inUnchecked innerBody lmapIn fuel
        [.ifStmt cond thenBr elseBr] vStmts (.assumedStmt tag argCerts outLocalMap vBody) = none) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Anti-cheating theorem: `ExprCert.assumedExpr` unconditionally rejects core expressions
    (`SolExpr.binOp`). -/
theorem verifyExprCert_rejects_assumed_on_core
    (fields : List Field) (c : SolContract) (rawField : String)
    (inUnchecked : Bool) (lmap : LocalBindings) (fuel : Nat)
    (vPre : List Stmt) (vExpr : Expr)
    (tag : AssumedTag) (argCerts : ExprCertList) (certPre : List Stmt) (certExprs : List Expr)
    (op : SolBinOp) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr) :
    verifyExprCertWithFields fields c errs rawField inUnchecked lmap fuel
      (.binOp op ty checked lhs rhs) vPre vExpr
      (.assumedExpr tag argCerts certPre certExprs) = false :=
  rfl

end Compiler.Proofs.SolidityImport.SolAST.CertSound
