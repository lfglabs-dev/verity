import Compiler.Proofs.SolidityImport.SolAST.StateBridge

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime
  (Address Account WorldState TransactionJournal SolcoreFrameSnapshot SolcoreExecState)
open Compiler.Proofs.SolidityImport.SolAST

variable {errs : List ErrorDef}

/-!
# Stage 2 Proof Library (`WP-2C`): Control Flow, Reverts, Events, Returns & Assumed Leaf Steps

Proves the compositional statement-slice and control-flow refinement laws connecting
`SolAST` (`Eval.lean`) to `Verity.Core.Model.Denote` (`Denote.lean`) over `StateBridge.lean`:

1. **Statement-Slice Refinement (`StmtSliceRefines`) & Structural Composition**:
   `stmtSliceRefines_nil`, `stmtSliceRefines_seq`, `stmtSliceRefines_skip`,
   `stmtSliceRefines_block`, `stmtSliceRefines_uncheckedBlock`, and
   `stmtSliceRefines_weaken_localMap`.
2. **Locals, Assignments, Tuples, and Expression Statements**:
   `stmtSliceRefines_declLocal_none`, `stmtSliceRefines_declLocal_some`,
   `stmtSliceRefines_assignLocal`, `stmtSliceRefines_assignTuple`, and
   `stmtSliceRefines_exprStmt`.
3. **Branching & Short-Circuit Evaluation**:
   `stmtSliceRefines_ifStmt`, `shortCircuit_logAnd_refines`,
   `shortCircuit_logOr_refines`, and `condExpr_refines` (both statement-level
   `Stmt.ite` and pure `Expr.ite`).
4. **Guards, Reverts, Panics, and Frame Rollback**:
   `stmtSliceRefines_reqString`, `stmtSliceRefines_reqError` (Verity `Stmt.ite` and
   `Stmt.requireError`, pure error arguments only, since `solc` evaluates them eagerly), `stmtSliceRefines_revertError`,
   `stmtSliceRefines_assertStmt`, and `revert_rollback_preserves_initialWorld`.
5. **Events & Returns**:
   `stmtSliceRefines_emitEvent`, `stmtSliceRefines_returnStmts_empty`,
   `stmtSliceRefines_returnStmts_single`, and `stmtSliceRefines_returnStmts_multi`.
6. **Assumed Leaf Trust Boundary (`AssumedStmtRefines`, `AssumedExprRefines`)**:
   `stmtSliceRefines_assumedStmt` and `assumedExpr_step_refines`.
-/

/-! ## 0. Evaluator Unfolding & Structural Helpers -/

@[simp] theorem evalStmt_block
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (ss : List SolStmt) :
    evalStmt fuel c oracle assumed innerBody st (.block ss) =
      evalStmtList fuel c oracle assumed innerBody st ss := by
  rw [evalStmt]

@[simp] theorem evalStmt_uncheckedBlock
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (ss : List SolStmt) :
    evalStmt fuel c oracle assumed innerBody st (.uncheckedBlock ss) =
      let savedUnchecked := st.inUnchecked
      match evalStmtList fuel c oracle assumed innerBody { st with inUnchecked := true } ss with
      | .cont st1 => .cont { st1 with inUnchecked := savedUnchecked }
      | .ret vals st1 => .ret vals { st1 with inUnchecked := savedUnchecked }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_assignTuple
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (names : List (Option String)) (rhs : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.assignTuple names rhs) =
      match evalExpr fuel c oracle assumed st rhs with
      | .ok vals st1 =>
          if vals.length == names.length then
            .cont { st1 with exec := bindTupleLocals st1.exec names vals }
          else
            .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_reqEmpty
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (cond : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.reqEmpty cond) =
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 => if condWord.val ≠ 0 then .cont st1 else .rev [] st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_reqString
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (cond : SolExpr) (msg : String) :
    evalStmt fuel c oracle assumed innerBody st (.reqString cond msg) =
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          if condWord.val ≠ 0 then
            .cont st1
          else
            .rev (Denote.errorStringBytes msg) st1.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_reqError
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (cond : SolExpr) (errName : String) (args : List SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.reqError cond errName args) =
      match (evalExpr fuel c oracle assumed st cond).toOne with
      | .ok condWord st1 =>
          match evalExprList fuel c oracle assumed st1 args with
          | .ok argWords st2 =>
              if condWord.val ≠ 0 then
                .cont st2
              else
                let bytes :=
                  (Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD []
                .rev bytes st2.exec.checkpoint
          | .rev bytes cp => .rev bytes cp
          | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_emitEvent
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (eventName : String) (args : List SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.emitEvent eventName args) =
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 =>
          let nameHash :=
            Word.ofNatModulo (Denote.oracleBytesHash oracle eventName.toUTF8.data.toList)
          .cont { st1 with exec := st1.exec.emitLog argWords nameHash }
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_exprStmt
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (e : SolExpr) :
    evalStmt fuel c oracle assumed innerBody st (.exprStmt e) =
      match evalExpr fuel c oracle assumed st e with
      | .ok _ st1 => .cont st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalStmt_assumedStmt
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState)
    (tag : AssumedTag) (args : List SolExpr) (outLocals : List String) :
    evalStmt fuel c oracle assumed innerBody st (.assumedStmt tag args outLocals) =
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords st1 => assumed.evalStmt tag argWords outLocals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalStmt]; rfl

@[simp] theorem evalExpr_logAnd
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr) :
    evalExpr fuel c oracle assumed st (.binOp .logAnd ty checked lhs rhs) =
      match (evalExpr fuel c oracle assumed st lhs).toOne with
      | .ok wL st1 =>
          if wL.val = 0 then
            .ok [Word.zero] st1
          else
            match (evalExpr fuel c oracle assumed st1 rhs).toOne with
            | .ok wR st2 => .ok [wordOfBool (wR.val != 0)] st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]; rfl

@[simp] theorem evalExpr_logOr
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr) :
    evalExpr fuel c oracle assumed st (.binOp .logOr ty checked lhs rhs) =
      match (evalExpr fuel c oracle assumed st lhs).toOne with
      | .ok wL st1 =>
          if wL.val ≠ 0 then
            .ok [Word.ofNatModulo 1] st1
          else
            match (evalExpr fuel c oracle assumed st1 rhs).toOne with
            | .ok wR st2 => .ok [wordOfBool (wR.val != 0)] st2
            | .rev bytes cp => .rev bytes cp
            | .outOfFuel => .outOfFuel
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]; rfl

@[simp] theorem evalExpr_cond
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (condE thenE elseE : SolExpr) :
    evalExpr fuel c oracle assumed st (.cond condE thenE elseE) =
      match (evalExpr fuel c oracle assumed st condE).toOne with
      | .ok wC st1 =>
          if wC.val ≠ 0 then
            evalExpr fuel c oracle assumed st1 thenE
          else
            evalExpr fuel c oracle assumed st1 elseE
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]; rfl

@[simp] theorem evalExpr_assumedExpr
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (st : SolState) (tag : AssumedTag) (args : List SolExpr) (retTys : List SolType) :
    evalExpr fuel c oracle assumed st (.assumedExpr tag args retTys) =
      match evalExprList fuel c oracle assumed st args with
      | .ok argWords stArgs =>
          match assumed.evalExpr tag argWords stArgs with
          | .inl (retWords, stPost) =>
              if retWords.length == retTys.length then
                .ok (List.zipWith SolType.clean retTys retWords) stPost
              else
                .rev [] stPost.exec.checkpoint
          | .inr revBytes =>
              .rev revBytes stArgs.exec.checkpoint
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  rw [evalExpr]; rfl

@[simp] theorem evalStmtList_singleton
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (s : SolStmt) :
    evalStmtList fuel c oracle assumed innerBody st [s] =
      evalStmt fuel c oracle assumed innerBody st s := by
  rw [evalStmtList_cons]
  cases evalStmt fuel c oracle assumed innerBody st s <;> simp

theorem evalStmtList_append
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (innerBody : Option (List SolStmt)) (st : SolState) (s1 s2 : List SolStmt) :
    evalStmtList fuel c oracle assumed innerBody st (s1 ++ s2) =
      match evalStmtList fuel c oracle assumed innerBody st s1 with
      | .cont st1 => evalStmtList fuel c oracle assumed innerBody st1 s2
      | .ret vals st1 => .ret vals st1
      | .rev bytes cp => .rev bytes cp
      | .outOfFuel => .outOfFuel := by
  induction s1 generalizing st with
  | nil => simp
  | cons s rest ih =>
      rw [List.cons_append, evalStmtList_cons, evalStmtList_cons]
      cases evalStmt fuel c oracle assumed innerBody st s with
      | cont st1 => exact ih st1
      | ret vals st1 => rfl
      | rev bytes cp => rfl
      | outOfFuel => rfl

@[simp] theorem execStmtList_nil
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState) :
    Denote.execStmtList oracle fields dState [] = .continue dState := by
  conv => lhs; unfold Denote.execStmtList

@[simp] theorem execStmtList_cons
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (stmt : Stmt) (rest : List Stmt) :
    Denote.execStmtList oracle fields dState (stmt :: rest) =
      match Denote.execStmt oracle fields dState stmt with
      | .continue next => Denote.execStmtList oracle fields next rest
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := by
  conv => lhs; unfold Denote.execStmtList
  rfl

@[simp] theorem execStmtList_singleton
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState) (stmt : Stmt) :
    Denote.execStmtList oracle fields dState [stmt] =
      Denote.execStmt oracle fields dState stmt := by
  rw [execStmtList_cons]
  cases Denote.execStmt oracle fields dState stmt <;> rfl

theorem execStmtList_append
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (v1 v2 : List Stmt) :
    Denote.execStmtList oracle fields dState (v1 ++ v2) =
      match Denote.execStmtList oracle fields dState v1 with
      | .continue next => Denote.execStmtList oracle fields next v2
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data := by
  induction v1 generalizing dState with
  | nil => simp
  | cons stmt rest ih =>
      rw [List.cons_append, execStmtList_cons, execStmtList_cons]
      cases Denote.execStmt oracle fields dState stmt with
      | «continue» next => exact ih next
      | stop next => rfl
      | «return» value next => rfl
      | revert => rfl
      | revertWithData data => rfl

theorem execStmtList_append_continue
    {oracle : DenoteOracle} {fields : List Field} {dState dMid : DenoteState}
    {v1 : List Stmt} (v2 : List Stmt)
    (h1 : Denote.execStmtList oracle fields dState v1 = .continue dMid) :
    Denote.execStmtList oracle fields dState (v1 ++ v2) =
      Denote.execStmtList oracle fields dMid v2 := by
  rw [execStmtList_append, h1]

theorem execStmtList_append_revertWithData
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {v1 : List Stmt} (v2 : List Stmt) {bytes : List UInt8}
    (h1 : Denote.execStmtList oracle fields dState v1 = .revertWithData bytes) :
    Denote.execStmtList oracle fields dState (v1 ++ v2) = .revertWithData bytes := by
  rw [execStmtList_append, h1]

@[simp] theorem denoteEvalExprList_nil
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState) :
    Denote.evalExprList oracle fields dState [] = some [] := rfl

theorem denoteEvalExprList_cons
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (e : Compiler.CompilationModel.Expr) (rest : List Compiler.CompilationModel.Expr) :
    Denote.evalExprList oracle fields dState (e :: rest) =
      match Denote.evalExpr oracle fields dState e with
      | none => none
      | some val =>
          match Denote.evalExprList oracle fields dState rest with
          | none => none
          | some vals => some (val :: vals) := by
  conv => lhs; unfold Denote.evalExprList
  cases Denote.evalExpr oracle fields dState e with
  | none => rfl
  | some val =>
      cases Denote.evalExprList oracle fields dState rest <;> rfl

theorem evalExprList_ok_length
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {st st1 : SolState} {es : List SolExpr} {ws : List Word}
    (h : evalExprList fuel c oracle assumed st es = .ok ws st1) :
    ws.length = es.length := by
  induction es generalizing st st1 ws with
  | nil =>
      rw [evalExprList_nil] at h
      injection h with hWs _
      subst hWs
      rfl
  | cons e rest ih =>
      rw [evalExprList_cons] at h
      cases hOne : (evalExpr fuel c oracle assumed st e).toOne with
      | ok w stMid =>
          rw [hOne] at h
          dsimp only at h
          cases hRest : evalExprList fuel c oracle assumed stMid rest with
          | ok wsRest stEnd =>
              rw [hRest] at h
              injection h with hWs _
              subst hWs
              simp [ih hRest]
          | rev _ _ => rw [hRest] at h; cases h
          | outOfFuel => rw [hRest] at h; cases h
      | rev _ _ => rw [hOne] at h; cases h
      | outOfFuel => rw [hOne] at h; cases h

theorem wordOfNatModulo_one_val : (Word.ofNatModulo 1).val = 1 := by
  rw [Word.val_ofNatModulo]
  have hLt : 1 < wordModulus := by
    unfold wordModulus
    exact Nat.one_lt_two_pow (by decide)
  exact Nat.mod_eq_of_lt hLt

@[simp] theorem wordOfBool_val (b : Bool) :
    (wordOfBool b).val = Denote.boolWord b := by
  cases b
  · rfl
  · exact wordOfNatModulo_one_val

/-! ## 1. Statement-Slice Refinement Judgment (`StmtSliceRefines`) & Structural Laws -/

/-- Inclusion order on `LocalMap`s (`mSmall` is a restriction/shrinking of `mBig`,
    e.g. after dropping block-scoped local bindings). -/
def LocalMap.Submap (mSmall mBig : LocalMap) : Prop :=
  ∀ solName verName, mSmall solName = some verName → mBig solName = some verName

/-- Greatest common submap agreeing wherever `m₁` and `m₂` assign the same Verity binding. -/
def LocalMap.inter (m₁ m₂ : LocalMap) : LocalMap :=
  fun solName =>
    match m₁ solName, m₂ solName with
    | some v₁, some v₂ => if v₁ = v₂ then some v₁ else none
    | _, _ => none

theorem LocalMap.Submap.refl (m : LocalMap) : LocalMap.Submap m m :=
  fun _ _ h => h

theorem LocalMap.Submap.trans {m₁ m₂ m₃ : LocalMap}
    (h₁₂ : LocalMap.Submap m₁ m₂) (h₂₃ : LocalMap.Submap m₂ m₃) :
    LocalMap.Submap m₁ m₃ :=
  fun s v h => h₂₃ s v (h₁₂ s v h)

theorem LocalMap.erase_submap (m : LocalMap) (solName : String) :
    LocalMap.Submap (m.erase solName) m := by
  intro s v h
  by_cases hEq : s = solName
  · subst hEq; simp at h
  · simpa [hEq] using h

theorem LocalMap.empty_submap (m : LocalMap) : LocalMap.Submap LocalMap.empty m := by
  intro _ _ h; cases h

theorem LocalMap.submap_insert_of_none {m : LocalMap} {solName : String} (verName : String)
    (hNone : m solName = none) :
    LocalMap.Submap m (m.insert solName verName) := by
  intro s v h
  by_cases hEq : s = solName
  · subst hEq; rw [hNone] at h; cases h
  · simpa [hEq] using h

theorem LocalMap.inter_submap_left (m₁ m₂ : LocalMap) :
    LocalMap.Submap (LocalMap.inter m₁ m₂) m₁ := by
  intro s v h
  unfold LocalMap.inter at h
  cases hm1 : m₁ s with
  | none => rw [hm1] at h; cases h
  | some v1 =>
      cases hm2 : m₂ s with
      | none => rw [hm1, hm2] at h; cases h
      | some v2 =>
          rw [hm1, hm2] at h
          by_cases hEq : v1 = v2
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact congrArg some hEq
          · simp [hEq] at h

theorem LocalMap.inter_submap_right (m₁ m₂ : LocalMap) :
    LocalMap.Submap (LocalMap.inter m₁ m₂) m₂ := by
  intro s v h
  unfold LocalMap.inter at h
  cases hm1 : m₁ s with
  | none => rw [hm1] at h; cases h
  | some v1 =>
      cases hm2 : m₂ s with
      | none => rw [hm1, hm2] at h; cases h
      | some v2 =>
          rw [hm1, hm2] at h
          by_cases hEq : v1 = v2
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
            cases h
            cases hEq
            rfl
          · simp [hEq] at h

@[simp] theorem LocalMap.inter_idem (m : LocalMap) : LocalMap.inter m m = m := by
  funext s
  unfold LocalMap.inter
  cases m s <;> simp

theorem solStateRefinesDenote_weaken_localMap
    {mSmall mBig : LocalMap} {errors : List ErrorDef}
    {sState : SolState} {dState : DenoteState} {initialWorld : Verity.ContractState}
    (hSub : LocalMap.Submap mSmall mBig)
    (hRef : SolStateRefinesDenote mBig errors sState dState initialWorld) :
    SolStateRefinesDenote mSmall errors sState dState initialWorld :=
  { storage_eq := hRef.storage_eq
    transient_eq := hRef.transient_eq
    locals_eq := fun solName verName hMap => hRef.locals_eq solName verName (hSub solName verName hMap)
    journal_len_eq := hRef.journal_len_eq
    checkpoint_storage_eq := hRef.checkpoint_storage_eq
    checkpoint_transient_eq := hRef.checkpoint_transient_eq
    checkpoint_journal_len_eq := hRef.checkpoint_journal_len_eq
    txEnv_aligned := hRef.txEnv_aligned
    errors_eq := hRef.errors_eq }

theorem solOutcomeRefinesStmtOutcome_weaken_localMap
    {contractAddr : Address} {mSmall mBig : LocalMap} {errors : List ErrorDef}
    {initialWorld : Verity.ContractState}
    {sOut : SolOutcome} {dOut : Denote.StmtOutcome}
    (hSub : LocalMap.Submap mSmall mBig)
    (hOut : SolOutcomeRefinesStmtOutcome contractAddr mBig errors initialWorld sOut dOut) :
    SolOutcomeRefinesStmtOutcome contractAddr mSmall errors initialWorld sOut dOut := by
  cases sOut with
  | cont sSt =>
      rcases hOut with ⟨dSt, hEq, hRef⟩
      exact ⟨dSt, hEq, solStateRefinesDenote_weaken_localMap hSub hRef⟩
  | ret _ _ => exact hOut
  | rev _ _ => exact hOut
  | outOfFuel => exact hOut

/-- Frame invariant that `exec.contractAddress` is preserved across execution.
    Automatically satisfied by all core `SolAST` constructs and well-formed `AssumedSemantics`. -/
def SolOutcomePreservesContractAddr (contractAddr : Address) : SolOutcome → Prop
  | .cont sSt => sSt.exec.contractAddress = contractAddr
  | .ret _ sSt => sSt.exec.contractAddress = contractAddr
  | .rev _ _ => True
  | .outOfFuel => True

/-- Composable statement-slice refinement judgment connecting `SolAST.evalStmtList`
    to `Denote.execStmtList` from `localMapIn` to `localMapOut` relative to `initialWorld`. -/
def StmtSliceRefines
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    (localMapIn localMapOut : LocalMap) (initialWorld : Verity.ContractState)
    (sStmts : List SolStmt) (vStmts : List Stmt) : Prop :=
  ∀ sState dState,
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)
      (Denote.execStmtList oracle fields dState vStmts) ∧
    SolOutcomePreservesContractAddr sState.exec.contractAddress
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)

theorem StmtSliceRefines.outcomeRefines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {sStmts : List SolStmt} {vStmts : List Stmt}
    (hSlice : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld sStmts vStmts)
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMapIn errs sState dState initialWorld) :
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errs initialWorld
      (evalStmtList fuel c oracle assumed innerBody sState sStmts)
      (Denote.execStmtList oracle fields dState vStmts) :=
  (hSlice sState dState hRef).1

theorem StmtSliceRefines.preservesContractAddr
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {sStmts : List SolStmt} {vStmts : List Stmt}
    (hSlice : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld sStmts vStmts)
    {sState : SolState} {dState : DenoteState}
    (hRef : SolStateRefinesDenote localMapIn errs sState dState initialWorld) :
    SolOutcomePreservesContractAddr sState.exec.contractAddress
      (evalStmtList fuel c oracle assumed innerBody sState sStmts) :=
  (hSlice sState dState hRef).2

/-- Empty statement-slice refinement (`[]` ↔ `[]`). -/
theorem stmtSliceRefines_nil
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    (localMap : LocalMap) (initialWorld : Verity.ContractState) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMap localMap initialWorld [] [] := by
  intro sState dState hRef
  simp only [evalStmtList_nil, execStmtList_nil]
  exact ⟨⟨dState, rfl, hRef⟩, rfl⟩

/-- Sequential composition of statement slices (`s1 ++ s2` ↔ `v1 ++ v2`) across
    `localMapIn → localMapMid → localMapOut`. -/
theorem stmtSliceRefines_seq
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {s1 s2 : List SolStmt} {v1 v2 : List Stmt}
    (h1 : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapMid initialWorld s1 v1)
    (h2 : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapMid localMapOut initialWorld s2 v2) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld (s1 ++ s2) (v1 ++ v2) := by
  intro sState dState hRef
  rw [evalStmtList_append, execStmtList_append]
  rcases h1 sState dState hRef with ⟨hOut1, hAddr1⟩
  cases hEval1 : evalStmtList fuel c oracle assumed innerBody sState s1 with
  | cont sSt1 =>
      rw [hEval1] at hOut1 hAddr1
      dsimp only at hAddr1 ⊢
      rcases hOut1 with ⟨dSt1, hD1, hRefMid⟩
      rw [hD1]
      dsimp only
      rcases h2 sSt1 dSt1 hRefMid with ⟨hOut2, hAddr2⟩
      rw [hAddr1] at hOut2 hAddr2
      exact ⟨hOut2, hAddr2⟩
  | ret vals sSt1 =>
      rw [hEval1] at hOut1 hAddr1
      dsimp only at hAddr1 ⊢
      rcases hOut1 with ⟨dSt1, hExit, hWorld, hTx⟩
      rcases hExit with ⟨wWord, rfl, hD1⟩ | ⟨hD1, hStop⟩
      · rw [hD1]
        dsimp only
        exact ⟨⟨dSt1, Or.inl ⟨wWord, rfl, rfl⟩, hWorld, hTx⟩, hAddr1⟩
      · rw [hD1]
        dsimp only
        exact ⟨⟨dSt1, Or.inr ⟨rfl, hStop⟩, hWorld, hTx⟩, hAddr1⟩
  | rev bytes cp =>
      rw [hEval1] at hOut1
      dsimp only
      rcases hOut1 with ⟨hD1, hSnap⟩
      rw [hD1]
      exact ⟨⟨rfl, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval1] at hOut1
      exact False.elim hOut1

/-- Skip statement refinement (`[.skip]` ↔ `[]`). -/
theorem stmtSliceRefines_skip
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    (localMap : LocalMap) (initialWorld : Verity.ContractState) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMap localMap initialWorld [.skip] [] := by
  intro sState dState hRef
  simp only [evalStmtList_singleton, evalStmt_skip, execStmtList_nil]
  exact ⟨⟨dState, rfl, hRef⟩, rfl⟩

/-- Lexical block refinement (`[.block ss]` ↔ `vStmts`). -/
theorem stmtSliceRefines_block
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {ss : List SolStmt} {vStmts : List Stmt}
    (hBody : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld ss vStmts) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.block ss] vStmts := by
  intro sState dState hRef
  simpa only [evalStmtList_singleton, evalStmt_block] using hBody sState dState hRef

/-- `unchecked { ... }` block refinement with explicit `inUnchecked = true` hypothesis
    available to the inner body proof, restoring `sState.inUnchecked` on `.cont` and `.ret`. -/
theorem stmtSliceRefines_uncheckedBlock_of_inUnchecked
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {ss : List SolStmt} {vStmts : List Stmt}
    (hBody : ∀ sState dState,
      sState.inUnchecked = true →
      SolStateRefinesDenote localMapIn errs sState dState initialWorld →
      SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errs initialWorld
        (evalStmtList fuel c oracle assumed innerBody sState ss)
        (Denote.execStmtList oracle fields dState vStmts) ∧
      SolOutcomePreservesContractAddr sState.exec.contractAddress
        (evalStmtList fuel c oracle assumed innerBody sState ss)) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.uncheckedBlock ss] vStmts := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_uncheckedBlock]
  dsimp only
  have hRefUnch : SolStateRefinesDenote localMapIn errs
      { sState with inUnchecked := true } dState initialWorld :=
    setInUnchecked_preserves_refines hRef true
  rcases hBody { sState with inUnchecked := true } dState rfl hRefUnch with ⟨hOut, hAddr⟩
  cases hEval : evalStmtList fuel c oracle assumed innerBody { sState with inUnchecked := true } ss with
  | cont st1 =>
      rw [hEval] at hOut hAddr
      dsimp only
      rcases hOut with ⟨dSt1, hD1, hRef1⟩
      exact ⟨⟨dSt1, hD1, setInUnchecked_preserves_refines hRef1 sState.inUnchecked⟩, hAddr⟩
  | ret vals st1 =>
      rw [hEval] at hOut hAddr
      dsimp only
      rcases hOut with ⟨dSt1, hExit, hWorld, hTx⟩
      exact ⟨⟨dSt1, hExit, hWorld, hTx⟩, hAddr⟩
  | rev bytes cp =>
      rw [hEval] at hOut
      dsimp only
      exact ⟨hOut, trivial⟩
  | outOfFuel =>
      rw [hEval] at hOut
      exact False.elim hOut

/-- `unchecked { ... }` block refinement (`[.uncheckedBlock ss]` ↔ `vStmts`). -/
theorem stmtSliceRefines_uncheckedBlock
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {ss : List SolStmt} {vStmts : List Stmt}
    (hBody : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld ss vStmts) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.uncheckedBlock ss] vStmts :=
  stmtSliceRefines_uncheckedBlock_of_inUnchecked (fun sState dState _ hRef => hBody sState dState hRef)

/-- Post-map weakening (shrinking `localMapOut`, e.g. dropping block-scoped locals)
    preserves `StmtSliceRefines`. -/
theorem stmtSliceRefines_weaken_localMap
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut localMapShrunk : LocalMap}
    {initialWorld : Verity.ContractState}
    {sStmts : List SolStmt} {vStmts : List Stmt}
    (hSub : LocalMap.Submap localMapShrunk localMapOut)
    (hSlice : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld sStmts vStmts) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapShrunk initialWorld sStmts vStmts := by
  intro sState dState hRef
  rcases hSlice sState dState hRef with ⟨hOut, hAddr⟩
  exact ⟨solOutcomeRefinesStmtOutcome_weaken_localMap hSub hOut, hAddr⟩

/-! ## 1B. Composable Expression-Slice Refinement Judgments -/

/-- Single-word expression refinement: `e` evaluated via `(evalExpr ...).toOne` refines
    a Verity statement prelude `vPre` followed by pure expression `vExpr`. -/
def ExprOneRefines
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMapIn localMapOut : LocalMap)
    (initialWorld : Verity.ContractState)
    (e : SolExpr) (vPre : List Stmt) (vExpr : Compiler.CompilationModel.Expr) : Prop :=
  ∀ sState dState,
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    match (evalExpr fuel c oracle assumed sState e).toOne with
    | .ok w sState1 =>
        sState1.exec.contractAddress = sState.exec.contractAddress ∧
        ∃ dState1,
          Denote.execStmtList oracle fields dState vPre = .continue dState1 ∧
          SolStateRefinesDenote localMapOut errs sState1 dState1 initialWorld ∧
          Denote.evalExpr oracle fields dState1 vExpr = some w.val
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Multi-word expression refinement (`evalExpr` returning `vals : List Word`) against
    a Verity statement prelude `vPre` and expression list `vExprs`. -/
def ExprMultiRefines
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMapIn localMapOut : LocalMap)
    (initialWorld : Verity.ContractState)
    (e : SolExpr) (vPre : List Stmt)
    (vExprs : List Compiler.CompilationModel.Expr) : Prop :=
  ∀ sState dState,
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    match evalExpr fuel c oracle assumed sState e with
    | .ok vals sState1 =>
        sState1.exec.contractAddress = sState.exec.contractAddress ∧
        ∃ dState1,
          Denote.execStmtList oracle fields dState vPre = .continue dState1 ∧
          SolStateRefinesDenote localMapOut errs sState1 dState1 initialWorld ∧
          Denote.evalExprList oracle fields dState1 vExprs = some (vals.map (·.val))
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Left-to-right expression-list refinement (`evalExprList`) against a combined
    Verity prelude `vArgsPre` and expression list `vArgExprs`. -/
def ExprListRefines
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMapIn localMapOut : LocalMap)
    (initialWorld : Verity.ContractState)
    (es : List SolExpr) (vArgsPre : List Stmt)
    (vArgExprs : List Compiler.CompilationModel.Expr) : Prop :=
  ∀ sState dState,
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    match evalExprList fuel c oracle assumed sState es with
    | .ok ws sState1 =>
        sState1.exec.contractAddress = sState.exec.contractAddress ∧
        ∃ dState1,
          Denote.execStmtList oracle fields dState vArgsPre = .continue dState1 ∧
          SolStateRefinesDenote localMapOut errs sState1 dState1 initialWorld ∧
          Denote.evalExprList oracle fields dState1 vArgExprs = some (ws.map (·.val))
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vArgsPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Side-effect-only expression refinement (discarding returned words, for `SolStmt.exprStmt`). -/
def ExprEffectsRefine
    (fuel : Nat) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMapIn localMapOut : LocalMap)
    (initialWorld : Verity.ContractState)
    (e : SolExpr) (vPre : List Stmt) : Prop :=
  ∀ sState dState,
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    match evalExpr fuel c oracle assumed sState e with
    | .ok _ sState1 =>
        sState1.exec.contractAddress = sState.exec.contractAddress ∧
        ∃ dState1,
          Denote.execStmtList oracle fields dState vPre = .continue dState1 ∧
          SolStateRefinesDenote localMapOut errs sState1 dState1 initialWorld
    | .rev bytes cp =>
        Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
        SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
    | .outOfFuel => False

/-- Semantic independence of a Verity `Expr` from binding `varName`. -/
def ExprIndepOfVar
    (oracle : DenoteOracle) (fields : List Field) (varName : String)
    (e : Compiler.CompilationModel.Expr) : Prop :=
  ∀ dState val,
    Denote.evalExpr oracle fields
      { dState with bindings := Denote.bindValue dState.bindings varName val } e =
    Denote.evalExpr oracle fields dState e

/-- Semantic preservation of binding `varName` across a Verity `List Stmt`. -/
def StmtsPreserveVar
    (oracle : DenoteOracle) (fields : List Field) (varName : String)
    (stmts : List Stmt) : Prop :=
  ∀ dState dState',
    Denote.execStmtList oracle fields dState stmts = .continue dState' →
    Denote.lookupValue dState'.bindings varName = Denote.lookupValue dState.bindings varName

theorem exprIndepOfVar_literal (oracle : DenoteOracle) (fields : List Field)
    (varName : String) (n : Nat) :
    ExprIndepOfVar oracle fields varName (.literal n) :=
  fun _ _ => rfl

theorem exprIndepOfVar_localVar (oracle : DenoteOracle) (fields : List Field)
    {varName x : String} (hNe : x ≠ varName) :
    ExprIndepOfVar oracle fields varName (.localVar x) := by
  intro dState val
  unfold Denote.evalExpr
  have hBeq : (varName == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNe)
  have hPred : (fun a : String × Nat => (!decide (a.1 = varName) && decide (a.1 = x))) =
      (fun a => a.1 == x) := by
    funext a
    by_cases h : a.1 = x <;> simp [h, hNe]
  simp [Denote.lookupValue, Denote.bindValue, hBeq, List.find?_filter, hPred]

theorem stmtsPreserveVar_nil (oracle : DenoteOracle) (fields : List Field) (varName : String) :
    StmtsPreserveVar oracle fields varName [] := by
  intro dState dState' h
  rw [execStmtList_nil] at h
  injection h with hEq
  subst hEq
  rfl

theorem stmtsPreserveVar_append (oracle : DenoteOracle) (fields : List Field) (varName : String)
    {v1 v2 : List Stmt}
    (h1 : StmtsPreserveVar oracle fields varName v1)
    (h2 : StmtsPreserveVar oracle fields varName v2) :
    StmtsPreserveVar oracle fields varName (v1 ++ v2) := by
  intro dState dState' h
  rw [execStmtList_append] at h
  cases hStep : Denote.execStmtList oracle fields dState v1 with
  | «continue» dMid =>
      rw [hStep] at h
      exact (h2 dMid dState' h).trans (h1 dState dMid hStep)
  | stop _ => rw [hStep] at h; cases h
  | «return» _ _ => rw [hStep] at h; cases h
  | revert => rw [hStep] at h; cases h
  | revertWithData _ => rw [hStep] at h; cases h

theorem exprListRefines_nil
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (localMap : LocalMap) (initialWorld : Verity.ContractState) :
    ExprListRefines fuel c errs oracle assumed fields localMap localMap initialWorld [] [] [] := by
  intro sState dState hRef
  rw [evalExprList_nil]
  dsimp only
  exact ⟨rfl, dState, execStmtList_nil oracle fields dState, hRef, rfl⟩

/-- Left-to-right `e :: rest` composition for `ExprListRefines` when `e`'s value is
    captured in a fresh compiler temporary `tmpName` (`Import.lean`'s `atom` pattern). -/
theorem exprListRefines_cons_atom
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapMid localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {e : SolExpr} {rest : List SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    {vRestPre : List Stmt} {vRestExprs : List Compiler.CompilationModel.Expr}
    {tmpName : String}
    (hHead : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld e vPre vExpr)
    (hTail : ExprListRefines fuel c errs oracle assumed fields
      localMapMid localMapOut initialWorld rest vRestPre vRestExprs)
    (hDisj : localMapMid.disjointTarget tmpName)
    (hPres : StmtsPreserveVar oracle fields tmpName vRestPre) :
    ExprListRefines fuel c errs oracle assumed fields localMapIn localMapOut initialWorld
      (e :: rest)
      (vPre ++ [Stmt.letVar tmpName vExpr] ++ vRestPre)
      (.localVar tmpName :: vRestExprs) := by
  intro sState dState hRef
  rw [evalExprList_cons]
  have h1 := hHead sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEval1⟩
      let dStTmp : DenoteState :=
        { dSt1 with bindings := Denote.bindValue dSt1.bindings tmpName w.val }
      have hExecLet : Denote.execStmtList oracle fields dState (vPre ++ [Stmt.letVar tmpName vExpr]) =
          .continue dStTmp := by
        rw [execStmtList_append_continue _ hExec1, execStmtList_singleton]
        unfold Denote.execStmt
        rw [hEval1]
      have hRefTmp : SolStateRefinesDenote localMapMid errs sSt1 dStTmp initialWorld :=
        bindTemp_preserves_refines hRef1 w.val hDisj
      have h2 := hTail sSt1 dStTmp hRefTmp
      cases hRest : evalExprList fuel c oracle assumed sSt1 rest with
      | ok ws sSt2 =>
          rw [hRest] at h2
          dsimp only at h2 ⊢
          rcases h2 with ⟨hAddr2, dSt2, hExec2, hRef2, hEvalRest⟩
          refine ⟨hAddr2.trans hAddr1, dSt2, ?_, hRef2, ?_⟩
          · rw [execStmtList_append_continue _ hExecLet, hExec2]
          · have hTmpVal : Denote.lookupValue dSt2.bindings tmpName = w.val := by
              rw [hPres dStTmp dSt2 hExec2]
              simp [dStTmp, Denote.lookupValue, Denote.bindValue]
            rw [denoteEvalExprList_cons]
            have hEvalTmp : Denote.evalExpr oracle fields dSt2 (.localVar tmpName) = some w.val := by
              unfold Denote.evalExpr
              rw [hTmpVal]
            rw [hEvalTmp, hEvalRest]
            rfl
      | rev bytes cp =>
          rw [hRest] at h2
          dsimp only at h2 ⊢
          rcases h2 with ⟨hExecRev, hSnap⟩
          rw [hAddr1] at hSnap
          exact ⟨(execStmtList_append_continue _ hExecLet).trans hExecRev, hSnap⟩
      | outOfFuel =>
          rw [hRest] at h2
          exact False.elim h2
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [List.append_assoc]
      exact execStmtList_append_revertWithData _ hExecRev
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Left-to-right `e :: rest` composition when `vExpr` continues to evaluate to `w.val`
    after `vRestPre` (e.g. pure `vRestPre = []`, literals, or untouched locals). -/
theorem exprListRefines_cons_stable
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapMid localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {e : SolExpr} {rest : List SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    {vRestPre : List Stmt} {vRestExprs : List Compiler.CompilationModel.Expr}
    (hHead : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld e vPre vExpr)
    (hTail : ExprListRefines fuel c errs oracle assumed fields
      localMapMid localMapOut initialWorld rest vRestPre vRestExprs)
    (hStable : ∀ dSt1 dSt2 w,
      Denote.evalExpr oracle fields dSt1 vExpr = some w →
      Denote.execStmtList oracle fields dSt1 vRestPre = .continue dSt2 →
      Denote.evalExpr oracle fields dSt2 vExpr = some w) :
    ExprListRefines fuel c errs oracle assumed fields localMapIn localMapOut initialWorld
      (e :: rest) (vPre ++ vRestPre) (vExpr :: vRestExprs) := by
  intro sState dState hRef
  rw [evalExprList_cons]
  have h1 := hHead sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEval1⟩
      have h2 := hTail sSt1 dSt1 hRef1
      cases hRest : evalExprList fuel c oracle assumed sSt1 rest with
      | ok ws sSt2 =>
          rw [hRest] at h2
          dsimp only at h2 ⊢
          rcases h2 with ⟨hAddr2, dSt2, hExec2, hRef2, hEvalRest⟩
          have hEvalAfter := hStable dSt1 dSt2 w.val hEval1 hExec2
          refine ⟨hAddr2.trans hAddr1, dSt2,
            (execStmtList_append_continue _ hExec1).trans hExec2, hRef2, ?_⟩
          rw [denoteEvalExprList_cons, hEvalAfter, hEvalRest]
          rfl
      | rev bytes cp =>
          rw [hRest] at h2
          dsimp only at h2 ⊢
          rcases h2 with ⟨hExecRev, hSnap⟩
          rw [hAddr1] at hSnap
          exact ⟨(execStmtList_append_continue _ hExec1).trans hExecRev, hSnap⟩
      | outOfFuel =>
          rw [hRest] at h2
          exact False.elim h2
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Pure `e :: rest` composition (`vPre = []` and `vRestPre = []`). -/
theorem exprListRefines_cons_pure
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {e : SolExpr} {rest : List SolExpr}
    {vExpr : Compiler.CompilationModel.Expr}
    {vRestExprs : List Compiler.CompilationModel.Expr}
    (hHead : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld e [] vExpr)
    (hTail : ExprListRefines fuel c errs oracle assumed fields localMap localMap initialWorld rest [] vRestExprs) :
    ExprListRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (e :: rest) [] (vExpr :: vRestExprs) :=
  exprListRefines_cons_stable hHead hTail (fun dSt1 dSt2 _ hEval hExec => by
    rw [execStmtList_nil] at hExec
    injection hExec with hEq
    subst hEq
    exact hEval)

theorem exprEffectsRefine_of_exprMulti
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExprs : List Compiler.CompilationModel.Expr}
    (hMulti : ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld e vPre vExprs) :
    ExprEffectsRefine fuel c errs oracle assumed fields localMapIn localMapOut initialWorld e vPre := by
  intro sState dState hRef
  have h := hMulti sState dState hRef
  cases hEval : evalExpr fuel c oracle assumed sState e with
  | ok vals sSt1 =>
      rw [hEval] at h
      rcases h with ⟨hAddr, dSt1, hExec, hRef1, _⟩
      exact ⟨hAddr, dSt1, hExec, hRef1⟩
  | rev bytes cp =>
      rw [hEval] at h
      exact h
  | outOfFuel =>
      rw [hEval] at h
      exact h

theorem exprOneRefines_of_singleton_exprMulti
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hMulti : ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld e vPre [vExpr]) :
    ExprOneRefines fuel c errs oracle assumed fields localMapIn localMapOut initialWorld e vPre vExpr := by
  intro sState dState hRef
  have h := hMulti sState dState hRef
  cases hEval : evalExpr fuel c oracle assumed sState e with
  | ok vals sSt1 =>
      rw [hEval] at h
      dsimp only at h
      rcases h with ⟨hAddr, dSt1, hExec, hRef1, hList⟩
      rw [denoteEvalExprList_cons, denoteEvalExprList_nil] at hList
      cases hd : Denote.evalExpr oracle fields dSt1 vExpr with
      | none =>
          rw [hd] at hList
          cases hList
      | some v =>
          rw [hd] at hList
          dsimp only at hList
          injection hList with hMapEq
          cases vals with
          | nil => cases hMapEq
          | cons w rest =>
              cases rest with
              | nil =>
                  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hMapEq
                  subst hMapEq
                  simp only [ExprOutcome.toOne_ok_singleton]
                  exact ⟨hAddr, dSt1, hExec, hRef1, hd⟩
              | cons _ _ => cases hMapEq
  | rev bytes cp =>
      rw [hEval] at h
      simpa using h
  | outOfFuel =>
      rw [hEval] at h
      exact h

/-! ## 2. Local Declarations, Assignments, Tuple Assignments, and Expression Statements -/

/-- Uninitialized local declaration (`declLocal name ty none` ↔ `[Stmt.letVar verName (.literal 0)]`),
    extending `localMap` via `LocalMap.insert` when `localMap.disjointTarget verName`. -/
theorem stmtSliceRefines_declLocal_none
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    {localMap : LocalMap} (initialWorld : Verity.ContractState)
    (name : String) (ty : SolType) {verName : String}
    (hDisj : localMap.disjointTarget verName) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMap (localMap.insert name verName) initialWorld
      [.declLocal name ty none] [Stmt.letVar verName (.literal 0)] := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_declLocal, execStmtList_singleton]
  have hExec : Denote.execStmt oracle fields dState (.letVar verName (.literal 0)) =
      .continue { dState with bindings := Denote.bindValue dState.bindings verName Word.zero.val } := by
    unfold Denote.execStmt Denote.evalExpr
    rfl
  rw [hExec]
  exact ⟨⟨_, rfl, setLocal_insert_preserves_refines hRef name Word.zero hDisj⟩, rfl⟩

/-- Initialized local declaration (`declLocal name ty (some e)` ↔ `vPre ++ [Stmt.letVar verName vExpr]`)
    when `vExpr` evaluates to `(ty.clean w).val` (subsuming both `ty`-clean `e` and Verity-cleaned `vExpr`). -/
theorem stmtSliceRefines_declLocal_some_cleaned
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid : LocalMap} {initialWorld : Verity.ContractState}
    {name verName : String} {ty : SolType} {e : SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hDisj : localMapMid.disjointTarget verName)
    (hExpr : ∀ sState dState,
      SolStateRefinesDenote localMapIn errs sState dState initialWorld →
      match (evalExpr fuel c oracle assumed sState e).toOne with
      | .ok w sState1 =>
          sState1.exec.contractAddress = sState.exec.contractAddress ∧
          ∃ dState1,
            Denote.execStmtList oracle fields dState vPre = .continue dState1 ∧
            SolStateRefinesDenote localMapMid errs sState1 dState1 initialWorld ∧
            Denote.evalExpr oracle fields dState1 vExpr = some (ty.clean w).val
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
          SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
      | .outOfFuel => False) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn (localMapMid.insert name verName) initialWorld
      [.declLocal name ty (some e)] (vPre ++ [Stmt.letVar verName vExpr]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_declLocal]
  dsimp only
  have h1 := hExpr sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEval1⟩
      rw [execStmtList_append_continue _ hExec1, execStmtList_singleton]
      have hLet : Denote.execStmt oracle fields dSt1 (.letVar verName vExpr) =
          .continue { dSt1 with bindings := Denote.bindValue dSt1.bindings verName (ty.clean w).val } := by
        unfold Denote.execStmt
        rw [hEval1]
      rw [hLet]
      exact ⟨⟨_, rfl, setLocal_insert_preserves_refines hRef1 name (ty.clean w) hDisj⟩, hAddr1⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Initialized local declaration (`declLocal name ty (some e)` ↔ `vPre ++ [Stmt.letVar verName vExpr]`)
    when `e` evaluates to a `ty`-clean word (`ty.clean w = w`, e.g. `ty.inRange w = true`). -/
theorem stmtSliceRefines_declLocal_some
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid : LocalMap} {initialWorld : Verity.ContractState}
    {name verName : String} {ty : SolType} {e : SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hExpr : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld e vPre vExpr)
    (hClean : ∀ sState w sState1,
      (evalExpr fuel c oracle assumed sState e).toOne = .ok w sState1 → ty.clean w = w)
    (hDisj : localMapMid.disjointTarget verName) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn (localMapMid.insert name verName) initialWorld
      [.declLocal name ty (some e)] (vPre ++ [Stmt.letVar verName vExpr]) := by
  refine stmtSliceRefines_declLocal_some_cleaned hDisj (fun sState dState hRef => ?_)
  have h1 := hExpr sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rw [hClean sState w sSt1 hOne]
      exact h1
  | rev _ _ => rw [hOne] at h1; exact h1
  | outOfFuel => rw [hOne] at h1; exact h1

/-- Local variable assignment (`assignLocal name ty rhs` ↔ `vPre ++ [Stmt.assignVar verName vExpr]`)
    when `vExpr` evaluates to `(ty.clean w).val`. -/
theorem stmtSliceRefines_assignLocal_cleaned
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {name verName : String} {ty : SolType} {rhs : SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hMap : localMapOut name = some verName)
    (hInj : localMapOut.injectiveOn)
    (hExpr : ∀ sState dState,
      SolStateRefinesDenote localMapIn errs sState dState initialWorld →
      match (evalExpr fuel c oracle assumed sState rhs).toOne with
      | .ok w sState1 =>
          sState1.exec.contractAddress = sState.exec.contractAddress ∧
          ∃ dState1,
            Denote.execStmtList oracle fields dState vPre = .continue dState1 ∧
            SolStateRefinesDenote localMapOut errs sState1 dState1 initialWorld ∧
            Denote.evalExpr oracle fields dState1 vExpr = some (ty.clean w).val
      | .rev bytes cp =>
          Denote.execStmtList oracle fields dState vPre = .revertWithData bytes ∧
          SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld
      | .outOfFuel => False) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assignLocal name ty rhs] (vPre ++ [Stmt.assignVar verName vExpr]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_assignLocal]
  have h1 := hExpr sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEval1⟩
      rw [execStmtList_append_continue _ hExec1, execStmtList_singleton]
      have hAsgn : Denote.execStmt oracle fields dSt1 (.assignVar verName vExpr) =
          .continue { dSt1 with bindings := Denote.bindValue dSt1.bindings verName (ty.clean w).val } := by
        unfold Denote.execStmt
        rw [hEval1]
      rw [hAsgn]
      exact ⟨⟨_, rfl, setLocal_preserves_refines hRef1 (ty.clean w) hMap hInj⟩, hAddr1⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Local variable assignment (`assignLocal name ty rhs` ↔ `vPre ++ [Stmt.assignVar verName vExpr]`)
    when `localMap name = some verName`, `localMap.injectiveOn`, and `rhs` produces a `ty`-clean word. -/
theorem stmtSliceRefines_assignLocal
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {name verName : String} {ty : SolType} {rhs : SolExpr}
    {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hExpr : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld rhs vPre vExpr)
    (hClean : ∀ sState w sState1,
      (evalExpr fuel c oracle assumed sState rhs).toOne = .ok w sState1 → ty.clean w = w)
    (hMap : localMapOut name = some verName)
    (hInj : localMapOut.injectiveOn) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assignLocal name ty rhs] (vPre ++ [Stmt.assignVar verName vExpr]) := by
  refine stmtSliceRefines_assignLocal_cleaned hMap hInj (fun sState dState hRef => ?_)
  have h1 := hExpr sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState rhs).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rw [hClean sState w sSt1 hOne]
      exact h1
  | rev _ _ => rw [hOne] at h1; exact h1
  | outOfFuel => rw [hOne] at h1; exact h1

/-- Lower paired optional Verity target names and RHS expressions to sequential `Stmt.assignVar`s
    (skipping `none` wildcard components, matching `Eval.bindTupleLocals`). -/
def zipTupleAssignStmts : List (Option String) → List Compiler.CompilationModel.Expr → List Stmt
  | [], _ => []
  | _, [] => []
  | none :: verNames, _ :: vExprs => zipTupleAssignStmts verNames vExprs
  | some verName :: verNames, vExpr :: vExprs =>
      Stmt.assignVar verName vExpr :: zipTupleAssignStmts verNames vExprs

/-- Alignment between `SolAST` optional tuple targets and Verity optional tuple targets under `localMap`. -/
inductive TupleTargetsAligned (localMap : LocalMap) :
    List (Option String) → List (Option String) → Prop where
  | nil : TupleTargetsAligned localMap [] []
  | cons_none {solRest verRest} :
      TupleTargetsAligned localMap solRest verRest →
      TupleTargetsAligned localMap (none :: solRest) (none :: verRest)
  | cons_some {solName verName solRest verRest} :
      localMap solName = some verName →
      TupleTargetsAligned localMap solRest verRest →
      TupleTargetsAligned localMap (some solName :: solRest) (some verName :: verRest)

theorem TupleTargetsAligned.length_eq {localMap : LocalMap}
    {solNames verNames : List (Option String)}
    (h : TupleTargetsAligned localMap solNames verNames) :
    solNames.length = verNames.length := by
  induction h with
  | nil => rfl
  | cons_none _ ih => exact congrArg Nat.succ ih
  | cons_some _ _ ih => exact congrArg Nat.succ ih

theorem bindTupleLocals_contractAddress (exec : SolcoreExecState) :
    ∀ (names : List (Option String)) (vals : List Word),
      (bindTupleLocals exec names vals).contractAddress = exec.contractAddress
  | [], _ => rfl
  | _ :: _, [] => rfl
  | none :: ns, _ :: vs => bindTupleLocals_contractAddress exec ns vs
  | some name :: ns, v :: vs =>
      (bindTupleLocals_contractAddress (exec.setLocal name v) ns vs).trans rfl

private theorem evalExprList_some_length
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {vExprs : List Compiler.CompilationModel.Expr} {ns : List Nat}
    (h : Denote.evalExprList oracle fields dState vExprs = some ns) :
    vExprs.length = ns.length := by
  induction vExprs generalizing ns with
  | nil =>
      rw [denoteEvalExprList_nil] at h
      injection h with hEq
      subst hEq
      rfl
  | cons e rest ih =>
      rw [denoteEvalExprList_cons] at h
      cases hd : Denote.evalExpr oracle fields dState e with
      | none => rw [hd] at h; cases h
      | some v =>
          rw [hd] at h
          dsimp only at h
          cases ht : Denote.evalExprList oracle fields dState rest with
          | none => rw [ht] at h; cases h
          | some vs =>
              rw [ht] at h
              injection h with hEq
              subst hEq
              exact congrArg Nat.succ (ih ht)

private theorem bindTupleLocals_zipTupleAssignStmts_refines
    {oracle : DenoteOracle} {fields : List Field}
    {localMap : LocalMap} {errors : List ErrorDef}
    {initialWorld : Verity.ContractState}
    (hInj : localMap.injectiveOn)
    {solNames verNames : List (Option String)}
    (hTargets : TupleTargetsAligned localMap solNames verNames) :
    ∀ {sSt : SolState} {dSt : DenoteState}
      {vals : List Word} {vExprs : List Compiler.CompilationModel.Expr},
      SolStateRefinesDenote localMap errors sSt dSt initialWorld →
      Denote.evalExprList oracle fields dSt vExprs = some (vals.map (·.val)) →
      (∀ vOpt ∈ verNames, ∀ verName, vOpt = some verName →
        ∀ e ∈ vExprs, ExprIndepOfVar oracle fields verName e) →
      ∃ dStEnd,
        Denote.execStmtList oracle fields dSt (zipTupleAssignStmts verNames vExprs) =
          .continue dStEnd ∧
        SolStateRefinesDenote localMap errors
          { sSt with exec := bindTupleLocals sSt.exec solNames vals }
          dStEnd
          initialWorld := by
  induction hTargets with
  | nil =>
      intro sSt dSt vals vExprs hRef _ _
      cases vals <;> exact ⟨dSt, rfl, hRef⟩
  | @cons_none solRest verRest _ ih =>
      intro sSt dSt vals vExprs hRef hEval hIndep
      cases vExprs with
      | nil =>
          rw [denoteEvalExprList_nil] at hEval
          injection hEval with hMap
          cases vals with
          | nil => exact ⟨dSt, rfl, hRef⟩
          | cons _ _ => cases hMap
      | cons e eRest =>
          rw [denoteEvalExprList_cons] at hEval
          cases hd : Denote.evalExpr oracle fields dSt e with
          | none => rw [hd] at hEval; cases hEval
          | some v =>
              rw [hd] at hEval
              dsimp only at hEval
              cases ht : Denote.evalExprList oracle fields dSt eRest with
              | none => rw [ht] at hEval; cases hEval
              | some vs =>
                  rw [ht] at hEval
                  injection hEval with hMap
                  cases vals with
                  | nil => cases hMap
                  | cons w wRest =>
                      simp only [List.map_cons, List.cons.injEq] at hMap
                      exact ih hRef (hMap.2 ▸ ht) (fun vOpt hv verName hSome expr he =>
                        hIndep vOpt (List.Mem.tail _ hv) verName hSome expr (List.Mem.tail _ he))
  | @cons_some solName verName solRest verRest hMapSol _ ih =>
      intro sSt dSt vals vExprs hRef hEval hIndep
      cases vExprs with
      | nil =>
          rw [denoteEvalExprList_nil] at hEval
          injection hEval with hMap
          cases vals with
          | nil => exact ⟨dSt, rfl, hRef⟩
          | cons _ _ => cases hMap
      | cons e eRest =>
          rw [denoteEvalExprList_cons] at hEval
          cases hd : Denote.evalExpr oracle fields dSt e with
          | none => rw [hd] at hEval; cases hEval
          | some v =>
              rw [hd] at hEval
              dsimp only at hEval
              cases ht : Denote.evalExprList oracle fields dSt eRest with
              | none => rw [ht] at hEval; cases hEval
              | some vs =>
                  rw [ht] at hEval
                  injection hEval with hMap
                  cases vals with
                  | nil => cases hMap
                  | cons w wRest =>
                      simp only [List.map_cons, List.cons.injEq] at hMap
                      rcases hMap with ⟨rfl, hVsEq⟩
                      let dStNext : DenoteState :=
                        { dSt with bindings := Denote.bindValue dSt.bindings verName w.val }
                      have hStepExec : Denote.execStmt oracle fields dSt (.assignVar verName e) =
                          .continue dStNext := by
                        unfold Denote.execStmt
                        rw [hd]
                      have hStepRef : SolStateRefinesDenote localMap errors
                          { sSt with exec := sSt.exec.setLocal solName w } dStNext initialWorld :=
                        setLocal_preserves_refines hRef w hMapSol hInj
                      have hRestEval : Denote.evalExprList oracle fields dStNext eRest =
                          some (wRest.map (·.val)) := by
                        rw [← hVsEq, ← ht]
                        have hEqList : ∀ es : List Compiler.CompilationModel.Expr,
                            (∀ expr ∈ es, ExprIndepOfVar oracle fields verName expr) →
                            Denote.evalExprList oracle fields dStNext es =
                              Denote.evalExprList oracle fields dSt es := by
                          intro es hAll
                          induction es with
                          | nil => rfl
                          | cons ex exs ihL =>
                              rw [denoteEvalExprList_cons, denoteEvalExprList_cons,
                                hAll ex (List.Mem.head _),
                                ihL (fun y hy => hAll y (List.Mem.tail _ hy))]
                        exact hEqList eRest (fun expr he =>
                          hIndep (some verName) (List.Mem.head _) verName rfl expr
                            (List.Mem.tail _ he))
                      rcases ih hStepRef hRestEval (fun vOpt hv vn hSome expr he =>
                        hIndep vOpt (List.Mem.tail _ hv) vn hSome expr (List.Mem.tail _ he)) with
                        ⟨dStEnd, hRestExec, hEndRef⟩
                      refine ⟨dStEnd, ?_, hEndRef⟩
                      simp only [zipTupleAssignStmts, execStmtList_cons, hStepExec, hRestExec]

/-- Tuple assignment (`assignTuple names rhs` ↔ `vPre ++ zipTupleAssignStmts verNames vExprs`). -/
theorem stmtSliceRefines_assignTuple
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {names verNames : List (Option String)} {rhs : SolExpr}
    {vPre : List Stmt} {vExprs : List Compiler.CompilationModel.Expr}
    (hMulti : ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld rhs vPre vExprs)
    (hTargets : TupleTargetsAligned localMapOut names verNames)
    (hLenExprs : vExprs.length = verNames.length)
    (hInj : localMapOut.injectiveOn)
    (hIndep : ∀ vOpt ∈ verNames, ∀ verName, vOpt = some verName →
      ∀ e ∈ vExprs, ExprIndepOfVar oracle fields verName e) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assignTuple names rhs] (vPre ++ zipTupleAssignStmts verNames vExprs) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_assignTuple]
  have h1 := hMulti sState dState hRef
  cases hEval : evalExpr fuel c oracle assumed sState rhs with
  | ok vals sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEvalList⟩
      have hValsLen : vals.length = names.length := by
        have h1Len := evalExprList_some_length hEvalList
        have hTargetsLen := hTargets.length_eq
        rw [List.length_map] at h1Len
        omega
      have hBne : (vals.length == names.length) = true := beq_iff_eq.mpr hValsLen
      rw [if_pos hBne, execStmtList_append_continue _ hExec1]
      rcases bindTupleLocals_zipTupleAssignStmts_refines hInj hTargets hRef1 hEvalList hIndep with
        ⟨dStEnd, hZipExec, hEndRef⟩
      rw [hZipExec]
      refine ⟨⟨dStEnd, rfl, hEndRef⟩, ?_⟩
      dsimp [SolOutcomePreservesContractAddr]
      exact (bindTupleLocals_contractAddress sSt1.exec names vals).trans hAddr1
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Convenience specialization of `stmtSliceRefines_assignTuple` when `vExprs` are fresh
    compiler temporaries (`tmpNames.map .localVar`) disjoint from `localMapOut`. -/
theorem stmtSliceRefines_assignTuple_temps
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {names verNames : List (Option String)} {rhs : SolExpr}
    {vPre : List Stmt} {tmpNames : List String}
    (hMulti : ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld rhs vPre (tmpNames.map .localVar))
    (hTargets : TupleTargetsAligned localMapOut names verNames)
    (hLen : tmpNames.length = verNames.length)
    (hInj : localMapOut.injectiveOn)
    (hDisj : ∀ t ∈ tmpNames, localMapOut.disjointTarget t) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assignTuple names rhs] (vPre ++ zipTupleAssignStmts verNames (tmpNames.map .localVar)) := by
  have hInTarget : ∀ vOpt ∈ verNames, ∀ verName, vOpt = some verName →
      ∃ solName, localMapOut solName = some verName := by
    clear hMulti hLen
    induction hTargets with
    | nil => intro _ hm; cases hm
    | cons_none _ ih =>
        intro vOpt hm verName hSome
        cases hm with
        | head => cases hSome
        | tail _ hTail => exact ih vOpt hTail verName hSome
    | @cons_some solName vn _ _ hMapSol _ ih =>
        intro vOpt hm verName hSome
        cases hm with
        | head =>
            injection hSome with hEq
            subst hEq
            exact ⟨solName, hMapSol⟩
        | tail _ hTail => exact ih vOpt hTail verName hSome
  refine stmtSliceRefines_assignTuple hMulti hTargets (by simp [hLen]) hInj ?_
  intro vOpt hv verName hSome expr he
  rcases hInTarget vOpt hv verName hSome with ⟨solName, hMapSol⟩
  rw [List.mem_map] at he
  rcases he with ⟨t, htMem, rfl⟩
  have hNe : t ≠ verName := fun hEq => by
    subst hEq
    exact hDisj t htMem solName hMapSol
  exact exprIndepOfVar_localVar oracle fields hNe

/-- Expression statement (`exprStmt e` ↔ `vPre`) discarding any returned words of `e`
    while preserving all state mutations and reverts. -/
theorem stmtSliceRefines_exprStmt
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt}
    (hEff : ExprEffectsRefine fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld e vPre) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.exprStmt e] vPre := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_exprStmt]
  have h1 := hEff sState dState hRef
  cases hEval : evalExpr fuel c oracle assumed sState e with
  | ok vals sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1⟩
      exact ⟨⟨dSt1, hExec1, hRef1⟩, hAddr1⟩
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- `exprStmt` corollary for any `ExprMultiRefines` expression. -/
theorem stmtSliceRefines_exprStmt_of_exprMulti
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExprs : List Compiler.CompilationModel.Expr}
    (hMulti : ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld e vPre vExprs) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.exprStmt e] vPre :=
  stmtSliceRefines_exprStmt (exprEffectsRefine_of_exprMulti hMulti)

/-! ## 3. Branching & Short-Circuit Evaluation -/

/-- Branch-sensitive `ifStmt` refinement joining distinct branch post-maps
    `localMapThen` and `localMapElse` into any common post-map `localMapOut`
    (`Submap localMapOut localMapThen` and `Submap localMapOut localMapElse`),
    handling early `.ret` / `.rev` in either or both branches cleanly. -/
theorem stmtSliceRefines_ifStmt_guarded
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapCond localMapThen localMapElse localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {cond : SolExpr} {thenBr elseBr : List SolStmt}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    {vThen vElse : List Stmt}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapCond initialWorld cond vCondPre vCondExpr)
    (hThen : ∀ sSt1 dSt1,
      SolStateRefinesDenote localMapCond errs sSt1 dSt1 initialWorld →
      (∃ wC : Word, wC.val ≠ 0 ∧ Denote.evalExpr oracle fields dSt1 vCondExpr = some wC.val) →
      SolOutcomeRefinesStmtOutcome sSt1.exec.contractAddress localMapThen errs initialWorld
        (evalStmtList fuel c oracle assumed innerBody sSt1 thenBr)
        (Denote.execStmtList oracle fields dSt1 vThen) ∧
      SolOutcomePreservesContractAddr sSt1.exec.contractAddress
        (evalStmtList fuel c oracle assumed innerBody sSt1 thenBr))
    (hElse : ∀ sSt1 dSt1,
      SolStateRefinesDenote localMapCond errs sSt1 dSt1 initialWorld →
      Denote.evalExpr oracle fields dSt1 vCondExpr = some 0 →
      SolOutcomeRefinesStmtOutcome sSt1.exec.contractAddress localMapElse errs initialWorld
        (evalStmtList fuel c oracle assumed innerBody sSt1 elseBr)
        (Denote.execStmtList oracle fields dSt1 vElse) ∧
      SolOutcomePreservesContractAddr sSt1.exec.contractAddress
        (evalStmtList fuel c oracle assumed innerBody sSt1 elseBr))
    (hSubThen : LocalMap.Submap localMapOut localMapThen)
    (hSubElse : LocalMap.Submap localMapOut localMapElse) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.ifStmt cond thenBr elseBr]
      (vCondPre ++ [Stmt.ite vCondExpr vThen vElse]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_ifStmt]
  have h1 := hCond sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState cond).toOne with
  | ok wC sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExec1, hRef1, hEval1⟩
      rw [execStmtList_append_continue _ hExec1, execStmtList_singleton]
      by_cases hNz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hNz
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr vThen vElse) =
            Denote.execStmtList oracle fields dSt1 vThen := by
          unfold Denote.execStmt
          rw [hEval1]; dsimp only; rw [if_pos hBne]
        rw [if_pos hNz, hIte]
        rcases hThen sSt1 dSt1 hRef1 ⟨wC, hNz, hEval1⟩ with ⟨hOutT, hAddrT⟩
        rw [hAddr1] at hOutT hAddrT
        exact ⟨solOutcomeRefinesStmtOutcome_weaken_localMap hSubThen hOutT, hAddrT⟩
      · have hZero : wC.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hZero]
        have hIte : Denote.execStmt oracle fields dSt1 (.ite vCondExpr vThen vElse) =
            Denote.execStmtList oracle fields dSt1 vElse := by
          unfold Denote.execStmt
          rw [hEval1]; dsimp only; rw [if_neg hNotBne]
        rw [if_neg hNz, hIte]
        rcases hElse sSt1 dSt1 hRef1 (hZero ▸ hEval1) with ⟨hOutE, hAddrE⟩
        rw [hAddr1] at hOutE hAddrE
        exact ⟨solOutcomeRefinesStmtOutcome_weaken_localMap hSubElse hOutE, hAddrE⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Compositional `ifStmt` refinement (`SolStmt.ifStmt cond thenBr elseBr` ↔
    `vCondPre ++ [Stmt.ite vCondExpr vThen vElse]`), joining `localMapThen` and `localMapElse`
    to `localMapOut` (`LocalMap.inter localMapThen localMapElse` or any common submap). -/
theorem stmtSliceRefines_ifStmt
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapCond localMapThen localMapElse localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {cond : SolExpr} {thenBr elseBr : List SolStmt}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    {vThen vElse : List Stmt}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapCond initialWorld cond vCondPre vCondExpr)
    (hThen : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapCond localMapThen initialWorld thenBr vThen)
    (hElse : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapCond localMapElse initialWorld elseBr vElse)
    (hSubThen : LocalMap.Submap localMapOut localMapThen)
    (hSubElse : LocalMap.Submap localMapOut localMapElse) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.ifStmt cond thenBr elseBr]
      (vCondPre ++ [Stmt.ite vCondExpr vThen vElse]) :=
  stmtSliceRefines_ifStmt_guarded hCond
    (fun sSt1 dSt1 hRef1 _ => hThen sSt1 dSt1 hRef1)
    (fun sSt1 dSt1 hRef1 _ => hElse sSt1 dSt1 hRef1)
    hSubThen hSubElse

/-- Verity expression encoding `e != 0` (`! (e == 0)`), normalizing any word to `0` or `1`. -/
def verityNeqZero (e : Compiler.CompilationModel.Expr) : Compiler.CompilationModel.Expr :=
  .logicalNot (.eq e (.literal 0))

theorem evalExpr_verityNeqZero
    {oracle : DenoteOracle} {fields : List Field} {dState : DenoteState}
    {e : Compiler.CompilationModel.Expr} {w : Word}
    (hEval : Denote.evalExpr oracle fields dState e = some w.val) :
    Denote.evalExpr oracle fields dState (verityNeqZero e) =
      some (wordOfBool (w.val != 0)).val := by
  have hLit0 : Denote.evalExpr oracle fields dState (.literal 0) = some 0 := rfl
  have hEq0 : Denote.evalExpr oracle fields dState (.eq e (.literal 0)) =
      some (Denote.boolWord (decide (w.val = 0))) := by
    unfold Denote.evalExpr
    rw [hEval, hLit0]
    rfl
  unfold verityNeqZero Denote.evalExpr
  change (Denote.evalExpr oracle fields dState (.eq e (.literal 0))).bind
    (fun value => pure (Denote.boolWord (decide (value = 0)))) =
    some (wordOfBool (w.val != 0)).val
  rw [hEq0, wordOfBool_val]
  by_cases hz : w.val = 0
  · simp [hz, Denote.boolWord]
  · have hBne : (w.val != 0) = true := bne_iff_ne.mpr hz
    simp [hz, hBne, Denote.boolWord]

/-- Short-circuit logical AND (`SolExpr.binOp .logAnd ty checked lhs rhs`) against
    `[Stmt.letVar tmp (.literal 0)] ++ vLhsPre ++ [Stmt.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) []]`. -/
theorem shortCircuit_logAnd_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt}
    {vLhs vRhs : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hLhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld lhs vLhsPre vLhs)
    (hRhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld rhs vRhsPre vRhs)
    (hDisj : localMap.disjointTarget tmp)
    (hPresLhs : StmtsPreserveVar oracle fields tmp vLhsPre) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.binOp .logAnd ty checked lhs rhs)
      ([Stmt.letVar tmp (.literal 0)] ++ vLhsPre ++
        [Stmt.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) []])
      (.localVar tmp) := by
  intro sState dState hRef
  rw [evalExpr_logAnd]
  let dSt0 : DenoteState :=
    { dState with bindings := Denote.bindValue dState.bindings tmp 0 }
  have hLet0 : Denote.execStmtList oracle fields dState [Stmt.letVar tmp (.literal 0)] =
      .continue dSt0 := rfl
  have hRef0 : SolStateRefinesDenote localMap errs sState dSt0 initialWorld :=
    bindTemp_preserves_refines hRef 0 hDisj
  have h1 := hLhs sState dSt0 hRef0
  cases hOneL : (evalExpr fuel c oracle assumed sState lhs).toOne with
  | ok wL sSt1 =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecL, hRef1, hEvalL⟩
      have hPreL : Denote.execStmtList oracle fields dState ([Stmt.letVar tmp (.literal 0)] ++ vLhsPre) =
          .continue dSt1 :=
        (execStmtList_append_continue _ hLet0).trans hExecL
      by_cases hz : wL.val = 0
      · rw [if_pos hz]
        have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) []) =
            .continue dSt1 := by
          unfold Denote.execStmt
          rw [hEvalL]; dsimp only; rw [if_neg hNotBne, execStmtList_nil]
        have hTmp0 : Denote.lookupValue dSt1.bindings tmp = 0 := by
          rw [hPresLhs dSt0 dSt1 hExecL]
          simp [dSt0, Denote.lookupValue, Denote.bindValue]
        refine ⟨hAddr1, dSt1, ?_, hRef1, ?_⟩
        · rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte]
        · exact congrArg some hTmp0
      · rw [if_neg hz]
        have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hz
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) []) =
            Denote.execStmtList oracle fields dSt1
              (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) := by
          unfold Denote.execStmt
          rw [hEvalL]; dsimp only; rw [if_pos hBne]
        have h2 := hRhs sSt1 dSt1 hRef1
        cases hOneR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
        | ok wR sSt2 =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecR, hRef2, hEvalR⟩
            have hNeq : Denote.evalExpr oracle fields dSt2 (verityNeqZero vRhs) =
                some (wordOfBool (wR.val != 0)).val :=
              evalExpr_verityNeqZero hEvalR
            let dStEnd : DenoteState :=
              { dSt2 with bindings :=
                  Denote.bindValue dSt2.bindings tmp (wordOfBool (wR.val != 0)).val }
            have hAsgn : Denote.execStmt oracle fields dSt2
                (.assignVar tmp (verityNeqZero vRhs)) = .continue dStEnd := by
              unfold Denote.execStmt
              rw [hNeq]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 _ hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte,
                execStmtList_append_continue _ hExecR, execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneR] at h2
            exact False.elim h2
  | rev bytes cp =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [List.append_assoc, execStmtList_append_continue _ hLet0]
      exact execStmtList_append_revertWithData _ hExecRev
  | outOfFuel =>
      rw [hOneL] at h1
      exact False.elim h1

/-- Exact `Import.lean` line 6069 short-circuit `&&` lowering
    (`vLhsPre ++ [Stmt.letVar tmp vLhs, Stmt.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp vRhs]) []]`)
    when `rhs` produces canonical `SolType.bool` words (`val ≤ 1`). -/
theorem shortCircuit_logAnd_import_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt}
    {vLhs vRhs : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hLhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld lhs vLhsPre vLhs)
    (hRhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld rhs vRhsPre vRhs)
    (hRhsBool : ∀ sSt w sSt1,
      (evalExpr fuel c oracle assumed sSt rhs).toOne = .ok w sSt1 → SolType.bool.inRange w = true)
    (hDisj : localMap.disjointTarget tmp)
    (hIndepLhs : ExprIndepOfVar oracle fields tmp vLhs) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.binOp .logAnd ty checked lhs rhs)
      (vLhsPre ++ [Stmt.letVar tmp vLhs, Stmt.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp vRhs]) []])
      (.localVar tmp) := by
  intro sState dState hRef
  rw [evalExpr_logAnd]
  have h1 := hLhs sState dState hRef
  cases hOneL : (evalExpr fuel c oracle assumed sState lhs).toOne with
  | ok wL sSt1 =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecL, hRef1, hEvalL⟩
      let dStTmp : DenoteState :=
        { dSt1 with bindings := Denote.bindValue dSt1.bindings tmp wL.val }
      have hLet : Denote.execStmt oracle fields dSt1 (.letVar tmp vLhs) = .continue dStTmp := by
        unfold Denote.execStmt
        rw [hEvalL]
      have hEvalL_tmp : Denote.evalExpr oracle fields dStTmp vLhs = some wL.val := by
        rw [hIndepLhs dSt1 wL.val, hEvalL]
      have hRefTmp : SolStateRefinesDenote localMap errs sSt1 dStTmp initialWorld :=
        bindTemp_preserves_refines hRef1 wL.val hDisj
      by_cases hz : wL.val = 0
      · rw [if_pos hz]
        have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
        have hIte : Denote.execStmt oracle fields dStTmp
            (.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp vRhs]) []) = .continue dStTmp := by
          unfold Denote.execStmt
          rw [hEvalL_tmp]; dsimp only; rw [if_neg hNotBne, execStmtList_nil]
        refine ⟨hAddr1, dStTmp, ?_, hRefTmp, ?_⟩
        · rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
          dsimp only
          rw [execStmtList_singleton, hIte]
        · unfold Denote.evalExpr
          simp [dStTmp, Denote.lookupValue, Denote.bindValue, hz]
      · rw [if_neg hz]
        have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hz
        have hIte : Denote.execStmt oracle fields dStTmp
            (.ite vLhs (vRhsPre ++ [Stmt.assignVar tmp vRhs]) []) =
            Denote.execStmtList oracle fields dStTmp (vRhsPre ++ [Stmt.assignVar tmp vRhs]) := by
          unfold Denote.execStmt
          rw [hEvalL_tmp]; dsimp only; rw [if_pos hBne]
        have h2 := hRhs sSt1 dStTmp hRefTmp
        cases hOneR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
        | ok wR sSt2 =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecR, hRef2, hEvalR⟩
            have hInR := hRhsBool sSt1 wR sSt2 hOneR
            simp only [SolType.inRange, decide_eq_true_eq] at hInR
            have hwR_eq : wR.val = (wordOfBool (wR.val != 0)).val := by
              by_cases hrz : wR.val = 0
              · simp [hrz]
              · have hr1 : wR.val = 1 := by omega
                have hrBne : (wR.val != 0) = true := bne_iff_ne.mpr hrz
                rw [hrBne, wordOfBool_true, wordOfNatModulo_one_val, hr1]
            let dStEnd : DenoteState :=
              { dSt2 with bindings := Denote.bindValue dSt2.bindings tmp wR.val }
            have hAsgn : Denote.execStmt oracle fields dSt2 (.assignVar tmp vRhs) =
                .continue dStEnd := by
              unfold Denote.execStmt
              rw [hEvalR]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 wR.val hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
              dsimp only
              rw [execStmtList_singleton, hIte, execStmtList_append_continue _ hExecR,
                execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              rw [← hwR_eq]
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
            dsimp only
            rw [execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneR] at h2
            exact False.elim h2
  | rev bytes cp =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
  | outOfFuel =>
      rw [hOneL] at h1
      exact False.elim h1

/-- Short-circuit logical OR (`SolExpr.binOp .logOr ty checked lhs rhs`) against
    `[Stmt.letVar tmp (.literal 1)] ++ vLhsPre ++ [Stmt.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)])]`. -/
theorem shortCircuit_logOr_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt}
    {vLhs vRhs : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hLhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld lhs vLhsPre vLhs)
    (hRhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld rhs vRhsPre vRhs)
    (hDisj : localMap.disjointTarget tmp)
    (hPresLhs : StmtsPreserveVar oracle fields tmp vLhsPre) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.binOp .logOr ty checked lhs rhs)
      ([Stmt.letVar tmp (.literal 1)] ++ vLhsPre ++
        [Stmt.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)])])
      (.localVar tmp) := by
  intro sState dState hRef
  rw [evalExpr_logOr]
  have hNorm1 : Denote.wordNormalize 1 = 1 :=
    wordNormalize_eq_of_lt (Nat.one_lt_two_pow (by decide))
  let dSt0 : DenoteState :=
    { dState with bindings := Denote.bindValue dState.bindings tmp 1 }
  have hLet1 : Denote.execStmtList oracle fields dState [Stmt.letVar tmp (.literal 1)] =
      .continue dSt0 := by
    rw [execStmtList_singleton]
    unfold Denote.execStmt Denote.evalExpr
    rw [hNorm1]
  have hRef0 : SolStateRefinesDenote localMap errs sState dSt0 initialWorld :=
    bindTemp_preserves_refines hRef 1 hDisj
  have h1 := hLhs sState dSt0 hRef0
  cases hOneL : (evalExpr fuel c oracle assumed sState lhs).toOne with
  | ok wL sSt1 =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecL, hRef1, hEvalL⟩
      have hPreL : Denote.execStmtList oracle fields dState ([Stmt.letVar tmp (.literal 1)] ++ vLhsPre) =
          .continue dSt1 :=
        (execStmtList_append_continue _ hLet1).trans hExecL
      by_cases hNz : wL.val ≠ 0
      · rw [if_pos hNz]
        have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hNz
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)])) =
            .continue dSt1 := by
          unfold Denote.execStmt
          rw [hEvalL]; dsimp only; rw [if_pos hBne, execStmtList_nil]
        have hTmp1 : Denote.lookupValue dSt1.bindings tmp = 1 := by
          rw [hPresLhs dSt0 dSt1 hExecL]
          simp [dSt0, Denote.lookupValue, Denote.bindValue]
        refine ⟨hAddr1, dSt1, ?_, hRef1, ?_⟩
        · rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte]
        · unfold Denote.evalExpr
          rw [hTmp1, wordOfNatModulo_one_val]
      · rw [if_neg hNz]
        have hz : wL.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)])) =
            Denote.execStmtList oracle fields dSt1
              (vRhsPre ++ [Stmt.assignVar tmp (verityNeqZero vRhs)]) := by
          unfold Denote.execStmt
          rw [hEvalL]; dsimp only; rw [if_neg hNotBne]
        have h2 := hRhs sSt1 dSt1 hRef1
        cases hOneR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
        | ok wR sSt2 =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecR, hRef2, hEvalR⟩
            have hNeq : Denote.evalExpr oracle fields dSt2 (verityNeqZero vRhs) =
                some (wordOfBool (wR.val != 0)).val :=
              evalExpr_verityNeqZero hEvalR
            let dStEnd : DenoteState :=
              { dSt2 with bindings :=
                  Denote.bindValue dSt2.bindings tmp (wordOfBool (wR.val != 0)).val }
            have hAsgn : Denote.execStmt oracle fields dSt2
                (.assignVar tmp (verityNeqZero vRhs)) = .continue dStEnd := by
              unfold Denote.execStmt
              rw [hNeq]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 _ hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte,
                execStmtList_append_continue _ hExecR, execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hPreL, execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneR] at h2
            exact False.elim h2
  | rev bytes cp =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      refine ⟨?_, hSnap⟩
      rw [List.append_assoc, execStmtList_append_continue _ hLet1]
      exact execStmtList_append_revertWithData _ hExecRev
  | outOfFuel =>
      rw [hOneL] at h1
      exact False.elim h1

/-- Exact `Import.lean` line 6070 short-circuit `||` lowering
    (`vLhsPre ++ [Stmt.letVar tmp vLhs, Stmt.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp vRhs])]`)
    when `lhs` and `rhs` produce canonical `SolType.bool` words (`val ≤ 1`). -/
theorem shortCircuit_logOr_import_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {ty : SolType} {checked : Bool} {lhs rhs : SolExpr}
    {vLhsPre vRhsPre : List Stmt}
    {vLhs vRhs : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hLhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld lhs vLhsPre vLhs)
    (hRhs : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld rhs vRhsPre vRhs)
    (hLhsBool : ∀ sSt w sSt1,
      (evalExpr fuel c oracle assumed sSt lhs).toOne = .ok w sSt1 → SolType.bool.inRange w = true)
    (hRhsBool : ∀ sSt w sSt1,
      (evalExpr fuel c oracle assumed sSt rhs).toOne = .ok w sSt1 → SolType.bool.inRange w = true)
    (hDisj : localMap.disjointTarget tmp)
    (hIndepLhs : ExprIndepOfVar oracle fields tmp vLhs) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.binOp .logOr ty checked lhs rhs)
      (vLhsPre ++ [Stmt.letVar tmp vLhs, Stmt.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp vRhs])])
      (.localVar tmp) := by
  intro sState dState hRef
  rw [evalExpr_logOr]
  have h1 := hLhs sState dState hRef
  cases hOneL : (evalExpr fuel c oracle assumed sState lhs).toOne with
  | ok wL sSt1 =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecL, hRef1, hEvalL⟩
      let dStTmp : DenoteState :=
        { dSt1 with bindings := Denote.bindValue dSt1.bindings tmp wL.val }
      have hLet : Denote.execStmt oracle fields dSt1 (.letVar tmp vLhs) = .continue dStTmp := by
        unfold Denote.execStmt
        rw [hEvalL]
      have hEvalL_tmp : Denote.evalExpr oracle fields dStTmp vLhs = some wL.val := by
        rw [hIndepLhs dSt1 wL.val, hEvalL]
      have hRefTmp : SolStateRefinesDenote localMap errs sSt1 dStTmp initialWorld :=
        bindTemp_preserves_refines hRef1 wL.val hDisj
      by_cases hNz : wL.val ≠ 0
      · rw [if_pos hNz]
        have hInL := hLhsBool sState wL sSt1 hOneL
        simp only [SolType.inRange, decide_eq_true_eq] at hInL
        have hwL1 : wL.val = 1 := by omega
        have hBne : (wL.val != 0) = true := bne_iff_ne.mpr hNz
        have hIte : Denote.execStmt oracle fields dStTmp
            (.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp vRhs])) = .continue dStTmp := by
          unfold Denote.execStmt
          rw [hEvalL_tmp]; dsimp only; rw [if_pos hBne, execStmtList_nil]
        refine ⟨hAddr1, dStTmp, ?_, hRefTmp, ?_⟩
        · rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
          dsimp only
          rw [execStmtList_singleton, hIte]
        · rw [wordOfNatModulo_one_val]
          unfold Denote.evalExpr
          simp [dStTmp, Denote.lookupValue, Denote.bindValue, hwL1]
      · rw [if_neg hNz]
        have hz : wL.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wL.val != 0) = true) := by simp [hz]
        have hIte : Denote.execStmt oracle fields dStTmp
            (.ite vLhs [] (vRhsPre ++ [Stmt.assignVar tmp vRhs])) =
            Denote.execStmtList oracle fields dStTmp (vRhsPre ++ [Stmt.assignVar tmp vRhs]) := by
          unfold Denote.execStmt
          rw [hEvalL_tmp]; dsimp only; rw [if_neg hNotBne]
        have h2 := hRhs sSt1 dStTmp hRefTmp
        cases hOneR : (evalExpr fuel c oracle assumed sSt1 rhs).toOne with
        | ok wR sSt2 =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecR, hRef2, hEvalR⟩
            have hInR := hRhsBool sSt1 wR sSt2 hOneR
            simp only [SolType.inRange, decide_eq_true_eq] at hInR
            have hwR_eq : wR.val = (wordOfBool (wR.val != 0)).val := by
              by_cases hrz : wR.val = 0
              · simp [hrz]
              · have hr1 : wR.val = 1 := by omega
                have hrBne : (wR.val != 0) = true := bne_iff_ne.mpr hrz
                rw [hrBne, wordOfBool_true, wordOfNatModulo_one_val, hr1]
            let dStEnd : DenoteState :=
              { dSt2 with bindings := Denote.bindValue dSt2.bindings tmp wR.val }
            have hAsgn : Denote.execStmt oracle fields dSt2 (.assignVar tmp vRhs) =
                .continue dStEnd := by
              unfold Denote.execStmt
              rw [hEvalR]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 wR.val hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
              dsimp only
              rw [execStmtList_singleton, hIte, execStmtList_append_continue _ hExecR,
                execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              rw [← hwR_eq]
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneR] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hExecL, execStmtList_cons, hLet]
            dsimp only
            rw [execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneR] at h2
            exact False.elim h2
  | rev bytes cp =>
      rw [hOneL] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
  | outOfFuel =>
      rw [hOneL] at h1
      exact False.elim h1

/-- Ternary `SolExpr.cond condE thenE elseE` refinement against Verity's statement-level
    `vCondPre ++ [Stmt.ite vCond (vThenPre ++ [Stmt.assignVar tmp vThen]) (vElsePre ++ [Stmt.assignVar tmp vElse])]`. -/
theorem condExpr_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {condE thenE elseE : SolExpr}
    {vCondPre vThenPre vElsePre : List Stmt}
    {vCond vThen vElse : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld condE vCondPre vCond)
    (hThen : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld thenE vThenPre vThen)
    (hElse : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld elseE vElsePre vElse)
    (hDisj : localMap.disjointTarget tmp) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.cond condE thenE elseE)
      (vCondPre ++
        [Stmt.ite vCond
          (vThenPre ++ [Stmt.assignVar tmp vThen])
          (vElsePre ++ [Stmt.assignVar tmp vElse])])
      (.localVar tmp) := by
  intro sState dState hRef
  rw [evalExpr_cond]
  have h1 := hCond sState dState hRef
  cases hOneC : (evalExpr fuel c oracle assumed sState condE).toOne with
  | ok wC sSt1 =>
      rw [hOneC] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
      by_cases hNz : wC.val ≠ 0
      · rw [if_pos hNz]
        have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hNz
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vCond (vThenPre ++ [Stmt.assignVar tmp vThen])
              (vElsePre ++ [Stmt.assignVar tmp vElse])) =
            Denote.execStmtList oracle fields dSt1 (vThenPre ++ [Stmt.assignVar tmp vThen]) := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_pos hBne]
        have h2 := hThen sSt1 dSt1 hRef1
        cases hOneT : (evalExpr fuel c oracle assumed sSt1 thenE).toOne with
        | ok wT sSt2 =>
            rw [hOneT] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecT, hRef2, hEvalT⟩
            let dStEnd : DenoteState :=
              { dSt2 with bindings := Denote.bindValue dSt2.bindings tmp wT.val }
            have hAsgn : Denote.execStmt oracle fields dSt2 (.assignVar tmp vThen) =
                .continue dStEnd := by
              unfold Denote.execStmt
              rw [hEvalT]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 wT.val hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hExecC, execStmtList_singleton, hIte,
                execStmtList_append_continue _ hExecT, execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneT] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hExecC, execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneT] at h2
            exact False.elim h2
      · rw [if_neg hNz]
        have hz : wC.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vCond (vThenPre ++ [Stmt.assignVar tmp vThen])
              (vElsePre ++ [Stmt.assignVar tmp vElse])) =
            Denote.execStmtList oracle fields dSt1 (vElsePre ++ [Stmt.assignVar tmp vElse]) := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_neg hNotBne]
        have h2 := hElse sSt1 dSt1 hRef1
        cases hOneE : (evalExpr fuel c oracle assumed sSt1 elseE).toOne with
        | ok wE sSt2 =>
            rw [hOneE] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hAddr2, dSt2, hExecE, hRef2, hEvalE⟩
            let dStEnd : DenoteState :=
              { dSt2 with bindings := Denote.bindValue dSt2.bindings tmp wE.val }
            have hAsgn : Denote.execStmt oracle fields dSt2 (.assignVar tmp vElse) =
                .continue dStEnd := by
              unfold Denote.execStmt
              rw [hEvalE]
            refine ⟨hAddr2.trans hAddr1, dStEnd, ?_,
              bindTemp_preserves_refines hRef2 wE.val hDisj, ?_⟩
            · rw [execStmtList_append_continue _ hExecC, execStmtList_singleton, hIte,
                execStmtList_append_continue _ hExecE, execStmtList_singleton, hAsgn]
            · unfold Denote.evalExpr
              simp [dStEnd, Denote.lookupValue, Denote.bindValue]
        | rev bytes cp =>
            rw [hOneE] at h2
            dsimp only at h2 ⊢
            rcases h2 with ⟨hExecRev, hSnap⟩
            rw [hAddr1] at hSnap
            refine ⟨?_, hSnap⟩
            rw [execStmtList_append_continue _ hExecC, execStmtList_singleton, hIte]
            exact execStmtList_append_revertWithData _ hExecRev
        | outOfFuel =>
            rw [hOneE] at h2
            exact False.elim h2
  | rev bytes cp =>
      rw [hOneC] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
  | outOfFuel =>
      rw [hOneC] at h1
      exact False.elim h1

/-- Exact `Import.lean` `lowerConditional` (line 6458) lowering of `SolExpr.cond` with
    `Stmt.letVar tmp (.literal 0)` initialization before `Stmt.ite`. -/
theorem condExpr_import_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMap : LocalMap} {initialWorld : Verity.ContractState}
    {condE thenE elseE : SolExpr}
    {vCondPre vThenPre vElsePre : List Stmt}
    {vCond vThen vElse : Compiler.CompilationModel.Expr}
    {tmp : String}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld condE vCondPre vCond)
    (hThen : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld thenE vThenPre vThen)
    (hElse : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld elseE vElsePre vElse)
    (hDisj : localMap.disjointTarget tmp)
    (hIndepCond : ExprIndepOfVar oracle fields tmp vCond) :
    ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      (.cond condE thenE elseE)
      (vCondPre ++
        [Stmt.letVar tmp (.literal 0),
         Stmt.ite vCond
          (vThenPre ++ [Stmt.assignVar tmp vThen])
          (vElsePre ++ [Stmt.assignVar tmp vElse])])
      (.localVar tmp) := by
  have hCondExt : ExprOneRefines fuel c errs oracle assumed fields localMap localMap initialWorld
      condE (vCondPre ++ [Stmt.letVar tmp (.literal 0)]) vCond := by
    intro sState dState hRef
    have h1 := hCond sState dState hRef
    cases hOneC : (evalExpr fuel c oracle assumed sState condE).toOne with
    | ok wC sSt1 =>
        rw [hOneC] at h1
        dsimp only at h1 ⊢
        rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
        let dStTmp : DenoteState :=
          { dSt1 with bindings := Denote.bindValue dSt1.bindings tmp 0 }
        refine ⟨hAddr1, dStTmp, ?_, bindTemp_preserves_refines hRef1 0 hDisj, ?_⟩
        · rw [execStmtList_append_continue _ hExecC]
          rfl
        · rw [hIndepCond dSt1 0, hEvalC]
    | rev bytes cp =>
        rw [hOneC] at h1
        dsimp only at h1 ⊢
        rcases h1 with ⟨hExecRev, hSnap⟩
        exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
    | outOfFuel =>
        rw [hOneC] at h1
        exact False.elim h1
  simpa [List.append_assoc] using condExpr_refines hCondExt hThen hElse hDisj

/-- Pure ternary `SolExpr.cond` refinement against `Expr.ite vCond vThen vElse`
    when both branches are pure (`vThenPre = []`, `vElsePre = []` and state-preserving). -/
theorem condExpr_pure_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {condE thenE elseE : SolExpr}
    {vCondPre : List Stmt}
    {vCond vThen vElse : Compiler.CompilationModel.Expr}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld condE vCondPre vCond)
    (hThenPure : ∀ sSt dSt,
      SolStateRefinesDenote localMapOut errs sSt dSt initialWorld →
      ∃ wT, (evalExpr fuel c oracle assumed sSt thenE).toOne = .ok wT sSt ∧
        Denote.evalExpr oracle fields dSt vThen = some wT.val)
    (hElsePure : ∀ sSt dSt,
      SolStateRefinesDenote localMapOut errs sSt dSt initialWorld →
      ∃ wE, (evalExpr fuel c oracle assumed sSt elseE).toOne = .ok wE sSt ∧
        Denote.evalExpr oracle fields dSt vElse = some wE.val) :
    ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld
      (.cond condE thenE elseE) vCondPre (.ite vCond vThen vElse) := by
  intro sState dState hRef
  rw [evalExpr_cond]
  have h1 := hCond sState dState hRef
  cases hOneC : (evalExpr fuel c oracle assumed sState condE).toOne with
  | ok wC sSt1 =>
      rw [hOneC] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
      by_cases hNz : wC.val ≠ 0
      · rw [if_pos hNz]
        rcases hThenPure sSt1 dSt1 hRef1 with ⟨wT, hOneT, hEvalT⟩
        rw [hOneT]
        have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hNz
        refine ⟨hAddr1, dSt1, hExecC, hRef1, ?_⟩
        unfold Denote.evalExpr
        change (Denote.evalExpr oracle fields dSt1 vCond).bind
          (fun condVal => if condVal != 0 then Denote.evalExpr oracle fields dSt1 vThen
            else Denote.evalExpr oracle fields dSt1 vElse) = some wT.val
        rw [hEvalC]
        dsimp only [Bind.bind, Option.bind]
        rw [if_pos hBne, hEvalT]
      · rw [if_neg hNz]
        rcases hElsePure sSt1 dSt1 hRef1 with ⟨wE, hOneE, hEvalE⟩
        rw [hOneE]
        have hz : wC.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        refine ⟨hAddr1, dSt1, hExecC, hRef1, ?_⟩
        unfold Denote.evalExpr
        change (Denote.evalExpr oracle fields dSt1 vCond).bind
          (fun condVal => if condVal != 0 then Denote.evalExpr oracle fields dSt1 vThen
            else Denote.evalExpr oracle fields dSt1 vElse) = some wE.val
        rw [hEvalC]
        dsimp only [Bind.bind, Option.bind]
        rw [if_neg hNotBne, hEvalE]
  | rev bytes cp =>
      rw [hOneC] at h1
      exact h1
  | outOfFuel =>
      rw [hOneC] at h1
      exact False.elim h1

/-! ## 4. Guards, Reverts, Panics, and Rollback -/

/-- `require(cond, "msg")` refinement (`SolStmt.reqString cond msg` ↔
    `vCondPre ++ [Stmt.require vCondExpr msg]`) with exact `Denote.errorStringBytes msg`
    revert payload and frame checkpoint rollback. -/
theorem stmtSliceRefines_reqString
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {msg : String}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld cond vCondPre vCondExpr) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.reqString cond msg] (vCondPre ++ [Stmt.require vCondExpr msg]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_reqString]
  have h1 := hCond sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState cond).toOne with
  | ok wC sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
      rw [execStmtList_append_continue _ hExecC, execStmtList_singleton]
      by_cases hNz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hNz
        have hReq : Denote.execStmt oracle fields dSt1 (.require vCondExpr msg) =
            .continue dSt1 := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_pos hBne]
        rw [if_pos hNz, hReq]
        exact ⟨⟨dSt1, rfl, hRef1⟩, hAddr1⟩
      · have hz : wC.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        have hReq : Denote.execStmt oracle fields dSt1 (.require vCondExpr msg) =
            .revertWithData (Denote.errorStringBytes msg) := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_neg hNotBne]
        rw [if_neg hNz, hReq]
        have hSnap := hRef1.checkpointMatches
        rw [hAddr1] at hSnap
        exact ⟨⟨rfl, hSnap⟩, trivial⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- `customErrorBytes` only reads the definitions with the requested name. -/
theorem customErrorBytes_congr_filter (oracle : DenoteOracle) {sol mdl : List ErrorDef}
    {errName : String} (values : List Nat)
    (h : sol.filter (·.name == errName) = mdl.filter (·.name == errName)) :
    Denote.customErrorBytes oracle sol errName values =
      Denote.customErrorBytes oracle mdl errName values := by
  unfold Denote.customErrorBytes
  rw [h]

/-- Static custom-error well-formedness ensuring `Denote.customErrorBytes` succeeds
    for every runtime argument tuple of length `arity`. -/
def ValidCustomError (errors : List ErrorDef) (errName : String) (arity : Nat) : Prop :=
  ∃ def_,
    errors.filter (·.name == errName) = [def_] ∧
    def_.params.length = arity ∧
    ∃ sigs, def_.params.mapM Denote.customErrorScalarType = some sigs

theorem customErrorBytes_isSome_of_valid
    {errors : List ErrorDef} {errName : String} {arity : Nat}
    (hValid : ValidCustomError errors errName arity)
    (oracle : DenoteOracle) {vals : List Nat} (hLen : vals.length = arity) :
    ∃ bytes, Denote.customErrorBytes oracle errors errName vals = some bytes := by
  rcases hValid with ⟨def_, hFilt, hParamLen, sigs, hSigs⟩
  have hBne : (def_.params.length != vals.length) = false := by
    simp [hParamLen, hLen]
  unfold Denote.customErrorBytes
  simp [hFilt, hBne, hSigs]

/-- Unconditional custom-error `revert Err(args)` refinement
    (`SolStmt.revertError errName args` ↔ `vArgsPre ++ [Stmt.revertError errName vArgExprs]`). -/
theorem stmtSliceRefines_revertError
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {errName : String} {args : List SolExpr}
    {vArgsPre : List Stmt} {vArgExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld args vArgsPre vArgExprs)
    (hErr : ∀ argWords : List Word, argWords.length = args.length →
      ∃ bytes, Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val)) = some bytes)
    (hTab : c.errors.filter (·.name == errName) = errs.filter (·.name == errName)) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.revertError errName args] (vArgsPre ++ [Stmt.revertError errName vArgExprs]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_revertError]
  have h1 := hArgs sState dState hRef
  cases hEval : evalExprList fuel c oracle assumed sState args with
  | ok argWords sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecArgs, hRef1, hEvalArgs⟩
      rw [execStmtList_append_continue _ hExecArgs, execStmtList_singleton]
      rcases hErr argWords (evalExprList_ok_length hEval) with ⟨bytes, hBytes⟩
      have hBytesD : Denote.customErrorBytes oracle dSt1.errors errName (argWords.map (·.val)) =
          some bytes :=
        hRef1.errors_eq ▸ (customErrorBytes_congr_filter oracle _ hTab) ▸ hBytes
      have hRev : Denote.execStmt oracle fields dSt1 (.revertError errName vArgExprs) =
          .revertWithData bytes := by
        unfold Denote.execStmt
        rw [hEvalArgs]; dsimp only; rw [hBytesD]
      simp only [hBytes, Option.getD_some, hRev]
      have hSnap := hRef1.checkpointMatches
      rw [hAddr1] at hSnap
      exact ⟨⟨rfl, hSnap⟩, trivial⟩
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Final step of `require(cond, Err(args))` once `cond` and the arguments have been
    evaluated: continue on a nonzero condition, revert with the custom-error payload
    on zero (both sides). -/
theorem reqError_outcome_refines
    {c : SolContract} {oracle : DenoteOracle} {localMap : LocalMap}
    {initialWorld : Verity.ContractState} {errName : String} {args : List SolExpr}
    {addr : Address} {argWords : List Word} {sSt : SolState} {dSt : DenoteState} {w : Word}
    (hErr : ∀ argWords : List Word, argWords.length = args.length →
      ∃ bytes, Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val)) = some bytes)
    (hTab : c.errors.filter (·.name == errName) = errs.filter (·.name == errName))
    (hLen : argWords.length = args.length)
    (hAddr : sSt.exec.contractAddress = addr)
    (hRef : SolStateRefinesDenote localMap errs sSt dSt initialWorld) :
    SolOutcomeRefinesStmtOutcome addr localMap errs initialWorld
      (if w.val ≠ 0 then .cont sSt else
        .rev ((Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD [])
          sSt.exec.checkpoint)
      (if w.val ≠ 0 then .continue dSt else
        match Denote.customErrorBytes oracle dSt.errors errName (argWords.map (·.val)) with
        | some bytes => .revertWithData bytes
        | none => .revert) ∧
    SolOutcomePreservesContractAddr addr
      (if w.val ≠ 0 then .cont sSt else
        .rev ((Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val))).getD [])
          sSt.exec.checkpoint) := by
  by_cases hNz : w.val ≠ 0
  · simp only [if_pos hNz]
    exact ⟨⟨dSt, rfl, hRef⟩, hAddr⟩
  · simp only [if_neg hNz]
    rcases hErr argWords hLen with ⟨bytes, hBytes⟩
    rw [← hRef.errors_eq, ← customErrorBytes_congr_filter oracle _ hTab, hBytes]
    have hSnap := hRef.checkpointMatches
    rw [hAddr] at hSnap
    exact ⟨⟨rfl, hSnap⟩, trivial⟩

/-- Error arguments with an empty Verity prelude never revert on the `SolAST` side
    and leave a state that still refines the Verity state they started from. -/
theorem exprListRefines_nil_pre_ok
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMapOut : LocalMap}
    {initialWorld : Verity.ContractState}
    {args : List SolExpr} {vArgExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld args [] vArgExprs)
    {sSt : SolState} {dSt : DenoteState}
    (hRef : SolStateRefinesDenote localMapIn errs sSt dSt initialWorld) :
    ∃ argWords sSt2, evalExprList fuel c oracle assumed sSt args = .ok argWords sSt2 ∧
      sSt2.exec.contractAddress = sSt.exec.contractAddress ∧
      SolStateRefinesDenote localMapOut errs sSt2 dSt initialWorld ∧
      Denote.evalExprList oracle fields dSt vArgExprs = some (argWords.map (·.val)) := by
  have h2 := hArgs sSt dSt hRef
  cases hEvalA : evalExprList fuel c oracle assumed sSt args with
  | ok argWords sSt2 =>
      rw [hEvalA] at h2
      rcases h2 with ⟨hAddr2, dSt2, hExecNil, hRef2, hEvalArgs⟩
      rw [execStmtList_nil] at hExecNil
      injection hExecNil with hDEq
      subst hDEq
      exact ⟨argWords, sSt2, rfl, hAddr2, hRef2, hEvalArgs⟩
  | rev bytes cp =>
      rw [hEvalA] at h2
      rcases h2 with ⟨hExecRev, _⟩
      rw [execStmtList_nil] at hExecRev
      cases hExecRev
  | outOfFuel =>
      rw [hEvalA] at h2
      exact False.elim h2

/-- Shared shape of both `require(cond, Err(args))` refinements: `SolAST` evaluates
    `cond`, then (eagerly, as `solc 0.8.35` does) `args`, then tests; the Verity side
    runs `vCondPre` and a final statement `vLast` that continues on a nonzero
    condition and reverts with the custom-error payload on zero. Sound because the
    arguments have an empty Verity prelude (they cannot revert or change state). -/
theorem stmtSliceRefines_reqError_of_last
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    {vArgExprs : List Compiler.CompilationModel.Expr} {vLast : Stmt}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld cond vCondPre vCondExpr)
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapOut localMapOut initialWorld args [] vArgExprs)
    (hErr : ∀ argWords : List Word, argWords.length = args.length →
      ∃ bytes, Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val)) = some bytes)
    (hTab : c.errors.filter (·.name == errName) = errs.filter (·.name == errName))
    (hLast : ∀ (dSt : DenoteState) (w : Word) (vals : List Nat),
      Denote.evalExpr oracle fields dSt vCondExpr = some w.val →
      Denote.evalExprList oracle fields dSt vArgExprs = some vals →
      Denote.execStmt oracle fields dSt vLast =
        if w.val ≠ 0 then .continue dSt else
          match Denote.customErrorBytes oracle dSt.errors errName vals with
          | some bytes => .revertWithData bytes
          | none => .revert) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.reqError cond errName args] (vCondPre ++ [vLast]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_reqError]
  have h1 := hCond sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState cond).toOne with
  | ok wC sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
      rcases exprListRefines_nil_pre_ok hArgs hRef1 with
        ⟨argWords, sSt2, hEvalA, hAddr2, hRef2, hEvalArgs⟩
      rw [execStmtList_append_continue _ hExecC, execStmtList_singleton, hEvalA]
      dsimp only
      rw [hLast dSt1 wC _ hEvalC hEvalArgs]
      exact reqError_outcome_refines hErr hTab (evalExprList_ok_length hEvalA)
        (hAddr2.trans hAddr1) hRef2
  | rev bytes cp =>
      rw [hOne] at h1
      exact ⟨⟨execStmtList_append_revertWithData _ h1.1, h1.2⟩, trivial⟩
  | outOfFuel => rw [hOne] at h1; exact False.elim h1

/-- `require(cond, Err(args))` against a Verity `if`: `SolStmt.reqError cond errName args` ↔
    `vCondPre ++ [Stmt.ite vCondExpr [] [Stmt.revertError errName vArgExprs]]`.
    `solc 0.8.35` evaluates the error arguments even when `cond` holds, while the
    Verity `if` evaluates them only on failure, so the arguments must have an empty
    Verity prelude (no effects, no revert). -/
theorem stmtSliceRefines_reqError
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    {vArgExprs : List Compiler.CompilationModel.Expr}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld cond vCondPre vCondExpr)
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapOut localMapOut initialWorld args [] vArgExprs)
    (hErr : ∀ argWords : List Word, argWords.length = args.length →
      ∃ bytes, Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val)) = some bytes)
    (hTab : c.errors.filter (·.name == errName) = errs.filter (·.name == errName)) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.reqError cond errName args]
      (vCondPre ++ [Stmt.ite vCondExpr [] [Stmt.revertError errName vArgExprs]]) := by
  refine stmtSliceRefines_reqError_of_last hCond hArgs hErr hTab ?_
  intro dSt w vals hC hA
  unfold Denote.execStmt
  rw [hC]
  dsimp only
  by_cases hNz : w.val ≠ 0
  · rw [if_pos (bne_iff_ne.mpr hNz), if_pos hNz, execStmtList_nil]
  · have hz : w.val = 0 := Classical.not_not.mp hNz
    rw [if_neg (by simp [hz]), if_neg hNz, execStmtList_singleton]
    unfold Denote.execStmt
    rw [hA]
    rfl

/-- Direct `Stmt.requireError` refinement (`SolStmt.reqError cond errName args` ↔
    `vCondPre ++ [Stmt.requireError vCondExpr errName vArgExprs]`) when the error
    arguments are pure (`vArgsPre = []`): Verity evaluates them lazily, `solc` eagerly. -/
theorem stmtSliceRefines_reqError_requireError
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {cond : SolExpr} {errName : String} {args : List SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    {vArgExprs : List Compiler.CompilationModel.Expr}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld cond vCondPre vCondExpr)
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapOut localMapOut initialWorld args [] vArgExprs)
    (hErr : ∀ argWords : List Word, argWords.length = args.length →
      ∃ bytes, Denote.customErrorBytes oracle c.errors errName (argWords.map (·.val)) = some bytes)
    (hTab : c.errors.filter (·.name == errName) = errs.filter (·.name == errName)) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.reqError cond errName args]
      (vCondPre ++ [Stmt.requireError vCondExpr errName vArgExprs]) := by
  refine stmtSliceRefines_reqError_of_last hCond hArgs hErr hTab ?_
  intro dSt w vals hC hA
  unfold Denote.execStmt
  rw [hC]
  dsimp only
  by_cases hNz : w.val ≠ 0
  · rw [if_pos (bne_iff_ne.mpr hNz), if_pos hNz]
  · have hz : w.val = 0 := Classical.not_not.mp hNz
    rw [if_neg (by simp [hz]), if_neg hNz, hA]
    rfl


/-- `assert(cond)` refinement (`SolStmt.assertStmt cond` ↔
    `vCondPre ++ [Stmt.ite vCondExpr [] [Stmt.panicCode (.literal 0x01)]]`)
    producing exact `Denote.panicBytes 0x01` on failure. -/
theorem stmtSliceRefines_assertStmt
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {cond : SolExpr}
    {vCondPre : List Stmt} {vCondExpr : Compiler.CompilationModel.Expr}
    (hCond : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld cond vCondPre vCondExpr) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assertStmt cond]
      (vCondPre ++ [Stmt.ite vCondExpr [] [Stmt.panicCode (.literal 0x01)]]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_assertStmt]
  have h1 := hCond sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState cond).toOne with
  | ok wC sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecC, hRef1, hEvalC⟩
      rw [execStmtList_append_continue _ hExecC, execStmtList_singleton]
      by_cases hNz : wC.val ≠ 0
      · have hBne : (wC.val != 0) = true := bne_iff_ne.mpr hNz
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vCondExpr [] [Stmt.panicCode (.literal 0x01)]) = .continue dSt1 := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_pos hBne, execStmtList_nil]
        rw [if_pos hNz, hIte]
        exact ⟨⟨dSt1, rfl, hRef1⟩, hAddr1⟩
      · have hz : wC.val = 0 := Classical.not_not.mp hNz
        have hNotBne : ¬ ((wC.val != 0) = true) := by simp [hz]
        have hNorm1 : Denote.wordNormalize 0x01 = 0x01 :=
          wordNormalize_eq_of_lt (Nat.one_lt_two_pow (by decide))
        have hIte : Denote.execStmt oracle fields dSt1
            (.ite vCondExpr [] [Stmt.panicCode (.literal 0x01)]) =
            .revertWithData (Denote.panicBytes 0x01) := by
          unfold Denote.execStmt
          rw [hEvalC]; dsimp only; rw [if_neg hNotBne, execStmtList_singleton]
          unfold Denote.execStmt Denote.evalExpr
          rw [hNorm1]
        rw [if_neg hNz, hIte]
        have hSnap := hRef1.checkpointMatches
        rw [hAddr1] at hSnap
        exact ⟨⟨rfl, hSnap⟩, trivial⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Explicit frame-rollback corollary: any reverting `StmtSliceRefines` execution rolls back
    through `Transactions.finishFrame` to `initialWorld` with exact revert `bytes` and
    matching `SnapshotMatchesWorld`. -/
theorem revert_rollback_preserves_initialWorld
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {sStmts : List SolStmt} {vStmts : List Stmt}
    {sState : SolState} {dState : DenoteState}
    {bytes : List UInt8} {cp : SolcoreFrameSnapshot}
    (hSlice : StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld sStmts vStmts)
    (hRef : SolStateRefinesDenote localMapIn errs sState dState initialWorld)
    (hRev : evalStmtList fuel c oracle assumed innerBody sState sStmts = .rev bytes cp) :
    Denote.execStmtList oracle fields dState vStmts = .revertWithData bytes ∧
    ∃ frameRes : FrameResult,
      finishFrame initialWorld (Denote.execStmtList oracle fields dState vStmts) = .ok frameRes ∧
      frameRes.success = false ∧
      frameRes.data = bytes ∧
      frameRes.world = initialWorld ∧
      SnapshotMatchesWorld sState.exec.contractAddress cp initialWorld := by
  have hOut := hSlice.outcomeRefines hRef
  rw [hRev] at hOut
  rcases hOut with ⟨hDRev, _⟩
  have hFinish : finishFrame initialWorld (Denote.execStmtList oracle fields dState vStmts) =
      .ok ⟨false, bytes, initialWorld⟩ := by
    rw [hDRev]
    rfl
  have hFrameRef : SolOutcomeRefinesFrameResult sState.exec.contractAddress
      (.rev bytes cp) ⟨false, bytes, initialWorld⟩ := by
    have hLift := solOutcomeRefinesStmtOutcome_to_frameResult
      (sOut := evalStmtList fuel c oracle assumed innerBody sState sStmts)
      (hSlice.outcomeRefines hRef) hFinish
    rwa [hRev] at hLift
  exact ⟨hDRev, ⟨false, bytes, initialWorld⟩, hFinish,
    solOutcomeRefinesFrameResult_revert_rollback hFinish hFrameRef⟩

/-! ## 5. Events & Returns -/

/-- Event emission (`SolStmt.emitEvent eventName args` ↔ `vArgsPre ++ [Stmt.emit eventName vArgExprs]`),
    preserving `journal_len_eq` via `emitLog_preserves_refines`. -/
theorem stmtSliceRefines_emitEvent
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {eventName : String} {args : List SolExpr}
    {vArgsPre : List Stmt} {vArgExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapOut initialWorld args vArgsPre vArgExprs) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.emitEvent eventName args] (vArgsPre ++ [Stmt.emit eventName vArgExprs]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_emitEvent]
  have h1 := hArgs sState dState hRef
  cases hEval : evalExprList fuel c oracle assumed sState args with
  | ok argWords sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecA, hRef1, hEvalArgs⟩
      rw [execStmtList_append_continue _ hExecA, execStmtList_singleton]
      let ev : Verity.Event :=
        { name := eventName
          args := Denote.valuesAsEventArgs (argWords.map (·.val))
          indexedArgs := [] }
      have hEmit : Denote.execStmt oracle fields dSt1 (.emit eventName vArgExprs) =
          .continue { dSt1 with world := { dSt1.world with events := dSt1.world.events ++ [ev] } } := by
        unfold Denote.execStmt
        rw [hEvalArgs]
      rw [hEmit]
      let nameHash :=
        Word.ofNatModulo (Denote.oracleBytesHash oracle eventName.toUTF8.data.toList)
      refine ⟨⟨_, rfl, emitLog_preserves_refines hRef1 argWords nameHash ev⟩, ?_⟩
      dsimp [SolOutcomePreservesContractAddr]
      exact (emitLog_contractAddress sSt1.exec argWords nameHash).trans hAddr1
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Empty return (`SolStmt.returnStmts []` ↔ `[Stmt.stop]`). -/
theorem stmtSliceRefines_returnStmts_empty
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    (localMapIn localMapOut : LocalMap) (initialWorld : Verity.ContractState) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.returnStmts []] [Stmt.stop] := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts, evalExprList_nil, execStmtList_singleton]
  dsimp only
  have hStop : Denote.execStmt oracle fields dState .stop =
      .stop { dState with observedStop := true } := by
    unfold Denote.execStmt
    rfl
  rw [hStop]
  refine ⟨⟨{ dState with observedStop := true },
    Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, hRef.worldMatches, ?_⟩, rfl⟩
  exact hRef.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Multi-value return (`SolStmt.returnStmts es` ↔ `vPre ++ [Stmt.returnValues vExprs]`). -/
theorem stmtSliceRefines_returnStmts_multi
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {es : List SolExpr} {vPre : List Stmt}
    {vExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld es vPre vExprs) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.returnStmts es] (vPre ++ [Stmt.returnValues vExprs]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts]
  have h1 := hArgs sState dState hRef
  cases hEval : evalExprList fuel c oracle assumed sState es with
  | ok retWords sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecPre, hRef1, hEvalExprs⟩
      rw [execStmtList_append_continue _ hExecPre, execStmtList_singleton]
      have hNormWords : (retWords.map (·.val)).map Denote.wordNormalize =
          retWords.map (·.val) := by
        clear hEval hEvalExprs
        induction retWords with
        | nil => rfl
        | cons w ws ih =>
            simp only [List.map_cons, List.cons.injEq]
            exact ⟨wordNormalize_eq_of_lt w.isLt, ih⟩
      let dStEnd : DenoteState :=
        { dSt1 with observedReturnWords := some (retWords.map (·.val)), observedStop := false }
      have hRet : Denote.execStmt oracle fields dSt1 (.returnValues vExprs) = .stop dStEnd := by
        unfold Denote.execStmt
        rw [hEvalExprs]
        dsimp only
        rw [hNormWords]
      rw [hRet]
      refine ⟨⟨dStEnd, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩, hRef1.worldMatches, ?_⟩, hAddr1⟩
      exact hRef1.txEnv_aligned.of_same_env rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Empty return against `[Stmt.returnValues []]` (`SolStmt.returnStmts []` ↔ `[Stmt.returnValues []]`). -/
theorem stmtSliceRefines_returnStmts_empty_returnValues
    (fuel : Nat) (c : SolContract) (oracle : DenoteOracle) (assumed : AssumedSemantics)
    (fields : List Field) (innerBody : Option (List SolStmt))
    (localMapIn localMapOut : LocalMap) (initialWorld : Verity.ContractState) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld [.returnStmts []] [Stmt.returnValues []] :=
  stmtSliceRefines_returnStmts_multi
    (exprListRefines_nil fuel c oracle assumed fields localMapIn initialWorld)

/-- Single-word return (`SolStmt.returnStmts [e]` ↔ `vPre ++ [Stmt.return vExpr]`). -/
theorem stmtSliceRefines_returnStmts_single
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hExpr : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld e vPre vExpr) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.returnStmts [e]] (vPre ++ [Stmt.return vExpr]) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_returnStmts, evalExprList_cons]
  have h1 := hExpr sState dState hRef
  cases hOne : (evalExpr fuel c oracle assumed sState e).toOne with
  | ok w sSt1 =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rw [evalExprList_nil]
      dsimp only
      rcases h1 with ⟨hAddr1, dSt1, hExecPre, hRef1, hEvalE⟩
      rw [execStmtList_append_continue _ hExecPre, execStmtList_singleton]
      let dStEnd : DenoteState :=
        { dSt1 with world := dSt1.world.writePhysicalMemoryValue 0 w.val }
      have hRet : Denote.execStmt oracle fields dSt1 (.return vExpr) = .return w.val dStEnd := by
        unfold Denote.execStmt
        rw [hEvalE]
      rw [hRet]
      have hRefEnd := writeMemory_preserves_refines hRef1 0 w.val
      exact ⟨⟨dStEnd, Or.inl ⟨w, rfl, rfl⟩, hRefEnd.worldMatches, hRefEnd.txEnv_aligned⟩, hAddr1⟩
  | rev bytes cp =>
      rw [hOne] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hOne] at h1
      exact False.elim h1

/-- Single-word return against `Stmt.returnValues [vExpr]`
    (`SolStmt.returnStmts [e]` ↔ `vPre ++ [Stmt.returnValues [vExpr]]`). -/
theorem stmtSliceRefines_returnStmts_single_returnValues
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {e : SolExpr} {vPre : List Stmt} {vExpr : Compiler.CompilationModel.Expr}
    (hExpr : ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld e vPre vExpr) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.returnStmts [e]] (vPre ++ [Stmt.returnValues [vExpr]]) := by
  have hList : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld [e] vPre [vExpr] := by
    have hCons := exprListRefines_cons_stable hExpr
      (exprListRefines_nil fuel c oracle assumed fields localMapMid initialWorld)
      (fun dSt1 dSt2 _ hEv hEx => by
        rw [execStmtList_nil] at hEx
        injection hEx with hEq
        subst hEq
        exact hEv)
    simpa only [List.append_nil] using hCons
  exact stmtSliceRefines_returnStmts_multi hList

/-! ## 6. Assumed Leaf Refinement (`AssumedStmtRefines`, `AssumedExprRefines`) -/

/-- Optional argument-word alignment between evaluated `SolAST` `argWords` and
    `DenoteState` argument expressions `vArgExprs?`. -/
def AssumedArgsMatch
    (oracle : DenoteOracle) (fields : List Field) (dState : DenoteState)
    (argWords : List Word)
    (vArgExprs? : Option (List Compiler.CompilationModel.Expr)) : Prop :=
  match vArgExprs? with
  | none => True
  | some exprs => Denote.evalExprList oracle fields dState exprs = some (argWords.map (·.val))

/-- Explicit trust boundary contract for `SolStmt.assumedStmt tag args outLocals` against `vBody`.
    When `vArgExprs? = some exprs` is supplied, `vBody` may also rely on `exprs` evaluating to
    `argWords` in the post-argument `DenoteState`; when omitted (`none`), `AssumedStmtRefines`
    has the exact 10-argument signature quantifying over all `argWords`. -/
def AssumedStmtRefines
    (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle)
    (fields : List Field) (localMapIn localMapOut : LocalMap)
    (initialWorld : Verity.ContractState)
    (tag : AssumedTag) (outLocals : List String) (vBody : List Stmt)
    (vArgExprs? : Option (List Compiler.CompilationModel.Expr) := none) : Prop :=
  ∀ (argWords : List Word) (sState : SolState) (dState : DenoteState),
    SolStateRefinesDenote localMapIn errs sState dState initialWorld →
    AssumedArgsMatch oracle fields dState argWords vArgExprs? →
    SolOutcomeRefinesStmtOutcome sState.exec.contractAddress localMapOut errs initialWorld
      (assumed.evalStmt tag argWords outLocals sState)
      (Denote.execStmtList oracle fields dState vBody) ∧
    SolOutcomePreservesContractAddr sState.exec.contractAddress
      (assumed.evalStmt tag argWords outLocals sState)

/-- Explicit trust boundary contract for `SolExpr.assumedExpr tag args retTys` against
    `(vPre, vExprs)` (with optional `vArgExprs?` argument-expression alignment). -/
def AssumedExprRefines
    (assumed : AssumedSemantics) (c : SolContract) (errs : List ErrorDef) (oracle : DenoteOracle)
    (fields : List Field) (localMap : LocalMap)
    (initialWorld : Verity.ContractState)
    (tag : AssumedTag) (retTys : List SolType)
    (vPre : List Stmt) (vExprs : List Compiler.CompilationModel.Expr)
    (vArgExprs? : Option (List Compiler.CompilationModel.Expr) := none) : Prop :=
  ∀ (argWords : List Word) (sState : SolState) (dState : DenoteState),
    SolStateRefinesDenote localMap errs sState dState initialWorld →
    AssumedArgsMatch oracle fields dState argWords vArgExprs? →
    match assumed.evalExpr tag argWords sState with
    | .inl (retWords, stPost) =>
        retWords.length = retTys.length ∧
        stPost.exec.contractAddress = sState.exec.contractAddress ∧
        ∃ dPost,
          Denote.execStmtList oracle fields dState vPre = .continue dPost ∧
          SolStateRefinesDenote localMap errs stPost dPost initialWorld ∧
          Denote.evalExprList oracle fields dPost vExprs =
            some ((List.zipWith SolType.clean retTys retWords).map (·.val))
    | .inr revBytes =>
        Denote.execStmtList oracle fields dState vPre = .revertWithData revBytes

/-- Stepping theorem for `.assumedStmt` with explicit argument-expression alignment
    (`vArgExprs? = some vArgExprs`). -/
theorem stmtSliceRefines_assumedStmt_with_args
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {outLocals : List String}
    {vArgsPre vBody : List Stmt}
    {vArgExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld args vArgsPre vArgExprs)
    (hAssumed : AssumedStmtRefines assumed c errs oracle fields
      localMapMid localMapOut initialWorld tag outLocals vBody (some vArgExprs)) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assumedStmt tag args outLocals] (vArgsPre ++ vBody) := by
  intro sState dState hRef
  rw [evalStmtList_singleton, evalStmt_assumedStmt]
  have h1 := hArgs sState dState hRef
  cases hEval : evalExprList fuel c oracle assumed sState args with
  | ok argWords sSt1 =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dSt1, hExecA, hRef1, hEvalArgs⟩
      rw [execStmtList_append_continue _ hExecA]
      rcases hAssumed argWords sSt1 dSt1 hRef1 hEvalArgs with ⟨hOut, hAddr2⟩
      rw [hAddr1] at hOut hAddr2
      exact ⟨hOut, hAddr2⟩
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩, trivial⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Stepping theorem for `.assumedStmt`: if `AssumedStmtRefines` holds for `(tag, outLocals, vBody)`
    and `args` evaluate left-to-right via `vArgsPre`, then `[.assumedStmt tag args outLocals]`
    refines `vArgsPre ++ vBody`. -/
theorem stmtSliceRefines_assumedStmt
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {innerBody : Option (List SolStmt)}
    {localMapIn localMapMid localMapOut : LocalMap} {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {outLocals : List String}
    {vArgsPre vBody : List Stmt}
    {vArgExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMapMid initialWorld args vArgsPre vArgExprs)
    (hAssumed : AssumedStmtRefines assumed c errs oracle fields
      localMapMid localMapOut initialWorld tag outLocals vBody) :
    StmtSliceRefines fuel c errs oracle assumed fields innerBody
      localMapIn localMapOut initialWorld
      [.assumedStmt tag args outLocals] (vArgsPre ++ vBody) :=
  stmtSliceRefines_assumedStmt_with_args hArgs (fun argWords sState dState hRef _ =>
    hAssumed argWords sState dState hRef trivial)

/-- Stepping theorem for `.assumedExpr` with explicit argument-expression alignment
    (`vArgExprs? = some vArgExprs`). -/
theorem assumedExpr_step_refines_with_args
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMap : LocalMap}
    {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {retTys : List SolType}
    {vArgsPre vPre : List Stmt}
    {vArgExprs vExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld args vArgsPre vArgExprs)
    (hAssumed : AssumedExprRefines assumed c errs oracle fields
      localMap initialWorld tag retTys vPre vExprs (some vArgExprs)) :
    ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld
      (.assumedExpr tag args retTys) (vArgsPre ++ vPre) vExprs := by
  intro sState dState hRef
  rw [evalExpr_assumedExpr]
  have h1 := hArgs sState dState hRef
  cases hEval : evalExprList fuel c oracle assumed sState args with
  | ok argWords sStArgs =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hAddr1, dStArgs, hExecA, hRefArgs, hEvalArgs⟩
      have h2 := hAssumed argWords sStArgs dStArgs hRefArgs hEvalArgs
      cases hAss : assumed.evalExpr tag argWords sStArgs with
      | inl pair =>
          rcases pair with ⟨retWords, stPost⟩
          rw [hAss] at h2
          dsimp only at h2 ⊢
          rcases h2 with ⟨hLen, hAddrPost, dPost, hExecPre, hRefPost, hEvalPost⟩
          have hBeq : (retWords.length == retTys.length) = true := beq_iff_eq.mpr hLen
          rw [if_pos hBeq]
          exact ⟨hAddrPost.trans hAddr1, dPost,
            (execStmtList_append_continue _ hExecA).trans hExecPre, hRefPost, hEvalPost⟩
      | inr revBytes =>
          rw [hAss] at h2
          dsimp only at h2 ⊢
          have hSnap := hRefArgs.checkpointMatches
          rw [hAddr1] at hSnap
          exact ⟨(execStmtList_append_continue _ hExecA).trans h2, hSnap⟩
  | rev bytes cp =>
      rw [hEval] at h1
      dsimp only at h1 ⊢
      rcases h1 with ⟨hExecRev, hSnap⟩
      exact ⟨execStmtList_append_revertWithData _ hExecRev, hSnap⟩
  | outOfFuel =>
      rw [hEval] at h1
      exact False.elim h1

/-- Stepping theorem for `.assumedExpr tag args retTys` producing `ExprMultiRefines`
    against `vArgsPre ++ vPre` and `vExprs`. -/
theorem assumedExpr_step_refines
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMap : LocalMap}
    {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {retTys : List SolType}
    {vArgsPre vPre : List Stmt}
    {vArgExprs vExprs : List Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld args vArgsPre vArgExprs)
    (hAssumed : AssumedExprRefines assumed c errs oracle fields
      localMap initialWorld tag retTys vPre vExprs) :
    ExprMultiRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld
      (.assumedExpr tag args retTys) (vArgsPre ++ vPre) vExprs :=
  assumedExpr_step_refines_with_args hArgs (fun argWords sState dState hRef _ =>
    hAssumed argWords sState dState hRef trivial)

/-- Single-word specialization of `assumedExpr_step_refines` when `retTys = [retTy]`
    and `vExprs = [vExpr]`, yielding `ExprOneRefines` directly. -/
theorem assumedExpr_step_refines_one
    {fuel : Nat} {c : SolContract} {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {fields : List Field} {localMapIn localMap : LocalMap}
    {initialWorld : Verity.ContractState}
    {tag : AssumedTag} {args : List SolExpr} {retTy : SolType}
    {vArgsPre vPre : List Stmt}
    {vArgExprs : List Compiler.CompilationModel.Expr}
    {vExpr : Compiler.CompilationModel.Expr}
    (hArgs : ExprListRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld args vArgsPre vArgExprs)
    (hAssumed : AssumedExprRefines assumed c errs oracle fields
      localMap initialWorld tag [retTy] vPre [vExpr] (some vArgExprs)) :
    ExprOneRefines fuel c errs oracle assumed fields
      localMapIn localMap initialWorld
      (.assumedExpr tag args [retTy]) (vArgsPre ++ vPre) vExpr :=
  exprOneRefines_of_singleton_exprMulti (assumedExpr_step_refines_with_args hArgs hAssumed)

end Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
