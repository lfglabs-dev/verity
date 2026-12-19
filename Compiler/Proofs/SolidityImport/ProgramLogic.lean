import Compiler.SolidityImport.Proofs
import Compiler.SolidityImport.LoopInvariants

/-! Compositional Hoare-style program logic over `Denote.execStmtList`.
`Triple` is a nominal `Prop` structure wrapping `Denote.LoopOutcomePost` over
`Denote.execStmtList`: Lean's `whnf` cannot unfold `Triple` into `execStmtList`
during unification, so segment specs compose without reducing concrete bodies. -/
namespace Compiler.Proofs.SolidityImport.ProgramLogic
open Compiler.CompilationModel Compiler.CompilationModel.Denote

/-- Compositional Hoare triple for `Denote.execStmtList` reusing `Denote.LoopOutcomePost`.
`post` characterizes `.continue`; `exit` receives every terminal `StmtOutcome`
verbatim (`stop`, `return`, `revert`, `revertWithData`) with its full payload. -/
structure Triple (oracle : DenoteOracle) (fields : List Field)
    (pre : DenoteState → Prop) (stmts : List Stmt)
    (post : DenoteState → Prop) (exit : StmtOutcome → Prop) : Prop where
  run : ∀ state, pre state →
    LoopOutcomePost post exit (execStmtList oracle fields state stmts)

variable {oracle : DenoteOracle} {fields : List Field}

/-- Empty statement list: always continues in the same state (`exit` arbitrary). -/
theorem Triple.nil {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    (h : ∀ state, pre state → post state) :
    Triple oracle fields pre [] post exit :=
  ⟨fun state hpre => by simpa only [execStmtList, LoopOutcomePost] using h state hpre⟩

/-- Consequence rule: strengthen `pre`, weaken `post`, and weaken `exit`. -/
theorem Triple.conseq {pre pre' post post' : DenoteState → Prop}
    {exit exit' : StmtOutcome → Prop} {stmts : List Stmt}
    (hpre : ∀ state, pre' state → pre state)
    (hpost : ∀ state, post state → post' state)
    (hexit : ∀ outcome, exit outcome → exit' outcome)
    (h : Triple oracle fields pre stmts post exit) :
    Triple oracle fields pre' stmts post' exit' :=
  ⟨fun state hpre' => by
    have hres := h.run state (hpre state hpre')
    cases hrun : execStmtList oracle fields state stmts with
    | «continue» next => exact hpost next (by simpa [hrun, LoopOutcomePost] using hres)
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid =>
        exact hexit _ (by simpa [hrun, LoopOutcomePost] using hres)⟩

/-- Sequential composition over two abstract/opaque statement lists.
Terminal exits of `first` propagate verbatim without executing `second`. -/
theorem Triple.seq {pre mid post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {first second : List Stmt}
    (hfirst : Triple oracle fields pre first mid exit)
    (hsecond : Triple oracle fields mid second post exit) :
    Triple oracle fields pre (first ++ second) post exit :=
  ⟨fun state hpre => by
    rw [SolidityImport.exec_append]
    have h1 := hfirst.run state hpre
    cases hrun : execStmtList oracle fields state first with
    | «continue» next => exact hsecond.run next (by simpa [hrun, LoopOutcomePost] using h1)
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid => simpa [hrun, LoopOutcomePost] using h1⟩

/-- Sequential composition across an explicit split equation `body = first ++ second`. -/
theorem Triple.seq_eq {pre mid post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {body first second : List Stmt} (hsplit : body = first ++ second)
    (hfirst : Triple oracle fields pre first mid exit)
    (hsecond : Triple oracle fields mid second post exit) :
    Triple oracle fields pre body post exit :=
  hsplit ▸ Triple.seq hfirst hsecond

/-- Any suffix after a guaranteed-terminal prefix is unreachable. -/
theorem Triple.terminal_append {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {first : List Stmt} (hfirst : Triple oracle fields pre first (fun _ => False) exit)
    (second : List Stmt) :
    Triple oracle fields pre (first ++ second) post exit :=
  Triple.seq hfirst ⟨fun _ impossible => False.elim impossible⟩

/-- Compose a single head statement with an opaque tail. -/
theorem Triple.cons {pre mid post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmt : Stmt} {rest : List Stmt}
    (hhead : Triple oracle fields pre [stmt] mid exit)
    (htail : Triple oracle fields mid rest post exit) :
    Triple oracle fields pre (stmt :: rest) post exit :=
  Triple.seq hhead htail

/-- Lift a single-statement `execStmt` specification into `Triple`. -/
theorem Triple.of_stmt {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmt : Stmt}
    (h : ∀ state, pre state → LoopOutcomePost post exit (execStmt oracle fields state stmt)) :
    Triple oracle fields pre [stmt] post exit :=
  ⟨fun state hpre => by rw [SolidityImport.exec_singleton]; exact h state hpre⟩

/-- Lift an already-proved continuing segment execution into `Triple`. -/
theorem Triple.of_continue {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmts : List Stmt}
    (h : ∀ state, pre state → ∃ next, execStmtList oracle fields state stmts = .continue next ∧ post next) :
    Triple oracle fields pre stmts post exit :=
  ⟨fun state hpre => by
    rcases h state hpre with ⟨next, hrun, hpost⟩
    simpa [hrun, LoopOutcomePost] using hpost⟩

/-- Lift an already-proved terminal segment execution into `Triple`. -/
theorem Triple.of_terminal {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmts : List Stmt}
    (h : ∀ state, pre state →
      ∃ out, execStmtList oracle fields state stmts = out ∧ (∀ next, out ≠ .continue next) ∧ exit out) :
    Triple oracle fields pre stmts post exit :=
  ⟨fun state hpre => by
    rcases h state hpre with ⟨out, hrun, hterm, hexit⟩
    rw [hrun]
    cases out with
    | «continue» next => exact False.elim (hterm next rfl)
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid => exact hexit⟩

/-- Lift an already-proved single continuing step into `Triple`. -/
theorem Triple.of_step_continue {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmt : Stmt}
    (h : ∀ state, pre state → ∃ next, execStmt oracle fields state stmt = .continue next ∧ post next) :
    Triple oracle fields pre [stmt] post exit :=
  Triple.of_stmt fun state hpre => by
    rcases h state hpre with ⟨next, hrun, hpost⟩
    simpa [hrun, LoopOutcomePost] using hpost

/-- Lift an already-proved single terminal step into `Triple`. -/
theorem Triple.of_step_terminal {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {stmt : Stmt}
    (h : ∀ state, pre state →
      ∃ out, execStmt oracle fields state stmt = out ∧ (∀ next, out ≠ .continue next) ∧ exit out) :
    Triple oracle fields pre [stmt] post exit :=
  Triple.of_stmt fun state hpre => by
    rcases h state hpre with ⟨out, hrun, hterm, hexit⟩
    rw [hrun]
    cases out with
    | «continue» next => exact False.elim (hterm next rfl)
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid => exact hexit

/-- Conditional rule for `Stmt.ite`, handling condition evaluation failure explicitly. -/
theorem Triple.ite {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {cond : Expr} {thenBranch elseBranch : List Stmt}
    (hnone : ∀ state, pre state → evalExpr oracle fields state cond = none → exit .revert)
    (hthen : Triple oracle fields
      (fun s => pre s ∧ ∃ v, evalExpr oracle fields s cond = some v ∧ v ≠ 0)
      thenBranch post exit)
    (helse : Triple oracle fields
      (fun s => pre s ∧ evalExpr oracle fields s cond = some 0)
      elseBranch post exit) :
    Triple oracle fields pre [.ite cond thenBranch elseBranch] post exit :=
  Triple.of_stmt fun state hpre => by
    simp only [execStmt]
    cases hcond : evalExpr oracle fields state cond with
    | none => exact hnone state hpre hcond
    | some v =>
        by_cases hv : v = 0
        · subst hv; simpa using helse.run state ⟨hpre, hcond⟩
        · have hne : (v != 0) = true := bne_iff_ne.mpr hv
          simpa [hne] using hthen.run state ⟨hpre, v, hcond, hv⟩

/-- Bounded loop rule for `Stmt.forEach`, delegating to `execForEachLoop_bounded_invariant`. -/
theorem Triple.forEach {pre post : DenoteState → Prop} {exit : StmtOutcome → Prop}
    {varName : String} {count : Expr} {body : List Stmt}
    (boundOf : DenoteState → Nat) (inv : DenoteState → Nat → DenoteState → Prop)
    (heval : ∀ state, pre state → evalExpr oracle fields state count = some (boundOf state))
    (hinit : ∀ state, pre state →
      inv state 0 { state with bindings := bindValue state.bindings varName (wordNormalize 0) })
    (hstep : ∀ init index, index < boundOf init →
      Triple oracle fields
        (fun s => pre init ∧ ∃ before, inv init index before ∧
          s = { before with bindings := bindValue before.bindings varName (wordNormalize index) })
        body (inv init (index + 1)) exit)
    (hpost : ∀ init after, pre init → inv init (boundOf init) after → post after) :
    Triple oracle fields pre [.forEach varName count body] post exit :=
  Triple.of_stmt fun state hpre => by
    have hloop := execForEachLoop_bounded_invariant varName
      (fun s => execStmtList oracle fields s body) (boundOf state) (inv state) exit
      (fun idx before hlt hinv => (hstep state idx hlt).run _ ⟨hpre, before, hinv, rfl⟩)
      (boundOf state) 0 _ (by omega) (hinit state hpre)
    have hres : LoopOutcomePost (inv state (boundOf state)) exit
        (execStmt oracle fields state (.forEach varName count body)) := by
      simpa only [execStmt, heval state hpre, Nat.zero_add] using hloop
    cases hrun : execStmt oracle fields state (.forEach varName count body) with
    | «continue» after => exact hpost state after hpre (by simpa [hrun, LoopOutcomePost] using hres)
    | stop _ | «return» _ _ | revert | revertWithData _ | invalid => simpa [hrun, LoopOutcomePost] using hres

end Compiler.Proofs.SolidityImport.ProgramLogic
