import VeritySolidCore.Direct.StmtRules2
import VeritySolidCore.Direct.ArithRules
import VeritySolidCore.Direct.CallRules

/-!
# A guard folded into the model's `ite`

`if (c) revert E(…); return f(x);` (a range-checked cast, say) lowers in SolidCore to
`ifElse c (block [revert …]) skip` followed by the rest of the list. The importer inlines it as
`t := 0; ite c [requireError …; t := 0] [… t := f(x)]` and continues: the code after the
guard sits in the model's `else` branch, and the model's `then` branch carries dead statements
after its revert.

`stmtListOK_iteMerge` relates the two: the condition (its prelude `pc`, then literal `let`s
`ds` of fresh names the condition does not read), the `then` statement against a prefix of the
model's `then` branch that never falls through nor returns (only reverts or stops; the rest of
that branch and everything after the `ite` is dead), and the rest of the SolidCore list against
the model's `else` branch followed by the statements after the `ite`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (stmtListAssignedVars)
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Dead statements after an exit -/

theorem outRel_not_continue {S' : DScope} {d0 : DenoteState} {D : List String} {md : Mode}
    {rt : Runtime} {d' : DenoteState} {r : Result}
    (h : OutRel X S' d0 D false false md rt (.continue d') r) : False := by
  cases r <;> simp only [OutRel] at h
  · exact Bool.false_ne_true h.1
  · cases md <;> simp only at h
    · exact Bool.false_ne_true h.1
    · exact Bool.false_ne_true h.1

/-- A statement that neither falls through nor returns to a caller makes any model suffix dead. -/
theorem StmtOK.deadSuffix {S' : DScope} {md : Mode} {m1 m2 : List MStmt} {cs : CStmt}
    (h : StmtOK X S S' false false md m1 cs) : StmtOK X S S' false false md (m1 ++ m2) cs := by
  intro d0 d rt hR
  obtain ⟨r, hr, ho⟩ := h d0 d rt hR
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_append]
  revert ho
  cases execStmtList X.oracle X.fields d m1 with
  | «continue» d' => intro ho; exact (outRel_not_continue ho).elim
  | _ => exact id

/-! ## Literal `let`s of fresh names -/

/-- A model `let t := k` of a literal. -/
def deadLet? : MStmt → Option (String × Nat)
  | .letVar t (.literal k) => some (t, k)
  | _ => none

theorem deadLet?_eq {s : MStmt} {t : String} {k : Nat} (h : deadLet? s = some (t, k)) :
    s = .letVar t (.literal k) := by
  unfold deadLet? at h; split at h <;> simp_all

def deadLetsB (ds : List MStmt) : Bool := ds.all fun s => (deadLet? s).isSome

theorem exec_deadLets : ∀ {ds : List MStmt} {d : DenoteState}, deadLetsB ds = true →
    ∃ d2, execStmtList X.oracle X.fields d ds = .continue d2 ∧ d2.world = d.world ∧
      d2.errors = d.errors ∧ d2.immutable = d.immutable
  | [], d, _ => ⟨d, execStmtList_nil _ _ _, rfl, rfl, rfl⟩
  | s :: ds, d, h => by
      simp only [deadLetsB, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨⟨t, k⟩, hk⟩ := Option.isSome_iff_exists.mp h.1
      obtain ⟨d2, hx, hw, he, hi⟩ :=
        exec_deadLets (d := { d with bindings := bindValue d.bindings t (wordNormalize k) }) h.2
      refine ⟨d2, ?_, hw, he, hi⟩
      rw [deadLet?_eq hk, execStmtList_cons, exec_letVar (eval_literal k)]
      exact hx

theorem SRel.deadLets {d0 d1 d2 : DenoteState} {rt : Runtime} {ds : List MStmt}
    (hR : SRel X S d0 d1 rt) (hx : execStmtList X.oracle X.fields d1 ds = .continue d2)
    (hw : d2.world = d1.world) (he : d2.errors = d1.errors) (hi : d2.immutable = d1.immutable)
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ds) : SRel X S d0 d2 rt := by
  have hE : EnvFixed d0 d2 := by
    obtain ⟨a, b, c, e, f, g, k, l, m, n⟩ := hR.env
    exact ⟨hw ▸ a, hw ▸ b, hw ▸ c, hw ▸ e, hw ▸ f, hw ▸ g, hw ▸ k, hw ▸ l, hw ▸ m,
      fun x => hi ▸ n x⟩
  exact hR.restore (rt' := rt) hx hfresh (hw ▸ hR.storage) hE (he.trans hR.errors) hR.imm.1
    (hR.logs.congr (by rw [hw]) rfl) (hw ▸ hR.cleanBool) S.fmp
    (fun fp hfp => by rw [hw]; exact hR.fmp fp hfp) S.smallArr (hw ▸ hR.smallArr)

/-! ## The rule -/

theorem execStmtList_ite_cons {d : DenoteState} {ec : MExpr} {mt me post : List MStmt} {v : Nat}
    (hv : evalExpr X.oracle X.fields d ec = some v) :
    execStmtList X.oracle X.fields d (.ite ec mt me :: post) =
      execStmtList X.oracle X.fields d ((if v != 0 then mt else me) ++ post) := by
  rw [execStmtList_cons, exec_ite hv, execStmtList_append]
  by_cases h : (v != 0) = true
  · simp only [h, ↓reduceIte]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte]

/-- **A guard folded into the model's `ite`.** -/
theorem stmtListOK_iteMerge {ST S2 : DScope} {ft rv : Bool} {md : Mode}
    {pc ds mt me post : List MStmt} {ec : MExpr} {cc : CExpr} {bc : Nat} {nc : Bool} {k : Nat}
    {ct : CStmt} {rest : List CStmt}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) (hds : deadLetsB ds = true)
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ds)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) ec = true)
    (ht : StmtOK X S ST false false md (mt.take k) ct)
    (he : StmtListOK X S S2 ft rv md (me ++ post) rest) :
    StmtListOK X S S2 ft rv md (pc ++ (ds ++ .ite ec mt me :: post))
      (.ifElse cc ct .skip :: rest) := by
  intro d0 d rt hR
  rcases hc d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hcc⟩ | ⟨_, bytes, rd, hx, hrev, hrel⟩
  · have hv256 := pow_mono_lt hvb hbc
    obtain ⟨d2, hx2, hw, herr, hi⟩ := exec_deadLets (X := X) (d := d1) hds
    have hR2 := hR1.deadLets hx2 hw herr hi hfresh
    have hv2 : evalExpr X.oracle X.fields d2 ec = some v := by
      rw [eval_stable hR1 hR2 hx2 hst, hv]
    rw [execStmtList_append_continue _ hx, execStmtList_append_continue _ hx2,
      execStmtList_ite_cons hv2]
    by_cases h0 : v = 0
    · obtain ⟨r, hr, ho⟩ := he d0 d2 rt hR2
      have hif : StmtEvals X.table X.ctx rt (.ifElse cc ct .skip) (.normal rt) :=
        stmtEvals_ifElse_false hcc (expectWord_of_lt hv256)
          (by rw [wordTruthy_of_lt hv256]; simp [h0]) (stmtEvals_skip _ _ _)
      refine ⟨r, stmtListEvals_cons_normal hif hr, ?_⟩
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ho.shapeMono fun c h => List.mem_append_right _ h
    · obtain ⟨r, hr, ho⟩ := (ht.deadSuffix (m2 := mt.drop k ++ post)) d0 d2 rt hR2
      rw [← List.append_assoc, List.take_append_drop] at ho
      have hnn : ∀ rt', r ≠ .normal rt' := by
        intro rt' hrt; subst hrt
        revert ho
        cases execStmtList X.oracle X.fields d2 (mt ++ post) <;> simp [OutRel]
      refine ⟨r, stmtListEvals_cons_abrupt (stmtEvals_ifElse_true hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]) hr) hnn, ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact (ho.transfer (fun d' rt' _ hrt => hnn rt' hrt) (fun c h => by
        simp [declsOfList, declsOf, h]) (fun h => absurd h Bool.false_ne_true)).mono_rv (by simp)
  · refine ⟨_, stmtListEvals_cons_abrupt (stmtEvals_ifElse_cond_reverts hrev) nofun, ?_⟩
    rw [execStmtList_append_revertWithData _ hx]
    exact hrel

end VeritySolidCore.Direct
