import VeritySolidCore.Direct.StateLemmas
import VeritySolidCore.Direct.CoreExtra

/-!
# Direct expression rules

Each rule introduces `ExprOK` for one construct, from `ExprOK` of its operands: the rules
compose over sub-expressions. The model side of every rule is a short computation with the
step equations of `ModelSteps`; the SolidCore side uses the bridge's `Core/` library.

Evaluation order (`exprOK_binary`): the model runs the left operand's prelude, then the
right one's (solc's via-IR order); SolidCore evaluates the right operand first (the legacy
order). The rule requires that at most one operand can revert (`nl || nr`), so the revert,
if any, is the same on both sides, and that the left operand's value survives the right
operand's prelude (link C's `exprOnlyEnvAndUnwrittenLocals` check).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

theorem pow_mono_lt {v a b : Nat} (hv : v < 2 ^ a) (h : a ≤ b) : v < 2 ^ b :=
  Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h)

/-! ## Monotonicity -/

theorem ExprOK.widen {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits bits' : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) (hb : bits ≤ bits') : ExprOK X S pre e ce bits' nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | hrev
  · exact Or.inl ⟨d', hx, hR', v, hv, pow_mono_lt hvb hb, hce⟩
  · exact Or.inr hrev

theorem ExprOK.mayRevert {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) : ExprOK X S pre e ce bits false := by
  intro d0 d rt hR
  rcases h d0 d rt hR with hok | ⟨_, hrev⟩
  · exact Or.inl hok
  · exact Or.inr ⟨rfl, hrev⟩

/-- A never-reverting judgment yields the continuing case. -/
theorem ExprOK.cont {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat}
    (h : ExprOK X S pre e ce bits true) {d0 d : DenoteState} {rt : Runtime}
    (hR : SRel X S d0 d rt) :
    ∃ d', execStmtList X.oracle X.fields d pre = .continue d' ∧ SRel X S d0 d' rt ∧
      ∃ v, evalExpr X.oracle X.fields d' e = some v ∧ v < 2 ^ bits ∧
        ExprEvals X.ctx rt ce (Value.word v) rt := by
  rcases h d0 d rt hR with hok | ⟨hnr, _⟩
  · exact hok
  · cases hnr

/-! ## Leaves -/

/-- A literal against a SolidCore word literal. -/
theorem exprOK_lit {n bits : Nat} (hn : n < 2 ^ 256) (hb : n < 2 ^ bits) :
    ExprOK X S [] (.literal n) (Expr.word n) bits true := by
  intro d0 d rt h
  refine Or.inl ⟨d, execStmtList_nil _ _ _, h, n, ?_, hb, ?_⟩
  · rw [eval_literal, wordNormalize_eq_of_lt hn]
  · have := exprEvals_word X.ctx rt n
    rwa [normWord_of_lt hn] at this

/-- A model read of a linked binding (`localVar` or `param`) against the SolidCore local. -/
theorem exprOK_local {l : LocalLink} {e : MExpr} (hl : l ∈ S.locals) (hf : l.fb32 = false)
    (he : ∀ d, evalExpr X.oracle X.fields d e = some (lookupValue d.bindings l.m)) :
    ExprOK X S [] e (Expr.var l.c) l.bits true := by
  intro d0 d rt h
  exact Or.inl ⟨d, execStmtList_nil _ _ _, h, _, he d, (h.locals l hl).2, h.local_eval hl hf⟩

/-! ## Administrative wrappers -/

/-- SolidCore's `uintCleanup n` of a value already below `2 ^ n` is the identity. -/
theorem exprOK_cleanup {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits n : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) (h0 : 0 < n) (hn : n ≤ 256) (hb : bits ≤ n) :
    ExprOK X S pre e (Expr.castOp CastKind.uintCleanup n ce) bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · exact Or.inl ⟨d', hx, hR', v, hv, hvb,
      exprEvals_uintCleanup hce (uintCleanup_word_of_lt h0 hn (pow_mono_lt hvb hb))⟩
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_castOp hrev, hrel⟩

theorem uint256_and_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.and a b).val = a &&& b := by
  have hab : a &&& b < 2 ^ 256 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  simp only [Verity.Core.Uint256.and, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  rw [hM, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact Nat.mod_eq_of_lt hab

/-- A model mask `x & (2^k - 1)` of a value already below `2 ^ k` is the identity. -/
theorem exprOK_mask {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits k : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) (hk : k ≤ 256) (hb : bits ≤ k) :
    ExprOK X S pre (.bitAnd e (.literal (2 ^ k - 1))) ce bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | hrev
  · refine Or.inl ⟨d', hx, hR', v, ?_, hvb, hce⟩
    have hm : 2 ^ k - 1 < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) hk)
    rw [eval_bitAnd hv (eval_literal _), wordNormalize_eq_of_lt hm,
      uint256_and_val (pow_mono_lt hvb (Nat.le_trans hb hk)) hm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (pow_mono_lt hvb hb)]
  · exact Or.inr hrev

/-- **Let-bound temporary**: the model binds the operand to a fresh name and reads it back. -/
theorem exprOK_let {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    {t : String} (h : ExprOK X S pre e ce bits nr) (ht : t ∉ S.mnames) :
    ExprOK X S (pre ++ [.letVar t e]) (.localVar t) ce bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · refine Or.inl ⟨_, ?_, hR'.bind v ht, v, ?_, hvb, hce⟩
    · rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_letVar hv]
    · rw [eval_localVar, lookupValue_bindValue_eq]
  · exact Or.inr ⟨hnr, bytes, rd, execStmtList_append_revertWithData _ hx, hrev, hrel⟩

/-- A temporary rebound by `assignVar` to the value of `e`. -/
theorem exprOK_asg {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    {t : String} (h : ExprOK X S pre e ce bits nr) (ht : t ∉ S.mnames) :
    ExprOK X S (pre ++ [.assignVar t e]) (.localVar t) ce bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · refine Or.inl ⟨_, ?_, hR'.bind v ht, v, ?_, hvb, hce⟩
    · rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_assignVar hv]
    · rw [eval_localVar, lookupValue_bindValue_eq]
  · exact Or.inr ⟨hnr, bytes, rd, execStmtList_append_revertWithData _ hx, hrev, hrel⟩

/-- A dead trailing `letVar t (literal 0)` after the expression's prelude (e.g. a return-slot init
    emitted right before an `ite`), when `t` is fresh for `S` and not read by `e`. -/
theorem exprOK_dlet {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    {t : String} (h : ExprOK X S pre e ce bits nr) (ht : t ∉ S.mnames)
    (he : exprOnlyEnvAndUnwrittenLocals [t] e = true) :
    ExprOK X S (pre ++ [.letVar t (.literal 0)]) e ce bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hstep : execStmtList X.oracle X.fields d' [.letVar t (.literal 0)] =
        .continue { d' with bindings := bindValue d'.bindings t 0 } := by
      rw [execStmtList_singleton, exec_letVar (eval_literal 0),
        wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide)]
    refine Or.inl ⟨_, ?_, hR'.bind 0 ht, v, ?_, hvb, hce⟩
    · rw [execStmtList_append_continue _ hx, hstep]
    · exact (evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals
        (d1 := { d' with bindings := bindValue d'.bindings t 0 }) (d2 := d')
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)
        (fun n hn => (lookupValue_bindValue_ne d'.bindings 0 (by intro h; simp [h] at hn)).symm) e he).symm.trans hv
  · exact Or.inr ⟨hnr, bytes, rd, execStmtList_append_revertWithData _ hx, hrev, hrel⟩

end VeritySolidCore.Direct
