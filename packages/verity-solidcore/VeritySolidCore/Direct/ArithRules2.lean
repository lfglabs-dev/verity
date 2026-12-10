import VeritySolidCore.Direct.ArithRules
import VeritySolidCore.Direct.CoreArith

/-!
# Direct rules for more operators

Comparisons `==`, `!=` (the model's `!(a == b)`), `<=`, `>=` through the generic binary rule
(`BinSpec`, with the evaluation-order side condition of `exprOK_binary`), and checked
subtraction: the model's `t := 0; if (a < b) panic(0x11) else t := a - b` against SolidCore's
checked `-`.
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

/-! ## Model steps -/

section
variable {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}

theorem eval_eq {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.eq a b) = some (Denote.boolWord (decide (va = vb))) := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

theorem eval_ge {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.ge a b) = some (Denote.boolWord (decide (vb ≤ va))) := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

theorem eval_le {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.le a b) = some (Denote.boolWord (decide (va ≤ vb))) := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

theorem eval_sub {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.sub a b) =
      some ((Verity.Core.Uint256.ofNat va) - (Verity.Core.Uint256.ofNat vb)).val := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl
end

theorem boolWord_eq_ite (p : Prop) [Decidable p] : Denote.boolWord (decide p) = if p then 1 else 0 :=
  boolWord_decide p

/-! ## Comparisons -/

theorem binSpec_eq {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X .eq BinaryOp.eq bl br 1 (fun a b => if a = b then 1 else 0) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ _ _ ha hb := by rw [eval_eq ha hb, boolWord_eq_ite]
  core va vb ha hb := binaryApply_eq_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

/-- The model's `a != b` is `!(a == b)`. -/
def mNe (a b : MExpr) : MExpr := .logicalNot (.eq a b)

theorem binSpec_ne {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X mNe BinaryOp.ne bl br 1 (fun a b => if a = b then 0 else 1) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ va vb ha hb := by
    rw [mNe, eval_logicalNot (eval_eq ha hb)]
    by_cases h : va = vb <;> simp [h, Denote.boolWord]
  core va vb ha hb := binaryApply_ne_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

theorem binSpec_ge {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X .ge BinaryOp.ge bl br 1 (fun a b => if b ≤ a then 1 else 0) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ _ _ ha hb := by rw [eval_ge ha hb, boolWord_eq_ite]
  core va vb ha hb := binaryApply_ge_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

theorem binSpec_le {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X .le BinaryOp.le bl br 1 (fun a b => if a ≤ b then 1 else 0) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ _ _ ha hb := by rw [eval_le ha hb, boolWord_eq_ite]
  core va vb ha hb := binaryApply_le_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

/-! ## Checked subtraction -/

/-- The model's checked-sub tail: `t := 0; if (a < b) panic(0x11) else t := a - b`. -/
def checkedSubTail (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.lt el er) [.panic .arithmeticOverflow] [.assignVar t (.sub el er)]]

theorem uint256_sub_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b ≤ a) :
    (Verity.Core.Uint256.ofNat a - Verity.Core.Uint256.ofNat b).val = a - b := by
  have hb' : b < 2 ^ 256 := by omega
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  show (Verity.Core.Uint256.sub _ _).val = _
  simp only [Verity.Core.Uint256.sub, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hM,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb', hb, if_true]
  exact Nat.mod_eq_of_lt (by omega)

theorem checkedSubTail_exec {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (ha : va < 2 ^ 256) :
    execStmtList X.oracle X.fields d (checkedSubTail t el er) =
      if va < vb then .revertWithData (panicBytes 0x11) else
        .continue { d with bindings := bindValue (bindValue d.bindings t 0) t (va - vb) } := by
  let d1 : DenoteState := { d with bindings := bindValue d.bindings t (wordNormalize 0) }
  have hb1 : ∀ n, [t].contains n = false →
      lookupValue d1.bindings n = lookupValue d.bindings n := fun n hn =>
    lookupValue_bindValue_ne _ _ (by simpa [eq_comm] using hn)
  have he : EnvFixed d0 d1 := by
    obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR.env; exact ⟨a, b, c, e, f, g, i, j, k, m⟩
  have hva1 := (eval_stable_of_bindings (X := X) hR.env he hsl hb1).trans hva
  have hvb1 := (eval_stable_of_bindings (X := X) hR.env he hsr hb1).trans hvb
  simp only [checkedSubTail, execStmtList_cons, exec_letVar (eval_literal 0)]
  rw [exec_ite (eval_lt hva1 hvb1), boolWord_decide]
  by_cases hlt : va < vb
  · simp [hlt, exec_panic]
  · have hsub := eval_sub hva1 hvb1
    rw [uint256_sub_val ha (by omega)] at hsub
    simp [hlt, exec_assignVar hsub, d1]

/-- **Checked subtraction**: the model's let-normal guard against SolidCore's checked `-`. -/
theorem exprOK_checkedSub {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr} {bl br : Nat}
    {nl nr : Bool} {t : String} (hl : ExprOK X S pl el cl bl nl) (hr : ExprOK X S pr er cr br nr)
    (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    ExprOK X S ((pl ++ pr) ++ checkedSubTail t el er) (.localVar t)
      (Expr.binary BinaryOp.sub cl cr) bl false := by
  intro d0 d rt hR
  rcases pair_cases hl hr hord hst (op := BinaryOp.sub) nofun nofun hR with
    ⟨d2, va, vb, hx, hR2, hva, hvb, ha, hb, hcl, hcr⟩ | ⟨bytes, rd, hx, hrev, hrel⟩
  · have ha' := pow_mono_lt ha hbl
    have hb' := pow_mono_lt hb hbr
    rw [execStmtList_append_continue _ hx, checkedSubTail_exec hR2 hsl hsr hva hvb ha']
    by_cases hlt : va < vb
    · rw [if_pos hlt]
      refine Or.inr ⟨rfl, _, RevertData.panic 0x11, rfl, exprReverts_binary nofun nofun hcr hcl
        (by rw [hchk]; exact binaryApply_sub_word_underflow ha' hb' hlt),
        revertAgrees_panic X.P (by decide)⟩
    · rw [if_neg hlt]
      refine Or.inl ⟨_, rfl, (hR2.bind 0 ht).bind (va - vb) ht, va - vb,
        by rw [eval_localVar, lookupValue_bindValue_eq], Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha,
        exprEvals_binary nofun nofun hcr hcl (binaryApply_sub_word ha' (by omega))⟩
  · exact Or.inr ⟨rfl, bytes, rd, execStmtList_append_revertWithData _ hx, hrev, hrel⟩

theorem exprEvals_unaryLogicalNot {ctx : Context} {rt : Runtime} {e : CExpr} {w : Word}
    (he : ExprEvals ctx rt e (Value.word w) rt) (hw : w < 2 ^ 256) :
    ExprEvals ctx rt (.unary .logicalNot e) (Value.word (if w = 0 then 1 else 0)) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, he g (by simp [Expr.orderFuel] at hf; omega)]
  simp [UnaryOp.apply, SolidCore.Solidity.Source.boolWord, solidcore_simps]
  have hmod : w % SolidCore.Solidity.Shared.wordModulus = w := Nat.mod_eq_of_lt hw
  by_cases h0 : w = 0 <;> simp [wordTruthy, SolidCore.Solidity.Shared.norm, hmod, h0]

theorem exprReverts_unaryLogicalNot {ctx : Context} {rt : Runtime} {e : CExpr} {rd : RevertData}
    (he : ExprReverts ctx rt e rd) :
    ExprReverts ctx rt (.unary .logicalNot e) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel, he g (by simp [Expr.orderFuel] at hf; omega)]
  rfl

/-- **`!e`** against `Expr.logicalNot e`. -/
theorem exprOK_lnot {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hb : b ≤ 256) :
    ExprOK X S pre (.logicalNot e) (.unary .logicalNot ce) 1 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hn, bytes, rd, hx, hrev, hrel⟩
  · refine Or.inl ⟨d', hx, hR', _, eval_logicalNot hv, ?_, ?_⟩
    · by_cases h0 : v = 0 <;> simp [Denote.boolWord, h0]
    · have h1 := exprEvals_unaryLogicalNot hce (pow_mono_lt hvb hb)
      by_cases h0 : v = 0 <;> simpa [Denote.boolWord, h0] using h1
  · exact Or.inr ⟨hn, bytes, rd, hx, exprReverts_unaryLogicalNot hrev, hrel⟩

/-- **`!e`** against `Expr.eq e (Expr.literal 0)`. -/
theorem exprOK_lnotEq0 {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hb : b ≤ 256) :
    ExprOK X S pre (.eq e (.literal 0)) (.unary .logicalNot ce) 1 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hn, bytes, rd, hx, hrev, hrel⟩
  · refine Or.inl ⟨d', hx, hR', _, eval_eq hv (eval_literal 0), ?_, ?_⟩
    · by_cases h0 : v = 0 <;> simp [wordNormalize, Denote.boolWord, h0]
    · have h1 := exprEvals_unaryLogicalNot hce (pow_mono_lt hvb hb)
      by_cases h0 : v = 0 <;> simpa [wordNormalize, Denote.boolWord, h0] using h1
  · exact Or.inr ⟨hn, bytes, rd, hx, exprReverts_unaryLogicalNot hrev, hrel⟩

/-- **`ce != 0`** against a 1-bit model expression `e` (the importer elides `!= 0` on a bit). -/
theorem exprOK_neZeroBool {pre : List MStmt} {e : MExpr} {ce zr : CExpr} {b : Nat}
    (h : ExprOK X S pre e ce b true) (hb : b ≤ 1)
    (hz : ExprOK X S [] (.literal 0) zr 1 true) :
    ExprOK X S pre e (.binary .ne ce zr) 1 true := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hn, _⟩
  · rcases hz d0 d' rt hR' with ⟨_, _, _, z, hz0, _, hzr⟩ | ⟨hn0, _⟩
    · have hzv : z = 0 := by simpa [eval_literal, wordNormalize] using hz0.symm
      subst hzv
      have hv2 : v < 2 := Nat.lt_of_lt_of_le hvb (by simpa using Nat.pow_le_pow_right (by decide) hb)
      have hv256 : v < 2 ^ 256 := by omega
      have hne : (if v = 0 then 0 else 1) = v := by split <;> omega
      refine Or.inl ⟨d', hx, hR', v, hv, hv2, ?_⟩
      simpa [hne] using exprEvals_binary (op := .ne) nofun nofun hzr hce
        (binaryApply_ne_word hv256 (by decide))
    · cases hn0
  · cases hn

/-- **`!(e == 0)`** against a 1-bit expression `ce` (`!(v == 0) = v` for `v < 2`). -/
theorem exprOK_notEq0Bool {pre : List MStmt} {e : MExpr} {ce : CExpr} {b : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hb : b ≤ 1) :
    ExprOK X S pre (.logicalNot (.eq e (.literal 0))) ce 1 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hn, bytes, rd, hx, hrev, hrel⟩
  · have hv2 : v < 2 := Nat.lt_of_lt_of_le hvb (by simpa using Nat.pow_le_pow_right (by decide) hb)
    have hval : Denote.boolWord (decide (Denote.boolWord (decide (v = wordNormalize 0)) = 0)) = v := by
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> decide
    refine Or.inl ⟨d', hx, hR', v, ?_, hv2, hce⟩
    rw [eval_logicalNot (eval_eq hv (eval_literal 0)), hval]
  · exact Or.inr ⟨hn, bytes, rd, hx, hrev, hrel⟩

end VeritySolidCore.Direct
