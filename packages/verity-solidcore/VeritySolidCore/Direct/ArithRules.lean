import VeritySolidCore.Direct.ExprRules

/-!
# Direct rules for binary operators: evaluation order, pure operators, checked addition

The model evaluates the operands' preludes left then right; SolidCore evaluates the right
operand, then the left. `exprOK_binary` needs `nl || nr` (at most one operand can revert):
then whichever operand reverts, both sides revert with the same data. A pair of operands
that can both revert is rejected (the checker has no rule for it).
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

/-- Two states related to the same entry state read an environment-and-locals expression
    alike when the locals it reads agree. -/
theorem eval_stable_of_bindings {d0 d1 d2 : DenoteState} {ws : List String} {e : MExpr}
    (h1 : EnvFixed d0 d1) (h2 : EnvFixed d0 d2) (hst : exprOnlyEnvAndUnwrittenLocals ws e = true)
    (hb : ∀ n, ws.contains n = false → lookupValue d2.bindings n = lookupValue d1.bindings n) :
    evalExpr X.oracle X.fields d2 e = evalExpr X.oracle X.fields d1 e :=
  evalExpr_eq_of_exprOnlyEnvAndUnwrittenLocals (h2.sender.trans h1.sender.symm)
    (h2.this.trans h1.this.symm) (h2.origin.trans h1.origin.symm) (h2.chain.trans h1.chain.symm)
    (h2.value.trans h1.value.symm) (h2.ts.trans h1.ts.symm) (h2.bn.trans h1.bn.symm)
    (h2.base.trans h1.base.symm) (h2.gas.trans h1.gas.symm)
    (fun n => (h2.imm n).trans (h1.imm n).symm) hb e hst

/-- The left operand's value survives the right operand's prelude. -/
theorem eval_stable {d0 d1 d2 : DenoteState} {rt1 rt2 : Runtime} {pr : List MStmt} {e : MExpr}
    (hR1 : SRel X S d0 d1 rt1) (hR2 : SRel X S d0 d2 rt2)
    (hx : execStmtList X.oracle X.fields d1 pr = .continue d2)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) e = true) :
    evalExpr X.oracle X.fields d2 e = evalExpr X.oracle X.fields d1 e :=
  eval_stable_of_bindings hR1.env hR2.env hst fun n hn => by
    have hNotMem : n ∉ stmtListAssignedVars pr := by
      intro hMem; rw [List.contains_iff_mem.mpr hMem] at hn; cases hn
    exact execStmtList_preserves_unwritten_binding hNotMem hx

/-- Semantics of a pure binary operator on both sides, on operands of the given widths. -/
structure BinSpec (X : DCtx) (mk : MExpr → MExpr → MExpr) (op : BinaryOp) (bl br bo : Nat)
    (f : Nat → Nat → Nat) : Prop where
  noAnd : op = BinaryOp.boolAnd → False
  noOr : op = BinaryOp.boolOr → False
  model : ∀ d a b va vb, evalExpr X.oracle X.fields d a = some va →
    evalExpr X.oracle X.fields d b = some vb → evalExpr X.oracle X.fields d (mk a b) = some (f va vb)
  core : ∀ va vb, va < 2 ^ bl → vb < 2 ^ br →
    BinaryOp.apply X.ctx.checked op (Value.word va) (Value.word vb) = .ok (Value.word (f va vb))
  range : ∀ va vb, va < 2 ^ bl → vb < 2 ^ br → f va vb < 2 ^ bo

/-- Both operands continue. -/
theorem binary_cont {mk : MExpr → MExpr → MExpr} {op : BinaryOp} {bl br bo : Nat}
    {f : Nat → Nat → Nat} {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr}
    {nl nr : Bool} (B : BinSpec X mk op bl br bo f) (hr : ExprOK X S pr er cr br nr)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    {d0 d d1 : DenoteState} {rt : Runtime} {vl : Nat}
    (hx1 : execStmtList X.oracle X.fields d pl = .continue d1) (hR1 : SRel X S d0 d1 rt)
    (hvl : evalExpr X.oracle X.fields d1 el = some vl) (hbl : vl < 2 ^ bl)
    (hcl : ExprEvals X.ctx rt cl (Value.word vl) rt) :
    (∃ d', execStmtList X.oracle X.fields d (pl ++ pr) = .continue d' ∧ SRel X S d0 d' rt ∧
      ∃ v, evalExpr X.oracle X.fields d' (mk el er) = some v ∧ v < 2 ^ bo ∧
        ExprEvals X.ctx rt (Expr.binary op cl cr) (Value.word v) rt) ∨
    ((nl && nr) = false ∧ ∃ bytes rd, execStmtList X.oracle X.fields d (pl ++ pr) =
      .revertWithData bytes ∧ ExprReverts X.ctx rt (Expr.binary op cl cr) rd ∧
      RevertAgrees X.P bytes rd) := by
  rcases hr d0 d1 rt hR1 with ⟨d2, hx2, hR2, vr, hvr, hbr, hcr⟩ | ⟨hnr, bytes, rd, hx2, hrev, hrel⟩
  · refine Or.inl ⟨d2, by rw [execStmtList_append_continue _ hx1, hx2], hR2, f vl vr,
      B.model d2 el er vl vr (by rw [eval_stable hR1 hR2 hx2 hst, hvl]) hvr,
      B.range vl vr hbl hbr, exprEvals_binary B.noAnd B.noOr hcr hcl (B.core vl vr hbl hbr)⟩
  · refine Or.inr ⟨by simp [hnr], bytes, rd, ?_, exprReverts_binary_rhs B.noAnd B.noOr hrev, hrel⟩
    rw [execStmtList_append_continue _ hx1, hx2]

/-- **Binary operator**, composing the operands' judgments. -/
theorem exprOK_binary {mk : MExpr → MExpr → MExpr} {op : BinaryOp} {bl br bo : Nat}
    {f : Nat → Nat → Nat} {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr}
    {nl nr : Bool} (B : BinSpec X mk op bl br bo f) (hl : ExprOK X S pl el cl bl nl)
    (hr : ExprOK X S pr er cr br nr) (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true) :
    ExprOK X S (pl ++ pr) (mk el er) (Expr.binary op cl cr) bo (nl && nr) := by
  intro d0 d rt hR
  rcases hl d0 d rt hR with ⟨d1, hx1, hR1, vl, hvl, hbl, hcl⟩ | ⟨hnl, bytes, rd, hx1, hrev, hrel⟩
  · exact binary_cont B hr hst hx1 hR1 hvl hbl hcl
  · have hnr : nr = true := by rcases hord with h | h <;> simp_all
    obtain ⟨_, _, _, vr, _, _, hcr⟩ := (hnr ▸ hr).cont hR
    exact Or.inr ⟨by simp [hnl], bytes, rd, execStmtList_append_revertWithData _ hx1,
      exprReverts_binary_lhs B.noAnd B.noOr hcr hrev, hrel⟩

/-! ## Comparisons -/

theorem boolWord_decide (p : Prop) [Decidable p] :
    Denote.boolWord (decide p) = if p then 1 else 0 := by
  by_cases h : p <;> simp [Denote.boolWord, h]

/-- `<` on words. -/
theorem binSpec_lt {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X .lt BinaryOp.lt bl br 1 (fun a b => if a < b then 1 else 0) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ _ _ ha hb := by rw [eval_lt ha hb, boolWord_decide]
  core va vb ha hb := binaryApply_lt_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

/-- `>` on words. -/
theorem binSpec_gt {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X .gt BinaryOp.gt bl br 1 (fun a b => if b < a then 1 else 0) where
  noAnd := nofun
  noOr := nofun
  model _ _ _ _ _ ha hb := by rw [eval_gt ha hb, boolWord_decide]
  core va vb ha hb := binaryApply_gt_word (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range _ _ _ _ := by split <;> decide

/-! ## Operand pairs -/

/-- Two operands under the order condition: both continue, or both sides revert alike for
    any (non-short-circuit) operator. -/
theorem pair_cases {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr} {bl br : Nat}
    {nl nr : Bool} (hl : ExprOK X S pl el cl bl nl) (hr : ExprOK X S pr er cr br nr)
    (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    {op : BinaryOp} (hAnd : op = BinaryOp.boolAnd → False) (hOr : op = BinaryOp.boolOr → False)
    {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    (∃ d2 va vb, execStmtList X.oracle X.fields d (pl ++ pr) = .continue d2 ∧
      SRel X S d0 d2 rt ∧ evalExpr X.oracle X.fields d2 el = some va ∧
      evalExpr X.oracle X.fields d2 er = some vb ∧ va < 2 ^ bl ∧ vb < 2 ^ br ∧
      ExprEvals X.ctx rt cl (Value.word va) rt ∧ ExprEvals X.ctx rt cr (Value.word vb) rt) ∨
    (∃ bytes rd, execStmtList X.oracle X.fields d (pl ++ pr) = .revertWithData bytes ∧
      ExprReverts X.ctx rt (Expr.binary op cl cr) rd ∧ RevertAgrees X.P bytes rd) := by
  rcases hl d0 d rt hR with ⟨d1, hx1, hR1, vl, hvl, hbl, hcl⟩ | ⟨hnl, bytes, rd, hx1, hrev, hrel⟩
  · rcases hr d0 d1 rt hR1 with ⟨d2, hx2, hR2, vr, hvr, hbr, hcr⟩ |
      ⟨_, bytes, rd, hx2, hrev, hrel⟩
    · exact Or.inl ⟨d2, vl, vr, by rw [execStmtList_append_continue _ hx1, hx2], hR2,
        by rw [eval_stable hR1 hR2 hx2 hst, hvl], hvr, hbl, hbr, hcl, hcr⟩
    · exact Or.inr ⟨bytes, rd, by rw [execStmtList_append_continue _ hx1, hx2],
        exprReverts_binary_rhs hAnd hOr hrev, hrel⟩
  · have hnr : nr = true := by rcases hord with h | h <;> simp_all
    obtain ⟨_, _, _, vr, _, _, hcr⟩ := (hnr ▸ hr).cont hR
    exact Or.inr ⟨bytes, rd, execStmtList_append_revertWithData _ hx1,
      exprReverts_binary_lhs hAnd hOr hcr hrev, hrel⟩

/-! ## Checked addition -/

theorem uint256_add_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = (a + b) % 2 ^ 256 := by
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  show (_ % Verity.Core.Uint256.modulus) = _
  simp only [Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, hM, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

/-- The model's guard `(a + b) mod 2^256 < a` detects exactly the overflow. -/
theorem add_guard_iff {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (a + b) % 2 ^ 256 < a ↔ 2 ^ 256 ≤ a + b := by
  by_cases h : a + b < 2 ^ 256
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The model's checked-add tail: `t := 0; if (a + b < a) panic(0x11) else t := a + b`. -/
def checkedAddTail (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.lt (.add el er) el) [.panic .arithmeticOverflow] [.assignVar t (.add el er)]]

theorem checkedAddTail_exec {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (ha : va < 2 ^ 256) (hb : vb < 2 ^ 256) :
    execStmtList X.oracle X.fields d (checkedAddTail t el er) =
      if 2 ^ 256 ≤ va + vb then .revertWithData (panicBytes 0x11) else
        .continue { d with bindings := bindValue (bindValue d.bindings t 0) t (va + vb) } := by
  let d1 : DenoteState := { d with bindings := bindValue d.bindings t (wordNormalize 0) }
  have hb1 : ∀ n, [t].contains n = false →
      lookupValue d1.bindings n = lookupValue d.bindings n := fun n hn =>
    lookupValue_bindValue_ne _ _ (by simpa [eq_comm] using hn)
  have he : EnvFixed d0 d1 := by
    obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR.env; exact ⟨a, b, c, e, f, g, i, j, k, m⟩
  have hva1 := (eval_stable_of_bindings (X := X) hR.env he hsl hb1).trans hva
  have hvb1 := (eval_stable_of_bindings (X := X) hR.env he hsr hb1).trans hvb
  have hsum := eval_add hva1 hvb1
  rw [uint256_add_val ha hb] at hsum
  simp only [checkedAddTail, execStmtList_cons, exec_letVar (eval_literal 0)]
  rw [exec_ite (eval_lt hsum hva1), boolWord_decide]
  by_cases hov : 2 ^ 256 ≤ va + vb
  · have hg := (add_guard_iff ha hb).mpr hov
    simp only [Nat.reducePow] at hg hov
    simp [hg, hov, exec_panic]
  · have hng : ¬ (va + vb) % 2 ^ 256 < va := fun h => hov ((add_guard_iff ha hb).mp h)
    have hm := Nat.mod_eq_of_lt (Nat.lt_of_not_le hov)
    rw [hm] at hsum hng
    simp only [Nat.reducePow] at hov hm
    simp [hm, hng, hov, exec_assignVar hsum, d1]

theorem revertAgrees_panic (P : Contract) {c : Nat} (hc : c < 2 ^ 256) :
    RevertAgrees P (panicBytes c) (RevertData.panic c) :=
  encodeRevertData_panic P hc

/-- **Checked addition**: the model's let-normal guard against SolidCore's checked `+`. -/
theorem exprOK_checkedAdd {pl pr : List MStmt} {el er : MExpr} {cl cr : CExpr} {bl br : Nat}
    {nl nr : Bool} {t : String} (hl : ExprOK X S pl el cl bl nl) (hr : ExprOK X S pr er cr br nr)
    (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true)
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    ExprOK X S ((pl ++ pr) ++ checkedAddTail t el er) (.localVar t)
      (Expr.binary BinaryOp.add cl cr) 256 false := by
  intro d0 d rt hR
  rcases pair_cases hl hr hord hst (op := BinaryOp.add) nofun nofun hR with
    ⟨d2, va, vb, hx, hR2, hva, hvb, ha, hb, hcl, hcr⟩ | ⟨bytes, rd, hx, hrev, hrel⟩
  · have ha' := pow_mono_lt ha hbl
    have hb' := pow_mono_lt hb hbr
    have htail := checkedAddTail_exec hR2 hsl hsr hva hvb ha' hb'
    rw [execStmtList_append_continue _ hx, htail]
    by_cases hov : 2 ^ 256 ≤ va + vb
    · rw [if_pos hov]
      refine Or.inr ⟨rfl, _, RevertData.panic 0x11, rfl, exprReverts_binary nofun nofun hcr hcl
        (by rw [hchk]; exact binaryApply_add_word_overflow ha' hb' hov),
        revertAgrees_panic X.P (by decide)⟩
    · rw [if_neg hov]
      refine Or.inl ⟨_, rfl, (hR2.bind 0 ht).bind (va + vb) ht, va + vb,
        by rw [eval_localVar, lookupValue_bindValue_eq], by omega,
        exprEvals_binary nofun nofun hcr hcl (binaryApply_add_word (by omega))⟩
  · exact Or.inr ⟨rfl, bytes, rd, execStmtList_append_revertWithData _ hx, hrev, hrel⟩

end VeritySolidCore.Direct
