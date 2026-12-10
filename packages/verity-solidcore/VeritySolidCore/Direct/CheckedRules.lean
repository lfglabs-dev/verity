import VeritySolidCore.Direct.ArithRules4

/-!
# Direct rules: checked `*`, `/`, `%`, narrow checked `+`, checked `**`

The importer computes a checked operation in let-normal form: the operands' preludes, then a
*tail* `t := 0; if guard then panic(code) else t := op(a, b)` (the shape of the guard depends
on the operator), and the expression reads `t`. SolidCore evaluates its checked operator node,
which reverts with `Panic(code)` exactly when the guard holds.

* `TailOK`: from related states and operand values, the tail and SolidCore's node agree
  (continue with the same value, or both revert with the same data);
* `exprOK_tail`: composes `TailOK` with the operands' judgments (the evaluation-order side
  condition of `exprOK_binary`: at most one operand can revert);
* `tailOK_guard`: `TailOK` of any guarded tail from three facts: the model's tail execution
  (`if fail then panic else t := f a b`), SolidCore's success value and SolidCore's revert;
* the tails: `mulTail` (`a == 0 || (a*b)/a == b`), `divTail`/`modTail` (`b == 0`, Panic 0x12),
  `addNTail` (`2^n - 1 < a + b`, SolidCore's checked `uintCleanup n` of the sum), `expTail`
  (`K < e` for a literal base `B` with `B^K < 2^256 ≤ B^(K+1)`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## SolidCore's operator node -/

/-- SolidCore's node `ce` over the operands `cl cr`: an operand's revert is the node's. -/
structure CNode (X : DCtx) (cl cr ce : CExpr) : Prop where
  revR : ∀ rt rd, ExprReverts X.ctx rt cr rd → ExprReverts X.ctx rt ce rd
  revL : ∀ rt vb rd, ExprEvals X.ctx rt cr (Value.word vb) rt → ExprReverts X.ctx rt cl rd →
    ExprReverts X.ctx rt ce rd

theorem cnode_binary {op : BinaryOp} {cl cr : CExpr} (hAnd : op = BinaryOp.boolAnd → False)
    (hOr : op = BinaryOp.boolOr → False) : CNode X cl cr (.binary op cl cr) where
  revR _ _ h := exprReverts_binary_rhs hAnd hOr h
  revL _ _ _ hr hl := exprReverts_binary_lhs hAnd hOr hr hl

theorem CNode.cleanup {cl cr ce : CExpr} {n : Nat} (h : CNode X cl cr ce) :
    CNode X cl cr (.castOp CastKind.uintCleanup n ce) where
  revR rt rd hr := exprReverts_castOp (h.revR rt rd hr)
  revL rt vb rd hr hl := exprReverts_castOp (h.revL rt vb rd hr hl)

/-! ## Tails -/

/-- **A model tail against SolidCore's node**, on operand values of the given widths. -/
def TailOK (X : DCtx) (S : DScope) (tail : List MStmt) (el er e : MExpr) (cl cr ce : CExpr)
    (bl br bo : Nat) : Prop :=
  ∀ d0 d rt va vb, SRel X S d0 d rt → evalExpr X.oracle X.fields d el = some va →
    evalExpr X.oracle X.fields d er = some vb → va < 2 ^ bl → vb < 2 ^ br →
    ExprEvals X.ctx rt cl (Value.word va) rt → ExprEvals X.ctx rt cr (Value.word vb) rt →
    (∃ d' v, execStmtList X.oracle X.fields d tail = .continue d' ∧ SRel X S d0 d' rt ∧
      evalExpr X.oracle X.fields d' e = some v ∧ v < 2 ^ bo ∧
      ExprEvals X.ctx rt ce (Value.word v) rt) ∨
    (∃ bytes rd, execStmtList X.oracle X.fields d tail = .revertWithData bytes ∧
      ExprReverts X.ctx rt ce rd ∧ RevertAgrees X.P bytes rd)

/-- **A guarded operation**: the operands' judgments, then the tail. -/
theorem exprOK_tail {pl pr tail : List MStmt} {el er e : MExpr} {cl cr ce : CExpr}
    {bl br bo : Nat} {nl nr : Bool} (N : CNode X cl cr ce)
    (T : TailOK X S tail el er e cl cr ce bl br bo) (hl : ExprOK X S pl el cl bl nl)
    (hr : ExprOK X S pr er cr br nr) (hord : nl = true ∨ nr = true)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true) :
    ExprOK X S ((pl ++ pr) ++ tail) e ce bo false := by
  intro d0 d rt hR
  rcases hl d0 d rt hR with ⟨d1, hx1, hR1, vl, hvl, hbl, hcl⟩ | ⟨hnl, bytes, rd, hx1, hrev, hrel⟩
  · rcases hr d0 d1 rt hR1 with ⟨d2, hx2, hR2, vr, hvr, hbr, hcr⟩ |
      ⟨_, bytes, rd, hx2, hrev, hrel⟩
    · have hx : execStmtList X.oracle X.fields d (pl ++ pr) = .continue d2 := by
        rw [execStmtList_append_continue _ hx1, hx2]
      rcases T d0 d2 rt vl vr hR2 (by rw [eval_stable hR1 hR2 hx2 hst, hvl]) hvr hbl hbr hcl hcr
        with ⟨d', v, hxt, hR', hv, hvb, hce⟩ | ⟨bytes, rd, hxt, hrev, hrel⟩
      · exact Or.inl ⟨d', by rw [execStmtList_append_continue _ hx, hxt], hR', v, hv, hvb, hce⟩
      · exact Or.inr ⟨rfl, bytes, rd, by rw [execStmtList_append_continue _ hx, hxt], hrev, hrel⟩
    · exact Or.inr ⟨rfl, bytes, rd, by
        rw [List.append_assoc, execStmtList_append_continue _ hx1,
          execStmtList_append_revertWithData _ hx2], N.revR rt rd hrev, hrel⟩
  · have hnr : nr = true := by rcases hord with h | h <;> simp_all
    obtain ⟨_, _, _, vr, _, _, hcr⟩ := (hnr ▸ hr).cont hR
    exact Or.inr ⟨rfl, bytes, rd, by
      rw [List.append_assoc]; exact execStmtList_append_revertWithData _ hx1,
      N.revL rt vr rd hcr hrev, hrel⟩

/-- The state after a tail that binds `t` to `0` and then to `v`. -/
def bindTwice (d : DenoteState) (t : String) (v : Nat) : DenoteState :=
  { d with bindings := bindValue (bindValue d.bindings t 0) t v }

theorem SRel.bindTwice {d0 d : DenoteState} {rt : Runtime} {t : String} (v : Nat)
    (hR : SRel X S d0 d rt) (ht : t ∉ S.mnames) : SRel X S d0 (bindTwice d t v) rt :=
  (hR.bind 0 ht).bind v ht

/-- **`TailOK` of a guarded tail** from the model's execution and SolidCore's two outcomes. -/
theorem tailOK_guard {tail : List MStmt} {el er : MExpr} {cl cr ce : CExpr} {bl br bo : Nat}
    {t : String} (fail : Nat → Nat → Prop) [∀ a b, Decidable (fail a b)] (f : Nat → Nat → Nat)
    (code : Nat) (hcode : code < 2 ^ 256) (ht : t ∉ S.mnames)
    (hexec : ∀ d0 d rt va vb, SRel X S d0 d rt → evalExpr X.oracle X.fields d el = some va →
      evalExpr X.oracle X.fields d er = some vb → va < 2 ^ bl → vb < 2 ^ br →
      execStmtList X.oracle X.fields d tail =
        if fail va vb then .revertWithData (panicBytes code) else .continue (bindTwice d t (f va vb)))
    (hok : ∀ rt va vb, va < 2 ^ bl → vb < 2 ^ br → ¬ fail va vb →
      ExprEvals X.ctx rt cl (Value.word va) rt → ExprEvals X.ctx rt cr (Value.word vb) rt →
      f va vb < 2 ^ bo ∧ ExprEvals X.ctx rt ce (Value.word (f va vb)) rt)
    (hfail : ∀ rt va vb, va < 2 ^ bl → vb < 2 ^ br → fail va vb →
      ExprEvals X.ctx rt cl (Value.word va) rt → ExprEvals X.ctx rt cr (Value.word vb) rt →
      ExprReverts X.ctx rt ce (RevertData.panic code)) :
    TailOK X S tail el er (.localVar t) cl cr ce bl br bo := by
  intro d0 d rt va vb hR hva hvb ha hb hcl hcr
  rw [hexec d0 d rt va vb hR hva hvb ha hb]
  by_cases hf : fail va vb
  · rw [if_pos hf]
    exact Or.inr ⟨_, _, rfl, hfail rt va vb ha hb hf hcl hcr, revertAgrees_panic X.P hcode⟩
  · rw [if_neg hf]
    obtain ⟨hlt, hce⟩ := hok rt va vb ha hb hf hcl hcr
    refine Or.inl ⟨_, _, rfl, hR.bindTwice _ ht, ?_, hlt, hce⟩
    simp only [bindTwice, eval_localVar, lookupValue_bindValue_eq]

/-! ## Model steps of the tails -/

section
variable {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}

theorem eval_eqM {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.eq a b) = some (if va = vb then 1 else 0) := by
  unfold Denote.evalExpr; rw [ha, hb]; exact congrArg some (boolWord_decide _)

theorem eval_mulM {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.mul a b) =
      some (Verity.Core.Uint256.ofNat va * Verity.Core.Uint256.ofNat vb).val := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

theorem eval_divM {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.div a b) =
      some (Verity.Core.Uint256.ofNat va / Verity.Core.Uint256.ofNat vb).val := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

theorem eval_modM {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (.mod a b) =
      some (Verity.Core.Uint256.ofNat va % Verity.Core.Uint256.ofNat vb).val := by
  unfold Denote.evalExpr; rw [ha, hb]; rfl

end

theorem u256_div_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a / Verity.Core.Uint256.ofNat b).val = a / b := by
  show (Verity.Core.Uint256.div _ _).val = _
  unfold Verity.Core.Uint256.div
  rw [u256_ofNat_val ha, u256_ofNat_val hb]
  split
  · rename_i h; rw [h, Nat.div_zero]; rfl
  · exact u256_ofNat_val (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)

theorem u256_mod_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.ofNat a % Verity.Core.Uint256.ofNat b).val = if b = 0 then 0 else a % b := by
  show (Verity.Core.Uint256.mod _ _).val = _
  unfold Verity.Core.Uint256.mod
  rw [u256_ofNat_val ha, u256_ofNat_val hb]
  by_cases h : b = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; exact u256_ofNat_val (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)

/-- The first step of every tail: `t := 0`, and the operands still evaluate. -/
theorem tail_start {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) :
    let d1 : DenoteState := { d with bindings := bindValue d.bindings t 0 }
    evalExpr X.oracle X.fields d1 el = some va ∧ evalExpr X.oracle X.fields d1 er = some vb := by
  intro d1
  have hb1 : ∀ n, [t].contains n = false →
      lookupValue d1.bindings n = lookupValue d.bindings n := fun n hn =>
    lookupValue_bindValue_ne _ _ (by simpa [eq_comm] using hn)
  have he : EnvFixed d0 d1 := by
    obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := hR.env; exact ⟨a, b, c, e, f, g, i, j, k, m⟩
  exact ⟨(eval_stable_of_bindings (X := X) hR.env he hsl hb1).trans hva,
    (eval_stable_of_bindings (X := X) hR.env he hsr hb1).trans hvb⟩

theorem bindTwice_eq (d : DenoteState) (t : String) (v : Nat) :
    { ({ d with bindings := bindValue d.bindings t 0 } : DenoteState) with
      bindings := bindValue (bindValue d.bindings t 0) t v } = bindTwice d t v := rfl

theorem exec_letVar0 {oracle : DenoteOracle} {fields : List Field} (d : DenoteState) (t : String) :
    execStmt oracle fields d (.letVar t (.literal 0)) =
      .continue { d with bindings := bindValue d.bindings t 0 } := by
  rw [exec_letVar (eval_literal 0), wordNormalize_eq_of_lt (by decide)]

/-! ## Checked `*` -/

/-- The model's checked-mul tail. -/
def mulTail (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.eq el (.literal 0)) [.assignVar t (.mul el er)]
     [.ite (.eq (.div (.mul el er) el) er) [.assignVar t (.mul el er)] [.panic .arithmeticOverflow]]]

theorem mul_guard_iff {a b M : Nat} (ha0 : a ≠ 0) (hM : 0 < M) :
    (a * b % M) / a = b ↔ a * b < M := by
  constructor
  · intro h
    by_contra hc
    have h1 : a * b % M < a * b := Nat.lt_of_lt_of_le (Nat.mod_lt _ hM) (Nat.le_of_not_lt hc)
    have h2 : a * ((a * b % M) / a) ≤ a * b % M := Nat.mul_div_le _ _
    rw [h] at h2; omega
  · intro h; rw [Nat.mod_eq_of_lt h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)]

theorem mulTail_exec {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (ha : va < 2 ^ 256) (hb : vb < 2 ^ 256) :
    execStmtList X.oracle X.fields d (mulTail t el er) =
      if 2 ^ 256 ≤ va * vb then .revertWithData (panicBytes 0x11)
      else .continue (bindTwice d t (va * vb)) := by
  obtain ⟨hva1, hvb1⟩ := tail_start hR hsl hsr hva hvb
  have hm := eval_mulM hva1 hvb1
  rw [u256_mul_val ha hb] at hm
  simp only [mulTail, execStmtList_cons, exec_letVar0]
  rw [exec_ite (eval_eqM hva1 (eval_literal 0)), wordNormalize_eq_of_lt (by decide)]
  by_cases h0 : va = 0
  · subst h0
    simp [exec_assignVar hm, bindTwice]
  · have hdm := eval_divM hm hva1
    rw [u256_div_val (Nat.mod_lt _ (Nat.two_pow_pos _)) ha] at hdm
    rw [if_neg h0]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, execStmtList_cons,
      execStmtList_nil]
    rw [exec_ite (eval_eqM hdm hvb1)]
    by_cases hov : 2 ^ 256 ≤ va * vb
    · have hg : ¬ (va * vb % 2 ^ 256) / va = vb := fun h =>
        absurd ((mul_guard_iff h0 (Nat.two_pow_pos _)).mp h) (by omega)
      simp only [Nat.reducePow] at hg hov
      simp [hg, hov, exec_panic]
    · have hg := (mul_guard_iff (b := vb) h0 (Nat.two_pow_pos 256)).mpr (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at hm
      simp only [Nat.reducePow] at hg hov
      simp [hg, hov, exec_assignVar hm, bindTwice]

/-- **Checked `*`**. -/
theorem tailOK_mul {el er : MExpr} {cl cr : CExpr} {bl br : Nat} {t : String}
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    TailOK X S (mulTail t el er) el er (.localVar t) cl cr (.binary .mul cl cr) bl br 256 :=
  tailOK_guard (fun a b => 2 ^ 256 ≤ a * b) (· * ·) 0x11 (by decide) ht
    (fun _ _ _ _ _ hR hva hvb ha hb =>
      mulTail_exec hR hsl hsr hva hvb (pow_mono_lt ha hbl) (pow_mono_lt hb hbr))
    (fun _ _ _ ha hb hf hcl hcr => ⟨by omega, exprEvals_binary nofun nofun hcr hcl
      (binaryApply_mul_ok (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) (by omega))⟩)
    (fun _ _ _ ha hb hf hcl hcr => exprReverts_binary nofun nofun hcr hcl
      (by rw [hchk]; exact binaryApply_mul_overflow (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) hf))

/-! ## `/` and `%` -/

/-- The model's division tail (`Panic(0x12)` on a zero divisor); `mk` is `div` or `mod`. -/
def divTail (mk : MExpr → MExpr → MExpr) (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.eq er (.literal 0)) [.panic .divisionByZero] [.assignVar t (mk el er)]]

theorem divTail_exec {mk : MExpr → MExpr → MExpr} {g : Nat → Nat → Nat}
    (hmk : ∀ {oracle fields d a b va vb}, Denote.evalExpr oracle fields d a = some va →
      Denote.evalExpr oracle fields d b = some vb → va < 2 ^ 256 → vb < 2 ^ 256 → vb ≠ 0 →
      Denote.evalExpr oracle fields d (mk a b) = some (g va vb))
    {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (ha : va < 2 ^ 256) (hb : vb < 2 ^ 256) :
    execStmtList X.oracle X.fields d (divTail mk t el er) =
      if vb = 0 then .revertWithData (panicBytes 0x12) else .continue (bindTwice d t (g va vb)) := by
  obtain ⟨hva1, hvb1⟩ := tail_start hR hsl hsr hva hvb
  simp only [divTail, execStmtList_cons, exec_letVar0]
  rw [exec_ite (eval_eqM hvb1 (eval_literal 0)), wordNormalize_eq_of_lt (by decide)]
  by_cases h0 : vb = 0
  · simp [h0, exec_panic]
  · simp [h0, exec_assignVar (hmk hva1 hvb1 ha hb h0), bindTwice]

theorem divM_ok {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} {a b : MExpr}
    {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) (ha' : va < 2 ^ 256) (hb' : vb < 2 ^ 256)
    (_ : vb ≠ 0) : Denote.evalExpr oracle fields d (.div a b) = some (va / vb) := by
  rw [eval_divM ha hb, u256_div_val ha' hb']

theorem modM_ok {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} {a b : MExpr}
    {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) (ha' : va < 2 ^ 256) (hb' : vb < 2 ^ 256)
    (h0 : vb ≠ 0) : Denote.evalExpr oracle fields d (.mod a b) = some (va % vb) := by
  rw [eval_modM ha hb, u256_mod_val ha' hb', if_neg h0]

/-- **`/`** (Panic 0x12 on zero, in either mode). -/
theorem tailOK_div {el er : MExpr} {cl cr : CExpr} {bl br : Nat} {t : String}
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    TailOK X S (divTail .div t el er) el er (.localVar t) cl cr (.binary .div cl cr) bl br bl :=
  tailOK_guard (fun _ b => b = 0) (· / ·) 0x12 (by decide) ht
    (fun _ _ _ _ _ hR hva hvb ha hb =>
      divTail_exec divM_ok hR hsl hsr hva hvb (pow_mono_lt ha hbl) (pow_mono_lt hb hbr))
    (fun _ _ _ ha hb hf hcl hcr => ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha,
      exprEvals_binary nofun nofun hcr hcl
        (binaryApply_div_ok (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) hf)⟩)
    (fun _ _ _ _ _ hf hcl hcr => exprReverts_binary nofun nofun hcr hcl
      (by rw [show _ = 0 from hf]; exact binaryApply_div_zero))

/-- **`%`** (Panic 0x12 on zero, in either mode). -/
theorem tailOK_mod {el er : MExpr} {cl cr : CExpr} {bl br : Nat} {t : String}
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    TailOK X S (divTail .mod t el er) el er (.localVar t) cl cr (.binary .mod cl cr) bl br bl :=
  tailOK_guard (fun _ b => b = 0) (· % ·) 0x12 (by decide) ht
    (fun _ _ _ _ _ hR hva hvb ha hb =>
      divTail_exec modM_ok hR hsl hsr hva hvb (pow_mono_lt ha hbl) (pow_mono_lt hb hbr))
    (fun _ _ _ ha hb hf hcl hcr => ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha,
      exprEvals_binary nofun nofun hcr hcl
        (binaryApply_mod_ok (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) hf)⟩)
    (fun _ _ _ _ _ hf hcl hcr => exprReverts_binary nofun nofun hcr hcl
      (by rw [show _ = 0 from hf]; exact binaryApply_mod_zero))

/-! ## Narrow checked `+` -/

/-- The model's narrow checked-add tail: `t := 0; if 2^n - 1 < a + b then panic(0x11) else
    t := a + b`. -/
def addNTail (n : Nat) (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.lt (.literal (2 ^ n - 1)) (.add el er)) [.panic .arithmeticOverflow]
     [.assignVar t (.add el er)]]

theorem addNTail_exec {n : Nat} (hn : n < 256) {d0 d : DenoteState} {rt : Runtime}
    {el er : MExpr} {t : String} {va vb : Nat} (hR : SRel X S d0 d rt)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some va)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (ha : va < 2 ^ n) (hb : vb < 2 ^ n) :
    execStmtList X.oracle X.fields d (addNTail n t el er) =
      if 2 ^ n ≤ va + vb then .revertWithData (panicBytes 0x11)
      else .continue (bindTwice d t (va + vb)) := by
  have hpn : 2 ^ n * 2 ≤ 2 ^ 256 := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hn
  have hs : va + vb < 2 ^ 256 := by omega
  have hm : 2 ^ n - 1 < 2 ^ 256 := by omega
  obtain ⟨hva1, hvb1⟩ := tail_start hR hsl hsr hva hvb
  have hsum := eval_add hva1 hvb1
  rw [uint256_add_val (by omega) (by omega), Nat.mod_eq_of_lt hs] at hsum
  simp only [addNTail, execStmtList_cons, exec_letVar0]
  rw [exec_ite (eval_lt (eval_literal _) hsum), wordNormalize_eq_of_lt hm, boolWord_decide]
  by_cases hov : 2 ^ n ≤ va + vb
  · have hg : 2 ^ n - 1 < va + vb := by omega
    simp [hg, hov, exec_panic]
  · have hg : ¬ 2 ^ n - 1 < va + vb := by omega
    simp [hg, hov, exec_assignVar hsum, bindTwice]

/-- **Narrow checked `+`**: SolidCore's word `+` (no overflow below `2^n`) under its checked
    `uintCleanup n`. -/
theorem tailOK_addN {n : Nat} (h0 : 0 < n) (hn : n < 256) {el er : MExpr} {cl cr : CExpr}
    {t : String} (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    TailOK X S (addNTail n t el er) el er (.localVar t) cl cr
      (.castOp .uintCleanup n (.binary .add cl cr)) n n n := by
  have hpn : 2 ^ n * 2 ≤ 2 ^ 256 := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hn
  refine tailOK_guard (fun a b => 2 ^ n ≤ a + b) (· + ·) 0x11 (by decide) ht
    (fun _ _ _ _ _ hR hva hvb ha hb => addNTail_exec hn hR hsl hsr hva hvb ha hb) ?_ ?_
  · intro _ va vb ha hb hf hcl hcr
    have hs : va + vb < 2 ^ n := by omega
    exact ⟨hs, exprEvals_uintCleanup (exprEvals_binary nofun nofun hcr hcl
      (binaryApply_add_word (by omega))) (uintCleanup_word_of_lt h0 hn.le hs)⟩
  · intro _ va vb ha hb hf hcl hcr
    exact exprReverts_uintCleanup (exprEvals_binary nofun nofun hcr hcl
      (binaryApply_add_word (by omega)))
      (by rw [hchk]; exact uintCleanup_overflow h0 hn.le (by omega) hf)

/-! ## Checked `**` with a literal base -/

/-- The model's checked-exp tail for a literal base: `t := 0; if K < e then panic(0x11) else
    t := exp(B, e)`. -/
def expTail (K : Nat) (t : String) (el er : MExpr) : List MStmt :=
  [.letVar t (.literal 0),
   .ite (.lt (.literal K) er) [.panic .arithmeticOverflow]
     [.assignVar t (.externalCall builtinExpName [el, er])]]

theorem eval_expM {oracle : DenoteOracle} {fields : List Field} {d : DenoteState} {a b : MExpr}
    {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) (ha' : va < 2 ^ 256) (hb' : vb < 2 ^ 256) :
    Denote.evalExpr oracle fields d (.externalCall builtinExpName [a, b]) = some (va ^ vb % 2 ^ 256) := by
  exact (ArK.eval .uexp ha hb).trans (congrArg some (u256_pow_val ha' hb'))

/-- `K` is the largest exponent of `B` below `2 ^ 256`. -/
def ExpBound (B K : Nat) : Prop := B ^ K < 2 ^ 256 ∧ 2 ^ 256 ≤ B ^ (K + 1)

theorem expBound_iff {B K e : Nat} (hB : ExpBound B K) (h1 : 1 < B) :
    2 ^ 256 ≤ B ^ e ↔ K < e := by
  constructor
  · intro h; by_contra hc
    have := Nat.pow_le_pow_right (by omega : 0 < B) (Nat.le_of_not_lt hc)
    have := hB.1; omega
  · intro h; exact Nat.le_trans hB.2 (Nat.pow_le_pow_right (by omega) h)

theorem expTail_exec {B K : Nat} (hB : ExpBound B K) (h1 : 1 < B) (hBw : B < 2 ^ 256)
    (hK : K < 2 ^ 256) {d0 d : DenoteState} {rt : Runtime} {el er : MExpr} {t : String}
    {vb : Nat} (hR : SRel X S d0 d rt) (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true)
    (hva : evalExpr X.oracle X.fields d el = some B)
    (hvb : evalExpr X.oracle X.fields d er = some vb) (hb : vb < 2 ^ 256) :
    execStmtList X.oracle X.fields d (expTail K t el er) =
      if K < vb then .revertWithData (panicBytes 0x11) else .continue (bindTwice d t (B ^ vb)) := by
  obtain ⟨hva1, hvb1⟩ := tail_start hR hsl hsr hva hvb
  have hp := eval_expM hva1 hvb1 hBw hb
  simp only [expTail, execStmtList_cons, exec_letVar0]
  rw [exec_ite (eval_lt (eval_literal _) hvb1), wordNormalize_eq_of_lt hK, boolWord_decide]
  by_cases hov : K < vb
  · simp [hov, exec_panic]
  · have hlt : B ^ vb < 2 ^ 256 := Nat.lt_of_not_le fun h => hov ((expBound_iff hB h1).mp h)
    rw [Nat.mod_eq_of_lt hlt] at hp
    simp [hov, exec_assignVar hp, bindTwice]

theorem exprEvals_word_eq {ctx : Context} {rt rt' : Runtime} {B v : Nat} (hBw : B < 2 ^ 256)
    (h : ExprEvals ctx rt (Expr.word B) (Value.word v) rt') : v = B := by
  have h2 := exprEvals_word ctx rt B
  rw [normWord_of_lt hBw] at h2
  have e := (h _ (Nat.lt_succ_self _)).symm.trans (h2 _ (Nat.lt_succ_self _))
  simp only [pure, EvmCompiler.Simulation.Interaction.pure,
    EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Prod.mk.injEq,
    Value.word.injEq] at e
  exact e.1

/-- **Checked `B ** e`** for a literal base `B` (solc types `10 ** e` at `uint256` for a narrow
    exponent: the result is a word). -/
theorem tailOK_exp {B K : Nat} (hB : ExpBound B K) (h1 : 1 < B) (hBw : B < 2 ^ 256)
    (hK : K < 2 ^ 256) {el er : MExpr} {cr : CExpr} {bl br : Nat} {t : String}
    (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true)
    (hel : ∀ d, Denote.evalExpr X.oracle X.fields d el = some B) :
    TailOK X S (expTail K t el er) el er (.localVar t) (.word B) cr
      (.binary .exp (.word B) cr) bl br 256 := by
  refine tailOK_guard (fun _ b => K < b) (· ^ ·) 0x11 (by decide) ht ?_ ?_ ?_
  · intro _ d _ va _ hR' hva' hvb' _ hb'
    have : va = B := by rw [hel d] at hva'; exact (Option.some.inj hva').symm
    subst this
    exact expTail_exec hB h1 hBw hK hR' hsl hsr (hel d) hvb' (pow_mono_lt hb' hbr)
  · intro _ a b _ hb' hf hcl' hcr'
    have := exprEvals_word_eq hBw hcl'; subst this
    have hlt : a ^ b < 2 ^ 256 := Nat.lt_of_not_le fun h => hf ((expBound_iff hB h1).mp h)
    exact ⟨hlt, exprEvals_binary nofun nofun hcr' hcl' (binaryApply_exp_ok hBw (pow_mono_lt hb' hbr) hlt)⟩
  · intro _ a b _ hb' hf hcl' hcr'
    have := exprEvals_word_eq hBw hcl'; subst this
    exact exprReverts_binary nofun nofun hcr' hcl' (by
      rw [hchk]; exact binaryApply_exp_overflow hBw (pow_mono_lt hb' hbr)
        ((expBound_iff hB h1).mpr hf))

end VeritySolidCore.Direct
