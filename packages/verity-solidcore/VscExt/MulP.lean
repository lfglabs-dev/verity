-- Generic library content. See README.md, section W2.
import VscExt.IncDec
import VeritySolidCore.Direct.D15b.MathRules
import Batteries.Tactic.OpenPrivate

/-!
# W2: checked `*` with two operands that can both fail (`VscExt.MulP`)

The model (via-IR) evaluates the operands of `a * b` left to right. SolidCore (legacy) evaluates
them right to left. When both operands can revert, the two sides may therefore observe different
failures. The library's rules (`exprOK_tail`, `exprOK_narrowMul`) avoid the problem by requiring
one operand that never reverts (`nl = true ∨ nr = true`).

This module adds the second sound side condition: **both operands can only fail with the same
fixed panic `Panic(k)`**. The observed revert data is then the same whichever operand fails first.

* `ExprOKP X S pre e ce bits k` refines `ExprOK … false`: every revert is `Panic(k)` on both sides
  (`panicBytes k` in the model, `RevertData.panic k` in SolidCore).
* `exprOKP_tail` composes two `ExprOKP … k` operands through a tail that fails only with `Panic(k)`
  (`TailOKP`), with no order condition.
* `tailOKP_mul` (uint256, `mulTail`) and `tailOKP_mulN` (`uintN`, `mulNTail`, one or two cleanup
  casts) are the checked-`*` tails, both failing with `Panic(0x11)`.
* `ExprOKM … m` packs three modes: `0` never reverts, `1` reverts only with `Panic(0x11)`, `2` may
  revert with anything. `exprOKM_tail` is the mode-combining rule the checker uses.
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.D15b

open private mulNTail_exec_ok mulNTail_exec_ovf from VeritySolidCore.Direct.D15b.MathRules

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## The fixed-panic expression judgment -/

/-- **Expression judgment with a fixed failure**: as `ExprOK`, but every revert is `Panic(k)` on
    both sides. -/
def ExprOKP (X : DCtx) (S : DScope) (pre : List MStmt) (e : MExpr) (ce : CExpr) (bits k : Nat) :
    Prop :=
  ∀ d0 d rt, SRel X S d0 d rt →
    (∃ d', execStmtList X.oracle X.fields d pre = .continue d' ∧ SRel X S d0 d' rt ∧
      ∃ v, evalExpr X.oracle X.fields d' e = some v ∧ v < 2 ^ bits ∧
        ExprEvals X.ctx rt ce (Value.word v) rt) ∨
    (execStmtList X.oracle X.fields d pre = .revertWithData (panicBytes k) ∧
      ExprReverts X.ctx rt ce (RevertData.panic k))

theorem ExprOKP.toExprOK {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits k : Nat}
    (hk : k < 2 ^ 256) (h : ExprOKP X S pre e ce bits k) : ExprOK X S pre e ce bits false := by
  intro d0 d rt hR
  rcases h d0 d rt hR with h1 | ⟨hx, hrev⟩
  · exact Or.inl h1
  · exact Or.inr ⟨rfl, _, _, hx, hrev, revertAgrees_panic X.P hk⟩

/-- An operand that never reverts fails "only with `Panic(k)`" for every `k`. -/
theorem exprOKP_of_nr {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} (k : Nat)
    (h : ExprOK X S pre e ce bits true) : ExprOKP X S pre e ce bits k :=
  fun _ _ _ hR => Or.inl (h.cont hR)

/-- `uintCleanup n` around a value already below `2 ^ n` (as `exprOK_cleanup`). -/
theorem exprOKP_cleanup {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits n k : Nat}
    (h : ExprOKP X S pre e ce bits k) (h0 : 0 < n) (hn : n ≤ 256) (hb : bits ≤ n) :
    ExprOKP X S pre e (Expr.castOp CastKind.uintCleanup n ce) bits k := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hx, hrev⟩
  · exact Or.inl ⟨d', hx, hR', v, hv, hvb,
      exprEvals_uintCleanup hce (uintCleanup_word_of_lt h0 hn (pow_mono_lt hvb hb))⟩
  · exact Or.inr ⟨hx, exprReverts_castOp hrev⟩

/-- A temporary bound by `letVar` to the expression's value (as `exprOK_let`). -/
theorem exprOKP_let {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits k : Nat} {t : String}
    (h : ExprOKP X S pre e ce bits k) (ht : t ∉ S.mnames) :
    ExprOKP X S (pre ++ [.letVar t e]) (.localVar t) ce bits k := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hx, hrev⟩
  · refine Or.inl ⟨_, ?_, hR'.bind v ht, v, ?_, hvb, hce⟩
    · rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_letVar hv]
    · rw [eval_localVar, lookupValue_bindValue_eq]
  · exact Or.inr ⟨execStmtList_append_revertWithData _ hx, hrev⟩

/-! ## Tails failing with a fixed panic -/

/-- `TailOK` whose failure is `Panic(k)` on both sides. -/
def TailOKP (X : DCtx) (S : DScope) (tail : List MStmt) (el er e : MExpr) (cl cr ce : CExpr)
    (bl br bo k : Nat) : Prop :=
  ∀ d0 d rt va vb, SRel X S d0 d rt → evalExpr X.oracle X.fields d el = some va →
    evalExpr X.oracle X.fields d er = some vb → va < 2 ^ bl → vb < 2 ^ br →
    ExprEvals X.ctx rt cl (Value.word va) rt → ExprEvals X.ctx rt cr (Value.word vb) rt →
    (∃ d' v, execStmtList X.oracle X.fields d tail = .continue d' ∧ SRel X S d0 d' rt ∧
      evalExpr X.oracle X.fields d' e = some v ∧ v < 2 ^ bo ∧
      ExprEvals X.ctx rt ce (Value.word v) rt) ∨
    (execStmtList X.oracle X.fields d tail = .revertWithData (panicBytes k) ∧
      ExprReverts X.ctx rt ce (RevertData.panic k))

theorem TailOKP.toTailOK {tail : List MStmt} {el er e : MExpr} {cl cr ce : CExpr}
    {bl br bo k : Nat} (hk : k < 2 ^ 256) (T : TailOKP X S tail el er e cl cr ce bl br bo k) :
    TailOK X S tail el er e cl cr ce bl br bo := by
  intro d0 d rt va vb hR hva hvb ha hb hcl hcr
  rcases T d0 d rt va vb hR hva hvb ha hb hcl hcr with h | ⟨hx, hrev⟩
  · exact Or.inl h
  · exact Or.inr ⟨_, _, hx, hrev, revertAgrees_panic X.P hk⟩

/-- **The W2 composition rule.** Two operands that can only fail with `Panic(k)`, through a tail
    that can only fail with `Panic(k)`: no evaluation-order side condition is needed. When the
    model's left operand fails, SolidCore (right operand first) either fails on the right operand
    with the same `Panic(k)` or evaluates it and then fails on the left one. -/
theorem exprOKP_tail {pl pr tail : List MStmt} {el er e : MExpr} {cl cr ce : CExpr}
    {bl br bo k : Nat} (N : CNode X cl cr ce) (T : TailOKP X S tail el er e cl cr ce bl br bo k)
    (hl : ExprOKP X S pl el cl bl k) (hr : ExprOKP X S pr er cr br k)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true) :
    ExprOKP X S ((pl ++ pr) ++ tail) e ce bo k := by
  intro d0 d rt hR
  rcases hl d0 d rt hR with ⟨d1, hx1, hR1, vl, hvl, hbl, hcl⟩ | ⟨hx1, hrevl⟩
  · rcases hr d0 d1 rt hR1 with ⟨d2, hx2, hR2, vr, hvr, hbr, hcr⟩ | ⟨hx2, hrevr⟩
    · have hx : execStmtList X.oracle X.fields d (pl ++ pr) = .continue d2 := by
        rw [execStmtList_append_continue _ hx1, hx2]
      rcases T d0 d2 rt vl vr hR2 (by rw [eval_stable hR1 hR2 hx2 hst, hvl]) hvr hbl hbr hcl hcr
        with ⟨d', v, hxt, hR', hv, hvb, hce⟩ | ⟨hxt, hrev⟩
      · exact Or.inl ⟨d', by rw [execStmtList_append_continue _ hx, hxt], hR', v, hv, hvb, hce⟩
      · exact Or.inr ⟨by rw [execStmtList_append_continue _ hx, hxt], hrev⟩
    · exact Or.inr ⟨by rw [List.append_assoc, execStmtList_append_continue _ hx1,
        execStmtList_append_revertWithData _ hx2], N.revR rt _ hrevr⟩
  · refine Or.inr ⟨by rw [List.append_assoc]; exact execStmtList_append_revertWithData _ hx1, ?_⟩
    rcases hr d0 d rt hR with ⟨_, _, _, vr, _, _, hcr⟩ | ⟨_, hrevr⟩
    · exact N.revL rt vr _ hcr hrevl
    · exact N.revR rt _ hrevr

/-- `tailOK_guard` with the failure kept as `Panic(code)`. -/
theorem tailOKP_guard {tail : List MStmt} {el er : MExpr} {cl cr ce : CExpr} {bl br bo : Nat}
    {t : String} (fail : Nat → Nat → Prop) [∀ a b, Decidable (fail a b)] (f : Nat → Nat → Nat)
    (code : Nat) (ht : t ∉ S.mnames)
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
    TailOKP X S tail el er (.localVar t) cl cr ce bl br bo code := by
  intro d0 d rt va vb hR hva hvb ha hb hcl hcr
  rw [hexec d0 d rt va vb hR hva hvb ha hb]
  by_cases hf : fail va vb
  · rw [if_pos hf]
    exact Or.inr ⟨rfl, hfail rt va vb ha hb hf hcl hcr⟩
  · rw [if_neg hf]
    obtain ⟨hlt, hce⟩ := hok rt va vb ha hb hf hcl hcr
    refine Or.inl ⟨_, _, rfl, hR.bindTwice _ ht, ?_, hlt, hce⟩
    simp only [bindTwice, eval_localVar, lookupValue_bindValue_eq]

/-- **Checked uint256 `*`** (the model's `mulTail`), failing only with `Panic(0x11)`. -/
theorem tailOKP_mul {el er : MExpr} {cl cr : CExpr} {bl br : Nat} {t : String}
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    TailOKP X S (mulTail t el er) el er (.localVar t) cl cr (.binary .mul cl cr) bl br 256 0x11 :=
  tailOKP_guard (fun a b => 2 ^ 256 ≤ a * b) (· * ·) 0x11 ht
    (fun _ _ _ _ _ hR hva hvb ha hb =>
      mulTail_exec hR hsl hsr hva hvb (pow_mono_lt ha hbl) (pow_mono_lt hb hbr))
    (fun _ _ _ ha hb hf hcl hcr => ⟨by omega, exprEvals_binary nofun nofun hcr hcl
      (binaryApply_mul_ok (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) (by omega))⟩)
    (fun _ _ _ ha hb hf hcl hcr => exprReverts_binary nofun nofun hcr hcl
      (by rw [hchk]; exact binaryApply_mul_overflow (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) hf))

/-- **Checked uint256 `-`** (the model's `checkedSubTail`), failing only with `Panic(0x11)`: an
    operand of a checked `*` that may itself fail (e.g. an elapsed-time difference). -/
theorem tailOKP_sub {el er : MExpr} {cl cr : CExpr} {bl br : Nat} {t : String}
    (hbl : bl ≤ 256) (hbr : br ≤ 256) (ht : t ∉ S.mnames)
    (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) (hchk : X.ctx.checked = true) :
    TailOKP X S (checkedSubTail t el er) el er (.localVar t) cl cr (.binary .sub cl cr) bl br bl
      0x11 :=
  tailOKP_guard (fun a b => a < b) (· - ·) 0x11 ht
    (fun _ _ _ _ _ hR hva hvb ha _ =>
      checkedSubTail_exec hR hsl hsr hva hvb (pow_mono_lt ha hbl))
    (fun _ _ _ ha _ hf hcl hcr => ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha,
      exprEvals_binary nofun nofun hcr hcl (binaryApply_sub_word (pow_mono_lt ha hbl) (by omega))⟩)
    (fun _ _ _ ha hb hf hcl hcr => exprReverts_binary nofun nofun hcr hcl
      (by rw [hchk]; exact binaryApply_sub_word_underflow (pow_mono_lt ha hbl) (pow_mono_lt hb hbr) hf))

/-! ## Narrow checked `*` (`uintN`, `mulNTail`) -/

/-- SolidCore's `uintN` checked product: one or two `uintCleanup n` casts around `l * r`. -/
def cleanN (n : Nat) (dbl : Bool) (ce : CExpr) : CExpr :=
  if dbl then .castOp .uintCleanup n (.castOp .uintCleanup n ce) else .castOp .uintCleanup n ce

theorem cnode_cleanN {cl cr : CExpr} (n : Nat) (dbl : Bool) :
    CNode X cl cr (cleanN n dbl (.binary .mul cl cr)) := by
  have hb : CNode X cl cr (.binary .mul cl cr) := cnode_binary (op := .mul) nofun nofun
  cases dbl
  · exact hb.cleanup
  · exact hb.cleanup.cleanup

theorem exprEvals_cleanN {rt : Runtime} {ce : CExpr} {n v : Nat} (dbl : Bool) (h0 : 0 < n)
    (hn : n ≤ 256) (hv : v < 2 ^ n) (h : ExprEvals X.ctx rt ce (Value.word v) rt) :
    ExprEvals X.ctx rt (cleanN n dbl ce) (Value.word v) rt := by
  have h1 := exprEvals_uintCleanup h (uintCleanup_word_of_lt h0 hn hv)
  cases dbl
  · exact h1
  · exact exprEvals_uintCleanup h1 (uintCleanup_word_of_lt h0 hn hv)

theorem exprReverts_cleanN {rt : Runtime} {ce : CExpr} {n : Nat} {rd : RevertData} (dbl : Bool)
    (h : ExprReverts X.ctx rt (.castOp .uintCleanup n ce) rd) :
    ExprReverts X.ctx rt (cleanN n dbl ce) rd := by
  cases dbl
  · exact h
  · exact exprReverts_castOp h

/-- SolidCore's `uintN` product overflows: `Panic(0x11)` from `*` or from the cleanup. -/
theorem exprReverts_mulN {rt : Runtime} {cl cr : CExpr} {n va vb : Nat} (hchk : X.ctx.checked = true)
    (hn0 : 0 < n) (hn : n < 256) (ha : va < 2 ^ 256) (hb : vb < 2 ^ 256) (hovf : 2 ^ n ≤ va * vb)
    (hcl : ExprEvals X.ctx rt cl (Value.word va) rt) (hcr : ExprEvals X.ctx rt cr (Value.word vb) rt) :
    ExprReverts X.ctx rt (.castOp .uintCleanup n (.binary .mul cl cr)) (RevertData.panic 0x11) := by
  by_cases h256 : va * vb < 2 ^ 256
  · exact exprReverts_uintCleanup (exprEvals_binary (op := .mul) nofun nofun hcr hcl
      (binaryApply_mul_ok ha hb h256)) (hchk ▸ uintCleanup_overflow hn0 (by omega) h256 hovf)
  · exact exprReverts_castOp (exprReverts_binary (op := .mul) nofun nofun hcr hcl
      (hchk ▸ binaryApply_mul_overflow ha hb (by omega)))

/-- **Checked `uintN` `*`** (`0 < n < 256`), failing only with `Panic(0x11)`. -/
theorem tailOKP_mulN {el er : MExpr} {cl cr : CExpr} {bl br n : Nat} {t : String} (dbl : Bool)
    (hchk : X.ctx.checked = true) (hn0 : 0 < n) (hn : n < 256) (hbl : bl ≤ 256) (hbr : br ≤ 256)
    (ht : t ∉ S.mnames) (hsl : exprOnlyEnvAndUnwrittenLocals [t] el = true)
    (hsr : exprOnlyEnvAndUnwrittenLocals [t] er = true) :
    TailOKP X S (mulNTail n t el er) el er (.localVar t) cl cr (cleanN n dbl (.binary .mul cl cr))
      bl br n 0x11 := by
  intro d0 d rt va vb hR hva hvb ha hb hcl hcr
  have ha' := pow_mono_lt ha hbl
  have hb' := pow_mono_lt hb hbr
  by_cases hok : va * vb < 2 ^ n
  · have h256 : va * vb < 2 ^ 256 := Nat.lt_trans hok (Nat.pow_lt_pow_right (by decide) hn)
    obtain ⟨d3, hxt, hlk, hR3⟩ := mulNTail_exec_ok hR hn ht hsl hsr hva hvb ha' hb' hok
    refine Or.inl ⟨d3, va * vb, hxt, hR3, by simp [Denote.evalExpr, hlk], hok, ?_⟩
    exact exprEvals_cleanN dbl hn0 (by omega) hok
      (exprEvals_binary (op := .mul) nofun nofun hcr hcl (binaryApply_mul_ok ha' hb' h256))
  · exact Or.inr ⟨mulNTail_exec_ovf hR hn ht hsl hsr hva hvb ha' hb' (by omega),
      exprReverts_cleanN dbl (exprReverts_mulN hchk hn0 hn ha' hb' (by omega) hcl hcr)⟩

/-! ## Modes -/

/-- The three failure modes: `0` never reverts, `1` only `Panic(0x11)`, otherwise anything. -/
def ExprOKM (X : DCtx) (S : DScope) (pre : List MStmt) (e : MExpr) (ce : CExpr) (bits : Nat) :
    Nat → Prop
  | 0 => ExprOK X S pre e ce bits true
  | 1 => ExprOKP X S pre e ce bits 0x11
  | _ => ExprOK X S pre e ce bits false

/-- The mode of a guarded `Panic(0x11)` operation from its operands' modes: `1` when both
    operands fail at most with `Panic(0x11)`, `2` when one never fails (the library's order
    condition), and no result otherwise (the operand-order side condition fails). -/
def mulMode (ml mr : Nat) : Option Nat :=
  if ml ≤ 1 && mr ≤ 1 then some 1 else if ml == 0 || mr == 0 then some 2 else none

theorem ExprOKM.toP {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits m : Nat} (hm : m ≤ 1)
    (h : ExprOKM X S pre e ce bits m) : ExprOKP X S pre e ce bits 0x11 := by
  match m, hm with
  | 0, _ => exact exprOKP_of_nr _ h
  | 1, _ => exact h

theorem ExprOKM.toOK {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits m : Nat}
    (h : ExprOKM X S pre e ce bits m) : ExprOK X S pre e ce bits (m == 0) := by
  match m with
  | 0 => exact h
  | 1 => exact ExprOKP.toExprOK (by decide) h
  | _ + 2 => exact h

theorem exprOKM_any {pre : List MStmt} {e : MExpr} {ce : CExpr} {bits : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce bits nr) : ExprOKM X S pre e ce bits (if nr then 0 else 2) := by
  cases nr
  · exact h
  · exact h

/-- **Mode-combining rule** for a tail failing only with `Panic(0x11)`. -/
theorem exprOKM_tail {pl pr tail : List MStmt} {el er e : MExpr} {cl cr ce : CExpr}
    {bl br bo ml mr m : Nat} (N : CNode X cl cr ce)
    (T : TailOKP X S tail el er e cl cr ce bl br bo 0x11)
    (hl : ExprOKM X S pl el cl bl ml) (hr : ExprOKM X S pr er cr br mr)
    (hm : mulMode ml mr = some m)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars pr) el = true) :
    ExprOKM X S ((pl ++ pr) ++ tail) e ce bo m := by
  unfold mulMode at hm
  split at hm
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    cases hm
    exact exprOKP_tail N T (hl.toP hc.1) (hr.toP hc.2) hst
  · split at hm
    · rename_i hc
      cases hm
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      exact exprOK_tail N (T.toTailOK (by decide)) hl.toOK hr.toOK
        (by rcases hc with h | h <;> simp [h]) hst
    · cases hm

end VeritySolidCore.Direct.Ext
