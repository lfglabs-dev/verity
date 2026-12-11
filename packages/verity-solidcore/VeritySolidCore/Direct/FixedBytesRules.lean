import VeritySolidCore.Direct.IteMerge

/-!
# Direct rules: fixed-size bytes returns and `if`/`else` with a shared model tail

* `exprOK_maskWord`: masking a model expression whose value is a known constant `w` with `mask`
  satisfying `w &&& mask = w` is the identity (used for `bytesN` high-bit cleanup masks
  `(2^(8n) - 1) * 2^(8*(32-n))`).
* `stmtOK_return1FB`: returning a literal `bytesN` word `v < 2^b` in SolidCore against a model
  expression evaluating to `v * 2^sh` (left-aligned).
* `stmtOK_itePost`: distributing a model suffix `post` (after an `ite` whose branches assign
  the same temporary and `post` returns it) into both branches of SolidCore's `ifElse` when
  both branches exit.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (stmtListAssignedVars)
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

theorem exprEvals_word_unique {ctx : Context} {rt : Runtime} {w v : Nat}
    (hw : w < 2 ^ 256) (h : ExprEvals ctx rt (.word w) (Value.word v) rt) : v = w := by
  have he := exprEvals_word ctx rt w
  rw [normWord_of_lt hw] at he
  have h1 := h (Expr.orderFuel (.word w) + 1) (Nat.lt_succ_self _)
  have h2 := he (Expr.orderFuel (.word w) + 1) (Nat.lt_succ_self _)
  have e := h1.symm.trans h2
  simp only [EvmCompiler.Simulation.Interaction.pure, Pure.pure,
    EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Prod.mk.injEq,
    Value.word.injEq] at e
  exact e.1

/-- Masking an expression whose value is `w` with a mask that preserves `w` is the identity. -/
theorem exprOK_maskWord {pre : List MStmt} {e : MExpr} {w mask : Nat} {nr : Bool}
    (h : ExprOK X S pre e (.word w) 256 nr) (hw : w < 2 ^ 256) (hm : mask < 2 ^ 256)
    (heq : w &&& mask = w) :
    ExprOK X S pre (.bitAnd e (.literal mask)) (.word w) 256 nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d1, hx, hR1, v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hvw : v = w := exprEvals_word_unique hw hce
    subst hvw
    refine Or.inl ⟨d1, hx, hR1, v, ?_, hw, hce⟩
    rw [eval_bitAnd hv (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hw hm, heq]
  · exact Or.inr ⟨hnr, bytes, rd, hx, hrev, hrel⟩

/-- **`return w`** of a literal `bytesN` word `w < 2^b` against a model expression evaluating to
    the left-aligned word `w * 2^sh`. -/
theorem stmtOK_return1FB {pre : List MStmt} {e : MExpr} {v b sh : Nat}
    (h : ExprOK X S pre e (.word (v * 2 ^ sh)) 256 true) (hv : v < 2 ^ b) (hbs : b + sh ≤ 256) :
    StmtOK X S S false false (.entry [(b, sh)]) (pre ++ [.returnValues [e]])
      (.returnValues [.word v]) := by
  have h256 : v * 2 ^ sh < 2 ^ 256 := by
    have h1 : v * 2 ^ sh < 2 ^ b * 2 ^ sh := Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hbs)
  have hv256 : v < 2 ^ 256 :=
    Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, w, hw, _, hce⟩ := h.cont hR
  have hweq : w = v * 2 ^ sh := exprEvals_word_unique h256 hce
  subst hweq
  have hl : evalExprList X.oracle X.fields d1 [e] = some [v * 2 ^ sh] := by
    rw [denoteEvalExprList_cons, hw, denoteEvalExprList_nil]
  have he : ExprEvals X.ctx rt (.word v) (Value.word v) rt := by
    simpa [normWord_of_lt hv256] using exprEvals_word X.ctx rt v
  refine ⟨_, stmtEvals_returnValues (exprReturnListEvals_cons (fun _ hx => nomatch hx)
    he (exprReturnListEvals_nil _ _)), ?_⟩
  rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_returnValues hl]
  refine ⟨rfl, [v * 2 ^ sh], [v], ?_, rfl, ⟨hv, rfl, trivial⟩, hR1.storage, hR1.logs⟩
  simp [wordNormalize_eq_of_lt h256]

/-- **`if (c) ct else ce`** when both branches exit (`ft = false`) and the model has literal
    `let`s `ds`, `ite c mt me`, and a shared suffix `post` distributed into both branches. -/
theorem stmtOK_itePost {ST SE : DScope} {rv : Bool} {md : Mode}
    {pc ds mt me post : List MStmt} {ec : MExpr} {cc : CExpr} {bc : Nat} {nc : Bool}
    {ct ce : CStmt}
    (hc : ExprOK X S pc ec cc bc nc) (hbc : bc ≤ 256) (hds : deadLetsB ds = true)
    (hfresh : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars ds)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ds) ec = true)
    (ht : StmtOK X S ST false rv md (mt ++ post) ct)
    (he : StmtOK X S SE false rv md (me ++ post) ce) :
    StmtOK X S { S with smallArr := ST.smallArr.filter (SE.smallArr.contains ·) }
      false rv md (pc ++ (ds ++ .ite ec mt me :: post)) (.ifElse cc ct ce) := by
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
      refine ⟨r, stmtEvals_ifElse_false hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]) hr, ?_⟩
      simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact ho.transfer (fun d' rt' h1 h2 => by
          rw [h1, h2] at ho; exact absurd ho.1 Bool.false_ne_true)
        (fun c h => List.mem_append_right _ h)
        (fun _ _ hs => List.contains_iff_mem.mp (List.mem_filter.mp hs).2)
    · obtain ⟨r, hr, ho⟩ := ht d0 d2 rt hR2
      refine ⟨r, stmtEvals_ifElse_true hcc (expectWord_of_lt hv256)
        (by rw [wordTruthy_of_lt hv256]; simp [h0]) hr, ?_⟩
      simp only [bne_iff_ne, ne_eq, h0, not_false_eq_true, ↓reduceIte]
      exact ho.transfer (fun d' rt' h1 h2 => by
          rw [h1, h2] at ho; exact absurd ho.1 Bool.false_ne_true)
        (fun c h => List.mem_append_left _ h)
        (fun _ _ hs => (List.mem_filter.mp hs).1)
  · refine ⟨_, stmtEvals_ifElse_cond_reverts hrev, ?_⟩
    rw [execStmtList_append_revertWithData _ hx]
    exact hrel

end VeritySolidCore.Direct
