import VeritySolidCore.Core.StorageSteps

/-!
# SolidCore step facts the direct rules need beyond `Core/`

Revert propagation through the operands of a binary operator (SolidCore evaluates the right
operand first, then the left), and unsigned `<` on words.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source
open EvmCompiler.Simulation (Interaction)

/-- The right operand (evaluated first) reverts: the binary expression reverts. -/
theorem exprReverts_binary_rhs {ctx : Context} {rt : Runtime} {op : BinaryOp}
    {lhs rhs : Expr} {rd : RevertData}
    (hAnd : op = BinaryOp.boolAnd → False) (hOr : op = BinaryOp.boolOr → False)
    (hr : ExprReverts ctx rt rhs rd) :
    ExprReverts ctx rt (Expr.binary op lhs rhs) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hgr : Expr.orderFuel rhs < g := by simp [Expr.orderFuel] at hf; omega
  cases op <;> first
    | exact absurd rfl hAnd
    | exact absurd rfl hOr
    | (rw [Expr.evalFuel] <;> simp [hr g hgr, solidcore_simps])

/-- The right operand evaluates, the left one reverts: the binary expression reverts. -/
theorem exprReverts_binary_lhs {ctx : Context} {rt rt₁ : Runtime} {op : BinaryOp}
    {lhs rhs : Expr} {vr : Value} {rd : RevertData}
    (hAnd : op = BinaryOp.boolAnd → False) (hOr : op = BinaryOp.boolOr → False)
    (hr : ExprEvals ctx rt rhs vr rt₁) (hl : ExprReverts ctx rt₁ lhs rd) :
    ExprReverts ctx rt (Expr.binary op lhs rhs) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  have hgl : Expr.orderFuel lhs < g := by simp [Expr.orderFuel] at hf; omega
  have hgr : Expr.orderFuel rhs < g := by simp [Expr.orderFuel] at hf; omega
  cases op <;> first
    | exact absurd rfl hAnd
    | exact absurd rfl hOr
    | (rw [Expr.evalFuel] <;> simp [hr g hgr, hl g hgl, solidcore_simps])

/-- Unsigned `<` on in-range words. -/
theorem ltWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.ltWord a b = if a < b then 1 else 0 := by
  have h := u256_lt_ofNat hb ha
  simp only [SolidCore.Solidity.Shared.ltWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
    SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.lt,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, EvmYul.UInt256.fromBool]
  by_cases hab : a < b
  · simp only [Bool.toUInt256, decide_eq_true (h.mpr hab), if_true, if_pos hab]
    rfl
  · have : ¬ (EvmYul.UInt256.ofNat a < EvmYul.UInt256.ofNat b) := fun x => hab (h.mp x)
    simp only [Bool.toUInt256, decide_eq_false this, if_neg hab]
    rfl

theorem binaryApply_lt_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.lt (Value.word a) (Value.word b) =
      .ok (Value.word (if a < b then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, ltWord_eq ha hb, solidcore_simps]

/-- A single returned expression that reverts makes `return` revert. -/
theorem stmtEvals_returnValues_reverts {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {e : Expr} {rd : RevertData} (hVar : ∀ x, e = Expr.var x → False)
    (h : ExprReverts ctx rt e rd) :
    StmtEvals table ctx rt (Stmt.returnValues [e]) (.reverted rt rd) := by
  have hRet : Expr.evalReturnValue ctx rt e = Interaction.done (.error (.revert rd)) := by
    cases e with
    | var x => exact absurd rfl (hVar x)
    | _ => exact h.eval
  have hl : Expr.evalReturnListFuel (Expr.listEvalFuel [e]) ctx rt [e] =
      Interaction.done (.error (.revert rd)) := by
    obtain ⟨g, hg⟩ : ∃ g, Expr.listEvalFuel [e] = g + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (listEvalFuel_pos [e]))).symm⟩
    rw [hg, Expr.evalReturnListFuel]
    simp [hRet, solidcore_simps]
  exact ⟨1, by rw [Stmt.eval]; simp [Expr.evalReturnList, hl, solidcore_simps]⟩

end VeritySolidCore.Core
