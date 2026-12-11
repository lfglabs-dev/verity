import VeritySolidCore.Direct.ArithRules3

/-!
# Direct rules: enum values

An enum value is a word on both sides. SolidCore converts a `uint` to an enum with
`enumFromUInt k e` (`k` the largest member), which reverts with `Panic(0x21)` when the value
exceeds `k`; the importer passes the word through. `exprOK_enumFit`: when the operand's width
already bounds it by `k` (`2 ^ b ≤ k + 1`; an enum constant `E.X` lowers to the conversion of
its literal index), the conversion is the identity and cannot fail. A conversion that can fail
(an operand wider than the enum) is not covered: no model counterpart is checked for it, so the
checker rejects it.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

theorem enumFromUIntValue_word {k w : Nat} (hk : k < 2 ^ 256) (hw : w < 2 ^ 256) (h : w ≤ k) :
    enumFromUIntValue k (Value.word w) = .ok (Value.word w) := by
  simp [enumFromUIntValue, Value.forceAbiLazy, norm_of_lt hk, norm_of_lt hw, h, solidcore_simps]

theorem exprEvals_enumFromUInt {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v v' : Value}
    {k : Nat} (h : ExprEvals ctx rt e v rt') (hc : enumFromUIntValue k v = .ok v') :
    ExprEvals ctx rt (Expr.enumFromUInt k e) v' rt' := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, hc, solidcore_simps]

theorem exprReverts_enumFromUInt {ctx : Context} {rt : Runtime} {e : CExpr} {k : Nat}
    {rd : RevertData} (h : ExprReverts ctx rt e rd) :
    ExprReverts ctx rt (Expr.enumFromUInt k e) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, solidcore_simps]

/-- **`E(x)`** of a value whose width bounds it by the largest member `k`: the identity. -/
theorem exprOK_enumFit {pre : List MStmt} {e : MExpr} {ce : CExpr} {b k : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (hk : k < 2 ^ 256) (hb : 2 ^ b ≤ k + 1) :
    ExprOK X S pre e (.enumFromUInt k ce) b nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hvk : v ≤ k := by omega
    refine Or.inl ⟨d', hx, hR', v, hv, hvb, exprEvals_enumFromUInt hce ?_⟩
    exact enumFromUIntValue_word hk (by omega) hvk
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_enumFromUInt hrev, hrel⟩

end VeritySolidCore.Direct
