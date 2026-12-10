import VeritySolidCore.Direct.ArithRules2
import VeritySolidCore.Direct.StmtRules2

/-!
# Direct rules: bitwise operators, casts, constant ternaries

* `&`, `|`, `^` on words: one `BinSpec` each (the model's `Uint256.and/or/xor` against
  SolidCore's EVM `land/lor/xor`), so they compose through `exprOK_binary` with the same
  evaluation-order side condition as the comparisons.
* `uintN(x)` (SolidCore's `uintCast n`): the identity on a value already below `2 ^ n`
  (`exprOK_castFit`), and the model's mask `x & (2^n - 1)` otherwise (`exprOK_castMask`).
* `c ? a : b` with a constant condition (a folded constant expression): the taken branch.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-! ## Words -/

theorem liftEvmBinary_eq {f : EvmYul.UInt256 → EvmYul.UInt256 → EvmYul.UInt256}
    {g : Nat → Nat → Nat}
    (hf : ∀ x y : Nat, x < 2 ^ 256 → y < 2 ^ 256 →
      (f (EvmYul.UInt256.ofNat x) (EvmYul.UInt256.ofNat y)).toNat = g x y)
    {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hg : g a b < 2 ^ 256) :
    SolidCore.Solidity.Shared.liftEvmBinary f a b = g a b := by
  simp only [SolidCore.Solidity.Shared.liftEvmBinary, SolidCore.Solidity.Shared.ofEvmWord,
    SolidCore.Solidity.Shared.toEvmWord, norm_of_lt ha, norm_of_lt hb, hf a b ha hb,
    norm_of_lt hg]

theorem land_ofNat (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (EvmYul.UInt256.land (EvmYul.UInt256.ofNat x) (EvmYul.UInt256.ofNat y)).toNat = x &&& y := by
  have hxy : x &&& y < 2 ^ 256 := Nat.lt_of_le_of_lt Nat.and_le_left hx
  simp only [EvmYul.UInt256.land, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, Fin.land,
    BitVec.toFin_ofNat, Fin.val_ofNat]
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt hxy

theorem lor_ofNat (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (EvmYul.UInt256.lor (EvmYul.UInt256.ofNat x) (EvmYul.UInt256.ofNat y)).toNat = x ||| y := by
  have hxy : x ||| y < 2 ^ 256 := Nat.or_lt_two_pow hx hy
  simp only [EvmYul.UInt256.lor, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, Fin.lor,
    BitVec.toFin_ofNat, Fin.val_ofNat]
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt hxy

theorem xor_ofNat (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (EvmYul.UInt256.xor (EvmYul.UInt256.ofNat x) (EvmYul.UInt256.ofNat y)).toNat = x ^^^ y := by
  have hxy : x ^^^ y < 2 ^ 256 := Nat.xor_lt_two_pow hx hy
  simp only [EvmYul.UInt256.xor, EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, Fin.xor,
    BitVec.toFin_ofNat, Fin.val_ofNat]
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact Nat.mod_eq_of_lt hxy

theorem uint256_or_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.or a b).val = a ||| b := by
  have hab : a ||| b < 2 ^ 256 := Nat.or_lt_two_pow ha hb
  simp only [Verity.Core.Uint256.or, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  rw [hM, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact Nat.mod_eq_of_lt hab

theorem uint256_xor_val {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.xor a b).val = a ^^^ b := by
  have hab : a ^^^ b < 2 ^ 256 := Nat.xor_lt_two_pow ha hb
  simp only [Verity.Core.Uint256.xor, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus]
  have hM : Verity.Core.UINT256_MODULUS = 2 ^ 256 := rfl
  rw [hM, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact Nat.mod_eq_of_lt hab

/-! ## Bitwise operators -/

/-- The bitwise operators. -/
inductive BitK where
  | band | bor | bxor
  deriving Repr

def BitK.mk : BitK → MExpr → MExpr → MExpr
  | .band => .bitAnd | .bor => .bitOr | .bxor => .bitXor

def BitK.op : BitK → BinaryOp
  | .band => .bitAnd | .bor => .bitOr | .bxor => .bitXor

def BitK.isOp : BitK → BinaryOp → Bool
  | .band, .bitAnd | .bor, .bitOr | .bxor, .bitXor => true
  | _, _ => false

def BitK.f : BitK → Nat → Nat → Nat
  | .band => (· &&& ·) | .bor => (· ||| ·) | .bxor => (· ^^^ ·)

theorem BitK.isOp_eq {k : BitK} {op : BinaryOp} (h : k.isOp op = true) : op = k.op := by
  cases k <;> cases op <;> simp_all [BitK.isOp, BitK.op]

theorem BitK.f_lt (k : BitK) {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : k.f a b < 2 ^ n := by
  cases k
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.xor_lt_two_pow ha hb

/-- The model's operator, on any naturals. -/
def BitK.mf : BitK → Nat → Nat → Nat
  | .band, a, b => (Verity.Core.Uint256.and a b).val
  | .bor, a, b => (Verity.Core.Uint256.or a b).val
  | .bxor, a, b => (Verity.Core.Uint256.xor a b).val

theorem BitK.mf_eq (k : BitK) {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    k.mf a b = k.f a b := by
  cases k
  · exact uint256_and_val ha hb
  · exact uint256_or_val ha hb
  · exact uint256_xor_val ha hb

theorem BitK.eval (k : BitK) {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {a b : MExpr} {va vb : Nat} (ha : Denote.evalExpr oracle fields d a = some va)
    (hb : Denote.evalExpr oracle fields d b = some vb) :
    Denote.evalExpr oracle fields d (k.mk a b) = some (k.mf va vb) := by
  cases k <;> (simp only [BitK.mk, BitK.mf]; unfold Denote.evalExpr; rw [ha, hb]; rfl)

theorem BitK.core (k : BitK) {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked k.op (Value.word a) (Value.word b) = .ok (Value.word (k.mf a b)) := by
  have hf : k.f a b < 2 ^ 256 := k.f_lt ha hb
  rw [k.mf_eq ha hb]
  cases k
  · have e := liftEvmBinary_eq land_ofNat ha hb hf
    simp only [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
    simp [BinaryOp.applyWord, SolidCore.Solidity.Shared.andWord, BitK.op, BitK.f, e]
    rfl
  · have e := liftEvmBinary_eq lor_ofNat ha hb hf
    simp only [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
    simp [BinaryOp.applyWord, SolidCore.Solidity.Shared.orWord, BitK.op, BitK.f, e]
    rfl
  · have e := liftEvmBinary_eq xor_ofNat ha hb hf
    simp only [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
    simp [BinaryOp.applyWord, SolidCore.Solidity.Shared.xorWord, BitK.op, BitK.f, e]
    rfl

def BitK.bo : BitK → Nat → Nat → Nat
  | .band, bl, br => min bl br
  | _, bl, br => max bl br

theorem BitK.spec (k : BitK) {bl br : Nat} (hl : bl ≤ 256) (hr : br ≤ 256) :
    BinSpec X k.mk k.op bl br (k.bo bl br) k.mf where
  noAnd := by cases k <;> nofun
  noOr := by cases k <;> nofun
  model _ _ _ _ _ ha hb := k.eval ha hb
  core va vb ha hb := k.core (pow_mono_lt ha hl) (pow_mono_lt hb hr)
  range va vb ha hb := by
    rw [k.mf_eq (pow_mono_lt ha hl) (pow_mono_lt hb hr)]
    cases k with
    | band =>
        simp only [BitK.f, BitK.bo]
        by_cases h : bl ≤ br
        · rw [Nat.min_eq_left h, Nat.and_comm]; exact Nat.and_lt_two_pow _ ha
        · rw [Nat.min_eq_right (by omega)]; exact Nat.and_lt_two_pow _ hb
    | bor | bxor =>
        exact BitK.f_lt _ (pow_mono_lt ha (Nat.le_max_left _ _)) (pow_mono_lt hb (Nat.le_max_right _ _))

/-! ## Casts -/

theorem exprEvals_uintCast {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v v' : Value} {n : Nat}
    (h : ExprEvals ctx rt e v rt') (hc : uintCast? n v = .ok v') :
    ExprEvals ctx rt (Expr.castOp CastKind.uintCast n e) v' rt' := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hg : Expr.orderFuel e < g := by simp [Expr.orderFuel] at hf; omega
  simp [h g hg, hc, solidcore_simps]

theorem uintCast_word {n w : Nat} (h0 : 0 < n) (hn : n ≤ 256) (hw : w < 2 ^ 256) :
    uintCast? n (Value.word w) = .ok (Value.word (w % 2 ^ n)) := by
  simp [uintCast?, Value.forceAbiLazy, Value.asStorageWord?, h0, hn, norm_of_lt hw,
    solidcore_simps]

/-- **`uintN(x)`** of a value already below `2 ^ n`: no model counterpart. -/
theorem exprOK_castFit {pre : List MStmt} {e : MExpr} {ce : CExpr} {b n : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (h0 : 0 < n) (hn : n ≤ 256) (hb : b ≤ n) :
    ExprOK X S pre e (.castOp CastKind.uintCast n ce) b nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hvn : v < 2 ^ n := pow_mono_lt hvb hb
    refine Or.inl ⟨d', hx, hR', v, hv, hvb, exprEvals_uintCast hce ?_⟩
    rw [uintCast_word h0 hn (pow_mono_lt hvn hn), Nat.mod_eq_of_lt hvn]
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_castOp hrev, hrel⟩

/-- **`uintN(x)`** narrowing, against the model's mask `x & (2^n - 1)`. -/
theorem exprOK_castMask {pre : List MStmt} {e : MExpr} {ce : CExpr} {b n : Nat} {nr : Bool}
    (h : ExprOK X S pre e ce b nr) (h0 : 0 < n) (hn : n ≤ 256) (hb : b ≤ 256) :
    ExprOK X S pre (.bitAnd e (.literal (2 ^ n - 1))) (.castOp CastKind.uintCast n ce) n nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · have hv256 : v < 2 ^ 256 := pow_mono_lt hvb hb
    have hm : 2 ^ n - 1 < 2 ^ 256 :=
      Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) hn)
    refine Or.inl ⟨d', hx, hR', v % 2 ^ n, ?_, Nat.mod_lt _ (Nat.two_pow_pos _),
      exprEvals_uintCast hce (uintCast_word h0 hn hv256)⟩
    rw [eval_bitAnd hv (eval_literal _), wordNormalize_eq_of_lt hm, uint256_and_val hv256 hm,
      Nat.and_two_pow_sub_one_eq_mod]
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_castOp hrev, hrel⟩

/-! ## Constant ternaries -/

theorem exprEvals_ternary_word {ctx : Context} {rt rt' : Runtime} {k : Nat} {a b : CExpr}
    {v : Value} (hk : k < 2 ^ 256) (hc : ExprEvals ctx rt (if k = 0 then b else a) v rt') :
    ExprEvals ctx rt (Expr.ternary (Expr.word k) a b) v rt' := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hw := exprEvals_word ctx rt k
  have hg0 : Expr.orderFuel (Expr.word k) < g := by simp [Expr.orderFuel] at hf ⊢; omega
  by_cases h0 : k = 0
  · subst h0
    have hg : Expr.orderFuel b < g := by simp [Expr.orderFuel] at hf; omega
    simp only [ite_true] at hc
    simp [hw g hg0, hc g hg, normWord_of_lt hk, expectWord_of_lt hk, wordTruthy_of_lt hk,
      solidcore_simps]
  · have hg : Expr.orderFuel a < g := by simp [Expr.orderFuel] at hf; omega
    simp only [if_neg h0] at hc
    simp [hw g hg0, hc g hg, normWord_of_lt hk, expectWord_of_lt hk, wordTruthy_of_lt hk, h0,
      solidcore_simps]

theorem exprReverts_ternary_word {ctx : Context} {rt : Runtime} {k : Nat} {a b : CExpr}
    {rd : RevertData} (hk : k < 2 ^ 256) (hc : ExprReverts ctx rt (if k = 0 then b else a) rd) :
    ExprReverts ctx rt (Expr.ternary (Expr.word k) a b) rd := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel]
  have hw := exprEvals_word ctx rt k
  have hg0 : Expr.orderFuel (Expr.word k) < g := by simp [Expr.orderFuel] at hf ⊢; omega
  by_cases h0 : k = 0
  · subst h0
    have hg : Expr.orderFuel b < g := by simp [Expr.orderFuel] at hf; omega
    simp only [ite_true] at hc
    simp [hw g hg0, hc g hg, normWord_of_lt hk, expectWord_of_lt hk, wordTruthy_of_lt hk,
      solidcore_simps]
  · have hg : Expr.orderFuel a < g := by simp [Expr.orderFuel] at hf; omega
    simp only [if_neg h0] at hc
    simp [hw g hg0, hc g hg, normWord_of_lt hk, expectWord_of_lt hk, wordTruthy_of_lt hk, h0,
      solidcore_simps]

/-- **`k ? a : b`** with a constant condition (a folded constant): the taken branch. -/
theorem exprOK_ternaryConst {pre : List MStmt} {e : MExpr} {k : Nat} {a b : CExpr} {bits : Nat}
    {nr : Bool} (hk : k < 2 ^ 256) (h : ExprOK X S pre e (if k = 0 then b else a) bits nr) :
    ExprOK X S pre e (.ternary (.word k) a b) bits nr := by
  intro d0 d rt hR
  rcases h d0 d rt hR with ⟨d', hx, hR', v, hv, hvb, hce⟩ | ⟨hnr, bytes, rd, hx, hrev, hrel⟩
  · exact Or.inl ⟨d', hx, hR', v, hv, hvb, exprEvals_ternary_word hk hce⟩
  · exact Or.inr ⟨hnr, bytes, rd, hx, exprReverts_ternary_word hk hrev, hrel⟩

/-! ## Immutables -/

theorem exprEvals_immutable {ctx : Context} {rt : Runtime} {n : String} {f : ImmutableField}
    {v v' : Value} (hf : ctx.immutableField? n = some f) (hl : rt.state.immutable? n = some v)
    (hc : f.ty.coerceValue? v = some v') : ExprEvals ctx rt (Expr.immutable n) v' rt := by
  intro g hg
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by simp [Expr.orderFuel] at hg; omega⟩
  rw [Expr.evalFuel]
  simp [Runtime.loadImmutableField, hf, hl, hc, solidcore_simps]

/-- **An immutable** the function declares it reads: SolidCore's entry value is the model's. -/
theorem exprOK_immutable {n : String} {b : Nat} (hn : (n, b) ∈ X.imms) :
    ExprOK X S [] (.immutable n) (.immutable n) b true := by
  intro d0 d rt hR
  obtain ⟨f, hf, hc, hl, hb⟩ := hR.imm.2 _ hn
  have hv : (d.immutable n).val = (d0.immutable n).val := hR.env.imm n
  refine Or.inl ⟨d, by rw [execStmtList_nil], hR, (d0.immutable n).val, ?_, hb,
    exprEvals_immutable hf ?_ hc⟩
  · show some (d.immutable n).val = _; rw [hv]
  · simp only [State.immutable?, hR.imm.1]; exact hl

end VeritySolidCore.Direct
