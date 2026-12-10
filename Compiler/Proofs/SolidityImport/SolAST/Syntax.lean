import Compiler.Proofs.SolidityImport.Solcore.Primitives
import Verity.Core.Model.Types
import Verity.Core.Model.Denote
import Verity.Core.Model.ProofStatus

set_option autoImplicit false

namespace Compiler.Proofs.SolidityImport.SolAST

open Compiler.CompilationModel (PackedBits ErrorDef)
open Compiler.CompilationModel.Denote (signedWordCanonical)
open Compiler.Proofs.SolidityImport.Solcore.Core (Word wordModulus wordModulus_pos)

/-!
# Stage 1 Certified Solidity AST (`SolAST`) Syntax & Types

Defines the typed AST (`SolType`, `SolExpr`, `SolStmt`, `SolModifier`,
`SolFunction`, `SolContract`) representing `solc 0.8.35` contracts after AST
desugaring, with explicit `AssumedTag` boundaries and word-level value
canonicalization (`SolType.inRange` and `SolType.clean`) aligned with
`Compiler.CompilationModel.Denote.decodeSupportedParamWord`.
-/

/-! ## 1. Solidity Types and Word Canonicalization -/

inductive SolType where
  | uintN (bits : Nat)
  | intN (bits : Nat)
  | address
  | bool
  | bytesN (n : Nat)
  | enumTy (maxVal : Nat)
  | udvt (name : String) (underlying : SolType)
  | storagePtr (structName : String)
  | opaqueDynamic (solcTypeString : String)
  deriving Repr, BEq, DecidableEq

namespace SolType

/-- Unwrap any user-defined value type (`udvt`) wrappers to the underlying type. -/
def base : SolType → SolType
  | .udvt _ u => u.base
  | ty => ty

/-- Nominal bit width of a `SolType` in Solidity's storage/word model. -/
def bitWidth : SolType → Nat
  | .uintN bits => bits
  | .intN bits => bits
  | .address => 160
  | .bool => 8
  | .bytesN n => 8 * n
  | .enumTy maxVal => if maxVal < 256 then 8 else 16
  | .udvt _ u => u.bitWidth
  | .storagePtr _ => 256
  | .opaqueDynamic _ => 256

/-- True iff the underlying scalar type is two's-complement signed (`intN`). -/
def isSigned : SolType → Bool
  | .intN _ => true
  | .udvt _ u => u.isSigned
  | _ => false

/-- True iff the type belongs to the core single-word value fragment. -/
def isValueCore : SolType → Bool
  | .uintN _ | .intN _ | .address | .bool | .bytesN _ | .enumTy _ => true
  | .udvt _ u => u.isValueCore
  | .storagePtr _ | .opaqueDynamic _ => false

/-- Canonical ABI/value validity predicate on 256-bit words (`Solidity 0.8.35`).
    Aligned with `Compiler.CompilationModel.Denote.decodeSupportedParamWord` and
    `errorScalarValueValid`. -/
def inRange : SolType → Word → Bool
  | .uintN bits, w => decide (0 < bits ∧ bits ≤ 256 ∧ w.val < 2 ^ bits)
  | .intN bits, w => signedWordCanonical bits w.val
  | .address, w => decide (w.val < 2 ^ 160)
  | .bool, w => decide (w.val ≤ 1)
  | .bytesN n, w => decide (0 < n ∧ n ≤ 32) && (w.val % 2 ^ (8 * (32 - n)) == 0)
  | .enumTy maxVal, w => decide (w.val ≤ maxVal)
  | .udvt _ u, w => u.inRange w
  | .storagePtr _, _ => true
  | .opaqueDynamic _, _ => true

/-- Canonical word cleanup (masking / sign-extension) for a `SolType`.
    Aligned with `Solidity 0.8.35` Yul `cleanup_t_*` helpers and
    `Compiler.CompilationModel.Denote.customErrorArgWord`. -/
def clean : SolType → Word → Word
  | .uintN bits, w =>
      if 256 ≤ bits then w else w.bitAnd (Word.ofNatModulo (2 ^ bits - 1))
  | .intN bits, w =>
      if 0 < bits ∧ bits < 256 then
        Word.signExtend (Word.ofNatModulo (bits / 8 - 1)) w
      else
        w
  | .address, w => w.bitAnd (Word.ofNatModulo (2 ^ 160 - 1))
  | .bool, w => if w.val = 0 then Word.zero else Word.ofNatModulo 1
  | .bytesN n, w =>
      w.bitAnd (Word.ofNatModulo ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n))))
  | .enumTy _, w => w
  | .udvt _ u, w => u.clean w
  | .storagePtr _, w => w
  | .opaqueDynamic _, w => w

/-! ### Key `@[simp]` Lemmas for `SolType` -/

@[simp] theorem base_udvt (name : String) (u : SolType) :
    (SolType.udvt name u).base = u.base := rfl

@[simp] theorem base_idem (ty : SolType) :
    ty.base.base = ty.base := by
  induction ty with
  | udvt _ _ ih => exact ih
  | _ => rfl

@[simp] theorem isSigned_udvt (name : String) (u : SolType) :
    (SolType.udvt name u).isSigned = u.isSigned := rfl

@[simp] theorem isSigned_base (ty : SolType) :
    ty.base.isSigned = ty.isSigned := by
  induction ty with
  | udvt _ _ ih => exact ih
  | _ => rfl

@[simp] theorem isValueCore_udvt (name : String) (u : SolType) :
    (SolType.udvt name u).isValueCore = u.isValueCore := rfl

@[simp] theorem inRange_udvt (name : String) (u : SolType) (w : Word) :
    (SolType.udvt name u).inRange w = u.inRange w := rfl

@[simp] theorem clean_udvt (name : String) (u : SolType) (w : Word) :
    (SolType.udvt name u).clean w = u.clean w := rfl

@[simp] theorem inRange_storagePtr (s : String) (w : Word) :
    (SolType.storagePtr s).inRange w = true := rfl

@[simp] theorem clean_storagePtr (s : String) (w : Word) :
    (SolType.storagePtr s).clean w = w := rfl

@[simp] theorem inRange_opaqueDynamic (s : String) (w : Word) :
    (SolType.opaqueDynamic s).inRange w = true := rfl

@[simp] theorem clean_opaqueDynamic (s : String) (w : Word) :
    (SolType.opaqueDynamic s).clean w = w := rfl

@[simp] theorem clean_enumTy (maxVal : Nat) (w : Word) :
    (SolType.enumTy maxVal).clean w = w := rfl

@[simp] theorem inRange_uint256 (w : Word) :
    (SolType.uintN 256).inRange w = true := by
  have hw : w.val < 2 ^ 256 := w.isLt
  simp [inRange, hw]

@[simp] theorem clean_uint256 (w : Word) :
    (SolType.uintN 256).clean w = w := by
  simp [clean]

@[simp] theorem inRange_int256 (w : Word) :
    (SolType.intN 256).inRange w = true := by
  have hw : w.val < 2 ^ 256 := w.isLt
  unfold inRange signedWordCanonical
  by_cases hlt : w.val < 2 ^ 255
  · simp [hw, hlt]
  · have hge : 2 ^ 256 - 2 ^ (256 - 1) ≤ w.val := by omega
    simp [hw, hge]

@[simp] theorem clean_int256 (w : Word) :
    (SolType.intN 256).clean w = w := by
  simp [clean]

@[simp] theorem inRange_bytes32 (w : Word) :
    (SolType.bytesN 32).inRange w = true := by
  simp [inRange, Nat.mod_one]

@[simp] theorem clean_bytes32 (w : Word) :
    (SolType.bytesN 32).clean w = w := by
  have hw : w.val < 2 ^ 256 := w.isLt
  apply Fin.ext
  have hMask : ((2 ^ (8 * 32) - 1) * 2 ^ (8 * (32 - 32))) % wordModulus = 2 ^ 256 - 1 := by
    decide
  change (w.val &&& (((2 ^ (8 * 32) - 1) * 2 ^ (8 * (32 - 32))) % wordModulus)) % wordModulus = w.val
  rw [hMask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt w.isLt]

@[simp] theorem clean_zero (ty : SolType) :
    ty.clean Word.zero = Word.zero := by
  induction ty with
  | uintN bits =>
      unfold clean
      by_cases h : 256 ≤ bits
      · simp [h]
      · apply Fin.ext
        simp [h, Word.bitAnd, Word.zero]
  | intN bits =>
      unfold clean
      by_cases h : 0 < bits ∧ bits < 256
      · simp [h]
      · simp [h]
  | address =>
      apply Fin.ext
      simp [clean, Word.bitAnd, Word.zero]
  | bool =>
      simp [clean]
  | bytesN n =>
      apply Fin.ext
      simp [clean, Word.bitAnd, Word.zero]
  | enumTy _ => rfl
  | udvt _ _ ih => exact ih
  | storagePtr _ => rfl
  | opaqueDynamic _ => rfl

private theorem word_bitAnd_idem (w m : Word) :
    (w.bitAnd m).bitAnd m = w.bitAnd m := by
  apply Fin.ext
  simp [Word.bitAnd, Nat.and_assoc, Nat.and_self]

private theorem signExtend_mod_width (idx w : Word) (hSmall : idx.val < 32) :
    (Word.signExtend idx w).val % 2 ^ (8 * (idx.val + 1)) =
      w.val % 2 ^ (8 * (idx.val + 1)) := by
  let k := 8 * (idx.val + 1)
  have hkLe : k ≤ 256 := by dsimp [k]; omega
  have hPowLe : 2 ^ k ≤ wordModulus := Nat.pow_le_pow_right (by decide) hkLe
  have hLowLt : w.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hLowMod : w.val % 2 ^ k < wordModulus := Nat.lt_of_lt_of_le hLowLt hPowLe
  unfold Word.signExtend
  simp only [hSmall, ↓reduceIte]
  change (if w.val % 2 ^ k < 2 ^ (k - 1) then
      Word.ofNatModulo (w.val % 2 ^ k)
    else
      Word.ofNatModulo (wordModulus - 2 ^ k + w.val % 2 ^ k)).val % 2 ^ k = w.val % 2 ^ k
  by_cases hSign : w.val % 2 ^ k < 2 ^ (k - 1)
  · simp [hSign, Nat.mod_eq_of_lt hLowMod, Nat.mod_eq_of_lt hLowLt]
  · have hHighLt : wordModulus - 2 ^ k + w.val % 2 ^ k < wordModulus := by omega
    have hMul : wordModulus - 2 ^ k = (2 ^ (256 - k) - 1) * 2 ^ k := by
      unfold wordModulus
      rw [Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel hkLe, Nat.one_mul]
    simp only [hSign, ↓reduceIte, Word.val_ofNatModulo, Nat.mod_eq_of_lt hHighLt]
    rw [hMul, Nat.add_comm ((2 ^ (256 - k) - 1) * 2 ^ k),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLowLt]

private theorem signExtend_idem (idx w : Word) :
    Word.signExtend idx (Word.signExtend idx w) = Word.signExtend idx w := by
  by_cases hSmall : idx.val < 32
  · have hMod := signExtend_mod_width idx w hSmall
    generalize hy : Word.signExtend idx w = y at hMod ⊢
    unfold Word.signExtend at hy ⊢
    rw [if_pos hSmall] at hy ⊢
    dsimp only at hy ⊢
    rw [hMod, hy]
  · have hGe : 32 ≤ idx.val := Nat.le_of_not_lt hSmall
    simp [Word.signExtend_ge_32 _ _ hGe]

/-- Cleaning any word twice for the same `SolType` is idempotent. -/
@[simp] theorem clean_idem (ty : SolType) (w : Word) :
    ty.clean (ty.clean w) = ty.clean w := by
  induction ty with
  | uintN bits =>
      by_cases h : 256 ≤ bits <;> simp [clean, h, word_bitAnd_idem]
  | intN bits =>
      by_cases h : 0 < bits ∧ bits < 256 <;> simp [clean, h, signExtend_idem]
  | address =>
      simp [clean, word_bitAnd_idem]
  | bool =>
      by_cases hz : w.val = 0
      · simp [clean, hz]
      · have hMod : wordModulus ≠ 1 := by decide
        simp [clean, hz, hMod]
  | bytesN n =>
      simp [clean, word_bitAnd_idem]
  | enumTy _ => rfl
  | udvt _ _ ih => exact ih
  | storagePtr _ => rfl
  | opaqueDynamic _ => rfl

private theorem left_mask_testBit {m k : Nat} (hSum : m + k = 256) (i : Nat) :
    ((2 ^ m - 1) * 2 ^ k).testBit i = (decide (k ≤ i) && decide (i < 256)) := by
  have hPos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hEq : (2 ^ m - 1) * 2 ^ k = 2 ^ 256 - 2 ^ k := by
    rw [Nat.sub_mul, ← Nat.pow_add, hSum, Nat.one_mul]
  rw [hEq]
  have hkLe : k ≤ 256 := by omega
  have hPowLe : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hkLe
  have hPowKPos : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [show 2 ^ k = (2 ^ k - 1) + 1 from by omega,
      Nat.testBit_two_pow_sub_succ (by omega),
      Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < k <;> by_cases h2 : i < 256 <;> simp_all

/-- Any word already satisfying `ty.inRange w` is fixed by `ty.clean`. -/
theorem clean_eq_self_of_inRange {ty : SolType} {w : Word} (h : ty.inRange w = true) :
    ty.clean w = w := by
  induction ty with
  | uintN bits =>
      simp only [inRange, decide_eq_true_eq] at h
      rcases h with ⟨_, hLe, hLt⟩
      unfold clean
      by_cases hGe : 256 ≤ bits
      · simp [hGe]
      · simp only [hGe, ↓reduceIte]
        apply Fin.ext
        have hPowLe : 2 ^ bits ≤ wordModulus :=
          Nat.pow_le_pow_right (by decide) hLe
        have hMaskLt : 2 ^ bits - 1 < wordModulus := by
          have := Nat.two_pow_pos bits; omega
        change (w.val &&& ((2 ^ bits - 1) % wordModulus)) % wordModulus = w.val
        rw [Nat.mod_eq_of_lt hMaskLt, Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_eq_of_lt hLt, Nat.mod_eq_of_lt w.isLt]
  | intN bits =>
      unfold inRange signedWordCanonical at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨⟨hPos, hLe⟩, hMod8⟩, hValLt⟩, hCanon⟩
      unfold clean
      by_cases hSub256 : 0 < bits ∧ bits < 256
      · rw [if_pos hSub256]
        have hIdxLtMod : bits / 8 - 1 < wordModulus := by
          unfold wordModulus; omega
        have hIdx32 : (Word.ofNatModulo (bits / 8 - 1)).val < 32 := by
          rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hIdxLtMod]
          omega
        have hWidth : 8 * ((Word.ofNatModulo (bits / 8 - 1)).val + 1) = bits := by
          rw [Word.val_ofNatModulo, Nat.mod_eq_of_lt hIdxLtMod]
          omega
        unfold Word.signExtend
        rw [if_pos hIdx32]
        dsimp only
        rw [hWidth]
        rcases hCanon with hNonneg | hNeg
        · have hBitsPos : 2 ^ (bits - 1) < 2 ^ bits :=
            Nat.pow_lt_pow_right (by decide) (by omega)
          have hLowEq : w.val % 2 ^ bits = w.val :=
            Nat.mod_eq_of_lt (Nat.lt_trans hNonneg hBitsPos)
          have hCond : w.val % 2 ^ bits < 2 ^ (bits - 1) := by omega
          rw [if_pos hCond, hLowEq, Word.ofNatModulo_val]
        · let d := 2 ^ 256 - w.val
          have hdPos : 1 ≤ d := by dsimp [d]; omega
          have hdLe : d ≤ 2 ^ (bits - 1) := by dsimp [d]; omega
          have hTwoBits : 2 * 2 ^ (bits - 1) = 2 ^ bits := by
            have hSucc : (bits - 1).succ = bits := by omega
            rw [Nat.mul_comm, ← Nat.pow_succ, hSucc]
          have hPowLe : 2 ^ bits ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) hLe
          have hLowBound1 : 2 ^ (bits - 1) ≤ 2 ^ bits - d := by omega
          have hLowBound2 : 2 ^ bits - d < 2 ^ bits := by omega
          have hDecomp : w.val = (2 ^ bits - d) + (2 ^ (256 - bits) - 1) * 2 ^ bits := by
            have hPow256 : (2 ^ (256 - bits)) * 2 ^ bits = 2 ^ 256 := by
              rw [← Nat.pow_add, Nat.sub_add_cancel hLe]
            have hSubMul : (2 ^ (256 - bits) - 1) * 2 ^ bits = 2 ^ 256 - 2 ^ bits := by
              rw [Nat.sub_mul, hPow256, Nat.one_mul]
            rw [hSubMul]
            dsimp [d]
            omega
          have hLowEq : w.val % 2 ^ bits = 2 ^ bits - d := by
            rw [hDecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hLowBound2]
          have hNotLt : ¬ (w.val % 2 ^ bits < 2 ^ (bits - 1)) := by omega
          have hSumEq : wordModulus - 2 ^ bits + w.val % 2 ^ bits = w.val := by
            rw [hLowEq]
            unfold wordModulus
            dsimp [d]
            omega
          rw [if_neg hNotLt, hSumEq, Word.ofNatModulo_val]
      · simp [hSub256]
  | address =>
      simp only [inRange, decide_eq_true_eq] at h
      unfold clean
      apply Fin.ext
      have hMaskLt : 2 ^ 160 - 1 < wordModulus := by decide
      change (w.val &&& ((2 ^ 160 - 1) % wordModulus)) % wordModulus = w.val
      rw [Nat.mod_eq_of_lt hMaskLt, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt w.isLt]
  | bool =>
      simp only [inRange, decide_eq_true_eq] at h
      unfold clean
      by_cases hz : w.val = 0
      · apply Fin.ext; simp [hz]
      · have h1 : w.val = 1 := by omega
        rw [if_neg hz]
        apply Fin.ext
        have hMod1 : (Word.ofNatModulo 1).val = 1 := by decide
        rw [hMod1, h1]
  | bytesN n =>
      unfold inRange at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨_, _⟩, hModZero⟩
      unfold clean
      apply Fin.ext
      let m := 8 * n
      let k := 8 * (32 - n)
      have hSum : m + k = 256 := by dsimp [m, k]; omega
      let mask := (2 ^ m - 1) * 2 ^ k
      have hMaskEq : mask = 2 ^ 256 - 2 ^ k := by
        dsimp [mask]; rw [Nat.sub_mul, ← Nat.pow_add, hSum, Nat.one_mul]
      have hMaskLt : mask < wordModulus := by
        rw [hMaskEq]; unfold wordModulus
        have := Nat.two_pow_pos k; omega
      change (w.val &&& (mask % wordModulus)) % wordModulus = w.val
      rw [Nat.mod_eq_of_lt hMaskLt]
      have hAndEq : w.val &&& mask = w.val := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, left_mask_testBit hSum i]
        by_cases hik : i < k
        · have hNotLe : ¬ (k ≤ i) := Nat.not_le_of_lt hik
          have hBitZero : w.val.testBit i = false := by
            have htb := Nat.testBit_mod_two_pow w.val k i
            rw [hModZero, Nat.zero_testBit, decide_eq_true hik, Bool.true_and] at htb
            exact htb.symm
          simp [hNotLe, hBitZero]
        · have hLeK : k ≤ i := Nat.le_of_not_lt hik
          by_cases hi256 : i < 256
          · simp [hLeK, hi256]
          · have hwLtI : w.val < 2 ^ i :=
              Nat.lt_of_lt_of_le w.isLt
                (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi256))
            simp [hLeK, hi256, Nat.testBit_lt_two_pow hwLtI]
      rw [hAndEq, Nat.mod_eq_of_lt w.isLt]
  | enumTy _ => rfl
  | udvt _ _ ih => exact ih h
  | storagePtr _ => rfl
  | opaqueDynamic _ => rfl

@[simp] theorem inRange_clean_address (w : Word) :
    SolType.address.inRange (SolType.address.clean w) = true := by
  unfold inRange clean
  have hMaskLt : 2 ^ 160 - 1 < wordModulus := by decide
  have hAndLt : w.val &&& (2 ^ 160 - 1) < 2 ^ 160 := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos 160)
  have hAndMod : w.val &&& (2 ^ 160 - 1) < wordModulus :=
    Nat.lt_trans hAndLt (by decide)
  change decide (((w.val &&& ((2 ^ 160 - 1) % wordModulus)) % wordModulus) < 2 ^ 160) = true
  rw [Nat.mod_eq_of_lt hMaskLt, Nat.mod_eq_of_lt hAndMod]
  exact decide_eq_true hAndLt

@[simp] theorem inRange_clean_bool (w : Word) :
    SolType.bool.inRange (SolType.bool.clean w) = true := by
  unfold inRange clean
  by_cases hz : w.val = 0
  · simp [hz]
  · rw [if_neg hz]
    decide

theorem inRange_clean_uintN {bits : Nat} (h0 : 0 < bits) (h256 : bits ≤ 256) (w : Word) :
    (SolType.uintN bits).inRange ((SolType.uintN bits).clean w) = true := by
  unfold inRange clean
  by_cases hGe : 256 ≤ bits
  · have hEq : bits = 256 := by omega
    subst hEq
    have hw : w.val < 2 ^ 256 := w.isLt
    simp [hw]
  · simp only [hGe, ↓reduceIte, decide_eq_true_eq]
    refine ⟨h0, h256, ?_⟩
    have hPowLe : 2 ^ bits ≤ wordModulus := Nat.pow_le_pow_right (by decide) h256
    have hMaskLt : 2 ^ bits - 1 < wordModulus := by
      have := Nat.two_pow_pos bits; omega
    have hAndLt : w.val &&& (2 ^ bits - 1) < 2 ^ bits := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos bits)
    have hAndMod : w.val &&& (2 ^ bits - 1) < wordModulus :=
      Nat.lt_of_lt_of_le hAndLt hPowLe
    change ((w.val &&& ((2 ^ bits - 1) % wordModulus)) % wordModulus) < 2 ^ bits
    rw [Nat.mod_eq_of_lt hMaskLt, Nat.mod_eq_of_lt hAndMod]
    exact hAndLt

end SolType

/-! ## 2. Struct Layouts, Environment Variables, Operators, and Assumed Tags -/

structure SolMemberLayout where
  memberName : String
  ty : SolType
  wordOffset : Nat
  packed : Option PackedBits := none
  deriving Repr, BEq, DecidableEq

structure SolStructLayout where
  structName : String
  members : List SolMemberLayout
  deriving Repr, BEq, DecidableEq

namespace SolStructLayout

def findMember? (s : SolStructLayout) (name : String) : Option SolMemberLayout :=
  s.members.find? (·.memberName == name)

end SolStructLayout

inductive SolEnvVar where
  | msgSender
  | msgValue
  | thisAddress
  | txOrigin
  | blockTimestamp
  | blockNumber
  | chainId
  | baseFee
  | gasPrice
  | selfBalance
  deriving Repr, BEq, DecidableEq

inductive SolBinOp where
  | add
  | sub
  | mul
  | div
  | mod
  | exp
  | bitAnd
  | bitOr
  | bitXor
  | shl
  | shr
  | eq
  | neq
  | lt
  | le
  | gt
  | ge
  | logAnd
  | logOr
  deriving Repr, BEq, DecidableEq

inductive SolUnOp where
  | neg
  | bitNot
  | logNot
  deriving Repr, BEq, DecidableEq

/-- Why a leaf is assumed rather than given a `SolAST` meaning. -/
inductive AssumedCategory where
  /-- An inline-assembly block. -/
  | inlineAssembly
  /-- A message call: external call, `this.f()`, or a public/external library
      function (`DELEGATECALL`). -/
  | externalCall
  /-- Dynamic ABI data: bytes, strings, dynamic arrays, hashing, `new`. -/
  | dynamicAbi
  /-- A loop or loop control statement. -/
  | loop
  /-- An internal call whose callee is not statically resolved to a reified body:
      a call through a function-type value, or a library/free function with
      modifiers. -/
  | unresolvedInternalCall
  deriving Repr, BEq, DecidableEq

structure AssumedTag where
  id : String
  category : AssumedCategory
  solcNodeId : Nat
  status : Compiler.ProofStatus := .assumed
  deriving Repr, BEq, DecidableEq

/-- Static ABI shape of a high-level external call `I(target).f(args)` (solc's
    `functionSelector`, the parameter and return types of `f`, and whether `f` is `view`/`pure`,
    which solc compiles to `STATICCALL`). Only single-word value types are in scope. -/
structure ExtCallSpec where
  selector : Nat
  argTys : List SolType
  retTys : List SolType
  isStatic : Bool
  deriving Repr, BEq, DecidableEq

namespace ExtCallSpec

/-- solc ≥ 0.8.10 checks `extcodesize(target) ≠ 0` before a high-level call only when the
    callee returns nothing (with return data expected, empty return data fails decoding).
    Measured: `test/SolAstExternalCalls.t.sol`, `testNoCode`. -/
def checksCode (spec : ExtCallSpec) : Bool := spec.retTys.isEmpty

end ExtCallSpec

/-! ## 3. Expressions (`SolExpr`) and Statements (`SolStmt`) -/

/-- Expression AST of `SolAST` (plain inductive, no mutual recursion with `SolStmt`).
    In `binOp op ty checked lhs rhs`, `ty` records the common operand/arithmetic
    `SolType` (determining bit width and signedness for arithmetic, shifts, and
    relational comparisons). -/
inductive SolExpr where
  | lit (val : Word) (ty : SolType)
  | var (name : String) (ty : SolType)
  | immutable (name : String) (ty : SolType)
  | env (v : SolEnvVar)
  | erc7201Root (slotConst : Word) (structName : String)
  | topSlot (slotConst : Word) (ty : SolType)
  | mapIndex (baseSlot : SolExpr) (key : SolExpr) (keyTy valTy : SolType)
  | structFieldSlot (baseSlot : SolExpr) (wordOffset : Nat) (ty : SolType)
  | storageRead (slotExpr : SolExpr) (packed : Option PackedBits) (ty : SolType)
  | unOp (op : SolUnOp) (ty : SolType) (checked : Bool) (arg : SolExpr)
  | binOp (op : SolBinOp) (ty : SolType) (checked : Bool) (lhs rhs : SolExpr)
  | cast (fromTy toTy : SolType) (arg : SolExpr)
  | cond (c t f : SolExpr)
  | internalCall (callee : String) (args : List SolExpr) (retTys : List SolType)
  | assumedExpr (tag : AssumedTag) (args : List SolExpr) (retTys : List SolType)
  deriving Repr, BEq

/-- Statement AST of `SolAST` (plain inductive). -/
inductive SolStmt where
  | skip
  | block (stmts : List SolStmt)
  | uncheckedBlock (stmts : List SolStmt)
  | declLocal (name : String) (ty : SolType) (init : Option SolExpr)
  | assignLocal (name : String) (ty : SolType) (rhs : SolExpr)
  | assignTuple (names : List (Option String)) (rhs : SolExpr)
  | storageWrite (slotExpr : SolExpr) (packed : Option PackedBits) (ty : SolType) (rhs : SolExpr)
  | ifStmt (cond : SolExpr) (thenBr elseBr : List SolStmt)
  | reqString (cond : SolExpr) (msg : String)
  /-- `require(cond)` without a message, and `revert()` (`cond` false): revert with empty data. -/
  | reqEmpty (cond : SolExpr)
  | reqError (cond : SolExpr) (errName : String) (args : List SolExpr)
  | revertError (errName : String) (args : List SolExpr)
  | assertStmt (cond : SolExpr)
  | emitEvent (eventName : String) (args : List SolExpr)
  | exprStmt (e : SolExpr)
  | returnStmts (vals : List SolExpr)
  | placeholder
  | assumedStmt (tag : AssumedTag) (args : List SolExpr) (outLocals : List String)
  /-- `outs = I(target).f(args)` for a high-level external call (statement form: the reifier
      binds the call's results to fresh locals `outs`). Its meaning comes from the explicit
      environment `AssumedSemantics.ext` (`evalExtCall`). -/
  | extCall (outs : List String) (spec : ExtCallSpec) (target : SolExpr) (args : List SolExpr)
  deriving Repr, BEq

/-! ## 4. Functions, Modifiers, and Contracts -/

inductive SolVisibility where
  | external_
  | public_
  | internal_
  | private_
  deriving Repr, BEq, DecidableEq

/-- Typed parameter or return declaration (`name = ""` for unnamed parameters/returns). -/
structure SolParam where
  name : String
  ty : SolType
  deriving Repr, BEq, DecidableEq

/-- Invocation of a modifier attached to a `SolFunction`. -/
structure SolModifierCall where
  modName : String
  args : List SolExpr := []
  deriving Repr, BEq

structure SolModifier where
  name : String
  params : List SolParam := []
  body : List SolStmt := []
  deriving Repr, BEq

structure SolFunction where
  name : String
  selector : Option Nat := none
  visibility : SolVisibility := .public_
  isPayable : Bool := false
  isView : Bool := false
  isPure : Bool := false
  params : List SolParam := []
  returns : List SolParam := []
  modifiers : List SolModifierCall := []
  body : List SolStmt := []
  deriving Repr, BEq

structure SolContract where
  name : String
  solcVersion : String := "0.8.35"
  structs : List SolStructLayout := []
  errors : List ErrorDef := []
  immutables : List SolParam := []
  modifiers : List SolModifier := []
  functions : List SolFunction := []
  deriving Repr

namespace SolContract

def findFn? (c : SolContract) (name : String) : Option SolFunction :=
  c.functions.find? (·.name == name)

def findMod? (c : SolContract) (name : String) : Option SolModifier :=
  c.modifiers.find? (·.name == name)

def findStruct? (c : SolContract) (name : String) : Option SolStructLayout :=
  c.structs.find? (·.structName == name)

end SolContract

export SolContract (findFn? findMod? findStruct?)

end Compiler.Proofs.SolidityImport.SolAST
