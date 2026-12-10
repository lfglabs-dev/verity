import VeritySolidCore.Direct.CoreCalls

/-!
# SolidCore facts about unsigned operators on in-range words

`==`, `!=`, `<=`, `>=` and checked `-` (with its `Panic(0x11)` on underflow).
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

theorem wordEq_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : wordEq a b = (a == b) := by
  simp [wordEq, norm_of_lt ha, norm_of_lt hb]

theorem wordTruthy_one : wordTruthy 1 = true := rfl
theorem wordTruthy_zero : wordTruthy 0 = false := rfl

theorem binaryApply_eq_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.eq (Value.word a) (Value.word b) =
      .ok (Value.word (if a = b then 1 else 0)) := by
  simp only [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
  simp [BinaryOp.applyWord, wordEq_eq ha hb]
  by_cases h : a = b <;> simp [h, boolWord]

theorem binaryApply_ne_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.ne (Value.word a) (Value.word b) =
      .ok (Value.word (if a = b then 0 else 1)) := by
  simp only [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
  simp [BinaryOp.applyWord, wordEq_eq ha hb]
  by_cases h : a = b <;> simp [h, boolWord]

theorem binaryApply_ge_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.ge (Value.word a) (Value.word b) =
      .ok (Value.word (if b ≤ a then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, ltWord_eq ha hb, solidcore_simps]
  by_cases h : a < b
  · simp [h, wordTruthy_one, boolWord]
  · simp [h, wordTruthy_zero, boolWord]

theorem binaryApply_le_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.le (Value.word a) (Value.word b) =
      .ok (Value.word (if a ≤ b then 1 else 0)) := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, gtWord_eq ha hb, solidcore_simps]
  by_cases h : b < a
  · simp [h, wordTruthy_one, boolWord]
  · simp [h, wordTruthy_zero, boolWord]

theorem subWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b ≤ a) :
    SolidCore.Solidity.Shared.subWord a b = a - b := by
  have hb' : b < 2 ^ 256 := by omega
  simp only [SolidCore.Solidity.Shared.subWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord,
    SolidCore.Solidity.Shared.norm, wordModulus_eq, EvmYul.UInt256.sub, EvmYul.UInt256.ofNat,
    EvmYul.UInt256.toNat, EvmYul.UInt256.size, Id.run, Fin.ofNat, Fin.sub_def,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb']
  have : 2 ^ 256 - b + a = (a - b) + 2 ^ 256 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb', Nat.mod_mod, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem binaryApply_sub_word {checked : Bool} {a b : Nat} (ha : a < 2 ^ 256) (hb : b ≤ a) :
    BinaryOp.apply checked BinaryOp.sub (Value.word a) (Value.word b) =
      .ok (Value.word (a - b)) := by
  have hb' : b < 2 ^ 256 := by omega
  have hn : ¬ a < b := by omega
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedSub, norm_of_lt ha,
    norm_of_lt hb', hn, subWord_eq ha hb, solidcore_simps]

theorem binaryApply_sub_word_underflow {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (hab : a < b) :
    BinaryOp.apply true BinaryOp.sub (Value.word a) (Value.word b) = .error RevertData.overflow := by
  simp [BinaryOp.apply, Value.forceAbiLazy, BinaryOp.applyWord, checkedSub, norm_of_lt ha,
    norm_of_lt hb, hab, solidcore_simps]

end VeritySolidCore.Core
