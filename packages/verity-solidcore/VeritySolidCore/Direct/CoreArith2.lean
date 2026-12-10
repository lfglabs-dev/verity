import VeritySolidCore.Direct.CoreArith

/-!
# SolidCore facts: wrapping and checked `* / %`, shifts, exponentiation

`BinaryOp.apply` on words for the operators of the arithmetic family, in both checked and
unchecked mode: the wrapped result (unchecked `+ - * **`), the `Panic(0x11)` of checked `*`
and `**` on overflow, the `Panic(0x12)` of `/` and `%` by zero, the EVM shifts. SolidCore
computes `**` by squaring (`natPowMod`, `natPowCapped`); `natPowMod_eq` / `natPowCapped_eq`
prove them equal to `b ^ e mod m` and `min (b ^ e) cap`.
-/

namespace VeritySolidCore.Core

open SolidCore.Solidity.Source

set_option autoImplicit false

theorem lt_w {n : Nat} (h : n < 2 ^ 256) : n < EvmYul.UInt256.size := h

theorem ofNat_toNat {n : Nat} (h : n < 2 ^ 256) : (EvmYul.UInt256.ofNat n).toBitVec.toNat = n := by
  simp only [EvmYul.UInt256.ofNat, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- `mulWord` is multiplication modulo `2 ^ 256`. -/
theorem mulWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.mulWord a b = a * b % 2 ^ 256 := by
  simp only [SolidCore.Solidity.Shared.mulWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, norm_of_lt ha,
    norm_of_lt hb, EvmYul.UInt256.mul, EvmYul.UInt256.toNat, BitVec.toNat_mul, ofNat_toNat ha,
    ofNat_toNat hb]
  exact norm_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- `subWord` wraps. -/
theorem subWord_wrap {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.subWord a b = (2 ^ 256 - b + a) % 2 ^ 256 := by
  simp only [SolidCore.Solidity.Shared.subWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, norm_of_lt ha,
    norm_of_lt hb, EvmYul.UInt256.sub, EvmYul.UInt256.toNat, BitVec.toNat_sub, ofNat_toNat ha,
    ofNat_toNat hb]
  exact norm_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem divWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    SolidCore.Solidity.Shared.divWord a b = a / b := by
  have hd : a / b < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  simp only [SolidCore.Solidity.Shared.divWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, norm_of_lt ha,
    norm_of_lt hb, EvmYul.UInt256.div, EvmYul.UInt256.toNat, BitVec.toNat_udiv, ofNat_toNat ha,
    ofNat_toNat hb]
  exact norm_of_lt hd

theorem modWord_eq {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h0 : b ≠ 0) :
    SolidCore.Solidity.Shared.modWord a b = a % b := by
  have hd : a % b < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha
  have hv : (EvmYul.UInt256.ofNat b).val ≠ 0 := by
    intro h; apply h0
    have := congrArg Fin.val h
    simpa [EvmYul.UInt256.ofNat, Nat.mod_eq_of_lt hb] using this
  simp only [SolidCore.Solidity.Shared.modWord, SolidCore.Solidity.Shared.liftEvmBinary,
    SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, norm_of_lt ha,
    norm_of_lt hb, EvmYul.UInt256.mod, beq_iff_eq, hv, if_false, EvmYul.UInt256.toNat,
    BitVec.toNat_umod, ofNat_toNat ha, ofNat_toNat hb]
  exact norm_of_lt hd

theorem ofNat_val_val {s : Nat} (hs : s < 2 ^ 256) : (EvmYul.UInt256.ofNat s).val.val = s := by
  have := ofNat_toNat hs
  simpa [EvmYul.UInt256.toNat] using this

theorem ofNat_ge_256 {s : Nat} (hs : s < 2 ^ 256) :
    (EvmYul.UInt256.ofNat s).val ≥ 256 ↔ 256 ≤ s := by
  show (256 : Fin EvmYul.UInt256.size).val ≤ (EvmYul.UInt256.ofNat s).val.val ↔ _
  rw [ofNat_val_val hs]; rfl

/-- The EVM `SHL`: `value << shift` modulo `2 ^ 256` (zero from 256 on). -/
theorem shlWord_eq {s v : Nat} (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    SolidCore.Solidity.Shared.shlWord s v = v * 2 ^ s % 2 ^ 256 := by
  simp only [SolidCore.Solidity.Shared.shlWord, SolidCore.Solidity.Shared.ofEvmWord,
    SolidCore.Solidity.Shared.toEvmWord, norm_of_lt hs, norm_of_lt hv,
    EvmYul.UInt256.shiftLeft]
  split
  · rename_i h
    have h' : 256 ≤ s := (ofNat_ge_256 hs).mp h
    have hd : 2 ^ 256 ∣ v * 2 ^ s := Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 h') _
    rw [Nat.mod_eq_zero_of_dvd hd]; rfl
  · show SolidCore.Solidity.Shared.norm
      ((EvmYul.UInt256.ofNat v).val <<< (EvmYul.UInt256.ofNat s).val).val = _
    show SolidCore.Solidity.Shared.norm (_ % _) = _
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]
    exact norm_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 256))

/-- The EVM `SHR`: `value >> shift` (zero from 256 on). -/
theorem shrWord_eq {s v : Nat} (hs : s < 2 ^ 256) (hv : v < 2 ^ 256) :
    SolidCore.Solidity.Shared.shrWord s v = v / 2 ^ s := by
  simp only [SolidCore.Solidity.Shared.shrWord, SolidCore.Solidity.Shared.ofEvmWord,
    SolidCore.Solidity.Shared.toEvmWord, norm_of_lt hs, norm_of_lt hv,
    EvmYul.UInt256.shiftRight]
  split
  · rename_i h
    have h' : 256 ≤ s := (ofNat_ge_256 hs).mp h
    have : v < 2 ^ s := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) h')
    rw [Nat.div_eq_of_lt this]; rfl
  · show SolidCore.Solidity.Shared.norm
      ((EvmYul.UInt256.ofNat v).val >>> (EvmYul.UInt256.ofNat s).val).val = _
    show SolidCore.Solidity.Shared.norm (_ % _) = _
    rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
    have hd : v / 2 ^ s < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
    rw [Nat.mod_eq_of_lt hd]; exact norm_of_lt hd

/-! ## Exponentiation by squaring -/

theorem expBySq_mod {m : Nat} (hm : 0 < m) :
    ∀ (fuel acc b e : Nat), e < 2 ^ fuel → acc < m →
      expBySquaring (fun x y => x * y % m) fuel acc b e = acc * b ^ e % m
  | 0, acc, b, e, he, ha => by
      have : e = 0 := by simpa using he
      subst this; simp [expBySquaring, Nat.mod_eq_of_lt ha]
  | fuel + 1, acc, b, e, he, ha => by
      unfold expBySquaring
      by_cases h0 : e = 0
      · subst h0; simp [Nat.mod_eq_of_lt ha]
      simp only [h0, if_false]
      have he' : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      have hacc : (if e % 2 = 1 then acc * b % m else acc) < m := by
        split
        · exact Nat.mod_lt _ hm
        · exact ha
      rw [expBySq_mod hm fuel _ _ _ he' hacc]
      exact expBySq_step hm acc b e
where
  expBySq_step {m : Nat} (hm : 0 < m) (acc b e : Nat) :
      (if e % 2 = 1 then acc * b % m else acc) *
          (if e / 2 = 0 then b else b * b % m) ^ (e / 2) % m = acc * b ^ e % m := by
    have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    have hpow : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      conv_lhs => rw [hsplit]
      rw [Nat.pow_add, Nat.pow_mul, sq]
    have hk : ∀ x : Nat, (if e / 2 = 0 then b else b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := by
      intro _
      by_cases hz : e / 2 = 0
      · rw [if_pos hz, hz]; rfl
      · rw [if_neg hz]; exact (Nat.mod_modEq _ _).pow _
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [if_neg (by omega), hpow, h, pow_zero, Nat.mul_one]
      exact (Nat.ModEq.refl acc).mul (hk 0)
    · rw [if_pos h, hpow, h, pow_one]
      have := ((Nat.mod_modEq (acc * b) m).mul (hk 0))
      rw [show acc * ((b * b) ^ (e / 2) * b) = acc * b * (b * b) ^ (e / 2) by ring]
      exact this

/-- `natPowMod` is `b ^ e mod m` for word exponents. -/
theorem fuel_ok {e : Nat} (he : e < 2 ^ 256) : e < 2 ^ expFuel :=
  Nat.lt_of_lt_of_le he (Nat.pow_le_pow_right (by decide) (by decide))

theorem natPowMod_eq {b e m : Nat} (hm : 1 < m) (he : e < 2 ^ 256) :
    natPowMod b e m = b ^ e % m := by
  unfold natPowMod
  rw [expBySq_mod (by omega) expFuel _ _ _ (fuel_ok he) (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt hm,
    Nat.one_mul, ← Nat.pow_mod]

theorem min_pow_cap (x y c k : Nat) : min (x * min y c ^ k) c = min (x * y ^ k) c := by
  by_cases hy : y ≤ c
  · rw [Nat.min_eq_left hy]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rw [Nat.min_eq_right (show c ≤ y by omega)]
  have h1 : c ≤ x * c ^ k := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · rw [hc]; exact Nat.zero_le _
    · calc c = 1 * c ^ 1 := by simp
        _ ≤ x * c ^ k := Nat.mul_le_mul hx (Nat.pow_le_pow_right hc hk)
  have h2 : c ≤ x * y ^ k := Nat.le_trans h1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.min_eq_right h1, Nat.min_eq_right h2]

theorem min_min_mul (x c y : Nat) : min (min x c * y) c = min (x * y) c := by
  by_cases hx : x ≤ c
  · rw [Nat.min_eq_left hx]
  rw [Nat.min_eq_right (show c ≤ x by omega)]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  rw [Nat.min_eq_right (Nat.le_mul_of_pos_right _ hy),
    Nat.min_eq_right (Nat.le_trans (by omega : c ≤ x) (Nat.le_mul_of_pos_right _ hy))]

theorem min_sq_cap (x b c k : Nat) :
    min (x * (if k = 0 then b else min (b * b) c) ^ k) c = min (x * (b * b) ^ k) c := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]; exact min_pow_cap x (b * b) c k

theorem expBySq_cap {c : Nat} :
    ∀ (fuel acc b e : Nat), e < 2 ^ fuel → acc ≤ c →
      expBySquaring (fun x y => min (x * y) c) fuel acc b e = min (acc * b ^ e) c
  | 0, acc, b, e, he, ha => by
      have : e = 0 := by simpa using he
      subst this; simp [expBySquaring, Nat.min_eq_left ha]
  | fuel + 1, acc, b, e, he, ha => by
      unfold expBySquaring
      by_cases h0 : e = 0
      · subst h0; simp [Nat.min_eq_left ha]
      simp only [h0, if_false]
      have he' : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at he; omega
      have hacc : (if e % 2 = 1 then min (acc * b) c else acc) ≤ c := by
        split
        · exact Nat.min_le_right _ _
        · exact ha
      rw [expBySq_cap fuel _ _ _ he' hacc]
      exact capStep acc b e ha
where
  capStep {c : Nat} (acc b e : Nat) (ha : acc ≤ c) :
      min ((if e % 2 = 1 then min (acc * b) c else acc) *
          (if e / 2 = 0 then b else min (b * b) c) ^ (e / 2)) c = min (acc * b ^ e) c := by
    have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    have hpow : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      conv_lhs => rw [hsplit]
      rw [Nat.pow_add, Nat.pow_mul, sq]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [if_neg (by omega), min_sq_cap, hpow, h, pow_zero, Nat.mul_one]
    · rw [if_pos h, min_min_mul, min_sq_cap, hpow, h, pow_one, Nat.mul_assoc,
        Nat.mul_comm b]

/-- `natPowCapped` is `min (b ^ e) cap` for word exponents. -/
theorem natPowCapped_eq {b e c : Nat} (hc : 1 ≤ c) (he : e < 2 ^ 256) :
    natPowCapped b e c = min (b ^ e) c := by
  unfold natPowCapped
  rw [expBySq_cap expFuel _ _ _ (fuel_ok he) hc, Nat.one_mul]

/-! ## `BinaryOp.apply` on words -/

theorem wmS : SolidCore.Solidity.Source.wordModulus = 2 ^ 256 := wordModulus_eq

theorem one_lt_wmS : (1 : Nat) < SolidCore.Solidity.Source.wordModulus := by
  rw [wmS]; exact Nat.one_lt_two_pow (by decide)

/-- The arithmetic operators of this family act on words through `applyWord`. -/
def ArithOp : BinaryOp → Prop
  | .sub | .mul | .div | .mod | .exp | .shl | .shr => True
  | _ => False

theorem apply_word_eq {c : Bool} (op : BinaryOp) (hop : ArithOp op) (a b : Nat) :
    BinaryOp.apply c op (Value.word a) (Value.word b) =
      (BinaryOp.applyWord c op a b).map Value.word := by
  cases op <;> simp only [ArithOp] at hop <;>
    (simp [BinaryOp.apply, Value.forceAbiLazy, solidcore_simps]
     cases BinaryOp.applyWord _ _ a b <;> rfl)

section
variable {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
include ha hb

theorem binaryApply_sub_wrap :
    BinaryOp.apply false BinaryOp.sub (Value.word a) (Value.word b) =
      .ok (Value.word ((2 ^ 256 - b + a) % 2 ^ 256)) := by
  rw [apply_word_eq BinaryOp.sub trivial]
  simp only [BinaryOp.applyWord, checkedSub, Bool.false_and, Bool.false_eq_true, if_false,
    subWord_wrap ha hb]; rfl

theorem binaryApply_mul_wrap :
    BinaryOp.apply false BinaryOp.mul (Value.word a) (Value.word b) =
      .ok (Value.word (a * b % 2 ^ 256)) := by
  rw [apply_word_eq BinaryOp.mul trivial]
  simp only [BinaryOp.applyWord, checkedMul, Bool.false_and, Bool.false_eq_true, if_false,
    mulWord_eq ha hb]; rfl

theorem binaryApply_mul_ok {checked : Bool} (hab : a * b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.mul (Value.word a) (Value.word b) =
      .ok (Value.word (a * b)) := by
  have hn : decide (wordModulus ≤ a * b) = false := by rw [wmS]; simp; omega
  rw [apply_word_eq BinaryOp.mul trivial]
  simp only [BinaryOp.applyWord, checkedMul, norm_of_lt ha, norm_of_lt hb, hn, Bool.and_false,
    Bool.false_eq_true, if_false, mulWord_eq ha hb, Nat.mod_eq_of_lt hab]; rfl

theorem binaryApply_mul_overflow (hab : 2 ^ 256 ≤ a * b) :
    BinaryOp.apply true BinaryOp.mul (Value.word a) (Value.word b) =
      .error RevertData.overflow := by
  have hn : decide (wordModulus ≤ a * b) = true := by rw [wmS]; simpa using hab
  rw [apply_word_eq BinaryOp.mul trivial]
  simp only [BinaryOp.applyWord, checkedMul, norm_of_lt ha, norm_of_lt hb, hn, Bool.and_self,
    if_true]; rfl

theorem binaryApply_div_ok {checked : Bool} (h0 : b ≠ 0) :
    BinaryOp.apply checked BinaryOp.div (Value.word a) (Value.word b) =
      .ok (Value.word (a / b)) := by
  rw [apply_word_eq BinaryOp.div trivial]
  simp only [BinaryOp.applyWord, checkedDiv, norm_of_lt hb, h0, if_false, divWord_eq ha hb]; rfl

theorem binaryApply_mod_ok {checked : Bool} (h0 : b ≠ 0) :
    BinaryOp.apply checked BinaryOp.mod (Value.word a) (Value.word b) =
      .ok (Value.word (a % b)) := by
  rw [apply_word_eq BinaryOp.mod trivial]
  simp only [BinaryOp.applyWord, checkedMod, norm_of_lt hb, h0, if_false, modWord_eq ha hb h0]
  rfl

theorem binaryApply_exp_wrap :
    BinaryOp.apply false BinaryOp.exp (Value.word a) (Value.word b) =
      .ok (Value.word (a ^ b % 2 ^ 256)) := by
  rw [apply_word_eq BinaryOp.exp trivial]
  simp only [BinaryOp.applyWord, checkedExp, norm_of_lt ha, norm_of_lt hb, Bool.false_and,
    Bool.false_eq_true, if_false]
  rw [natPowMod_eq one_lt_wmS hb, wmS, normWord_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 256))]; rfl

theorem binaryApply_exp_ok {checked : Bool} (hab : a ^ b < 2 ^ 256) :
    BinaryOp.apply checked BinaryOp.exp (Value.word a) (Value.word b) =
      .ok (Value.word (a ^ b)) := by
  have hn : decide (wordModulus ≤ natPowCapped a b wordModulus) = false := by
    rw [natPowCapped_eq (Nat.le_of_lt one_lt_wmS) hb, wmS]; simp; omega
  rw [apply_word_eq BinaryOp.exp trivial]
  simp only [BinaryOp.applyWord, checkedExp, norm_of_lt ha, norm_of_lt hb, hn, Bool.and_false,
    Bool.false_eq_true, if_false]
  rw [natPowMod_eq one_lt_wmS hb, wmS, Nat.mod_eq_of_lt hab, normWord_of_lt hab]; rfl

theorem binaryApply_exp_overflow (hab : 2 ^ 256 ≤ a ^ b) :
    BinaryOp.apply true BinaryOp.exp (Value.word a) (Value.word b) =
      .error RevertData.overflow := by
  have hn : decide (wordModulus ≤ natPowCapped a b wordModulus) = true := by
    rw [natPowCapped_eq (Nat.le_of_lt one_lt_wmS) hb, wmS]; simp; omega
  rw [apply_word_eq BinaryOp.exp trivial]
  simp only [BinaryOp.applyWord, checkedExp, norm_of_lt ha, norm_of_lt hb, hn, Bool.and_self,
    if_true]; rfl

theorem binaryApply_shl {checked : Bool} :
    BinaryOp.apply checked BinaryOp.shl (Value.word a) (Value.word b) =
      .ok (Value.word (a * 2 ^ b % 2 ^ 256)) := by
  rw [apply_word_eq BinaryOp.shl trivial]; simp only [BinaryOp.applyWord, shlWord_eq hb ha]; rfl

theorem binaryApply_shr {checked : Bool} :
    BinaryOp.apply checked BinaryOp.shr (Value.word a) (Value.word b) =
      .ok (Value.word (a / 2 ^ b)) := by
  rw [apply_word_eq BinaryOp.shr trivial]; simp only [BinaryOp.applyWord, shrWord_eq hb ha]; rfl

end

theorem binaryApply_div_zero {checked : Bool} {a : Nat} :
    BinaryOp.apply checked BinaryOp.div (Value.word a) (Value.word 0) =
      .error RevertData.divByZero := by
  rw [apply_word_eq BinaryOp.div trivial]; rfl

theorem binaryApply_mod_zero {checked : Bool} {a : Nat} :
    BinaryOp.apply checked BinaryOp.mod (Value.word a) (Value.word 0) =
      .error RevertData.divByZero := by
  rw [apply_word_eq BinaryOp.mod trivial]; rfl

/-- An unchecked `uintN` cleanup truncates. -/
theorem uintCleanup_unchecked {n w : Nat} (h0 : 0 < n) (hn : n ≤ 256) (hw : w < 2 ^ 256) :
    uintCleanup? false n (Value.word w) = .ok (Value.word (w % 2 ^ n)) := by
  simp [uintCleanup?, uintCast?, Value.forceAbiLazy, Value.asStorageWord?, h0, hn, norm_of_lt hw,
    solidcore_simps]

/-- A checked `uintN` cleanup of a value out of range reverts with `Panic(0x11)`. -/
theorem uintCleanup_overflow {n w : Nat} (h0 : 0 < n) (hn : n ≤ 256) (hw : w < 2 ^ 256)
    (hbig : 2 ^ n ≤ w) :
    uintCleanup? true n (Value.word w) = .error RevertData.overflow := by
  have : ¬ w < 2 ^ n := by omega
  simp [uintCleanup?, Value.forceAbiLazy, Value.asStorageWord?, h0, hn, norm_of_lt hw, this,
    solidcore_simps]

end VeritySolidCore.Core
