import Verity.Core.Model.ByteMemoryInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set

/-!
# Base-256 digit arithmetic and non-wrapping word operations

Low-level arithmetic lemmas for byte-level memory reasoning:
- Base-256 digit extraction (`dig`), splitting (`div_split`, `dig_low`), and carry-free
  insertion into a zero digit (`dig_add`, `add_digit_lt`).
- Non-wrapping `Uint256` arithmetic (`u_add`, `u_sub`, `u_mul`, `u_div`, `shr_and_255`,
  `shl_byte`) used by memory-loop proofs.
-/

namespace VeritySolidCore.Direct.Bytes

open Verity.Core

/-- `Uint256.modulus` equals `2 ^ 256`. -/
theorem modulus_eq : Uint256.modulus = 2 ^ 256 := by decide

/-- Any `Uint256` value is strictly less than `2 ^ 256`. -/
theorem u_lt (x : Uint256) : x.val < 2 ^ 256 := by
  have := x.isLt
  have h : UINT256_MODULUS = 2 ^ 256 := by decide
  rw [h] at this
  exact this

/-- Base-256 digit `e` (0 = least significant byte) of a natural number `v`. -/
abbrev dig (v e : Nat) : Nat := v / 256 ^ e % 256

/-- Every power of 256 is strictly positive. -/
theorem pow256_pos (e : Nat) : 0 < 256 ^ e := Nat.pow_pos (by decide)

/-- Dividing `q * 256^e + r` (with `r < 256^e`) by `256^(e + k)` equals `q / 256^k`. -/
theorem div_split {q r e k : Nat} (hr : r < 256 ^ e) :
    (q * 256 ^ e + r) / 256 ^ (e + k) = q / 256 ^ k := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (pow256_pos e), Nat.div_eq_of_lt hr, Nat.zero_add]

/-- Digits of `q * 256^e + r` strictly below `e` depend only on `r`. -/
theorem dig_low {q r e e' : Nat} (hr : r < 256 ^ e) (h : e' < e) :
    dig (q * 256 ^ e + r) e' = dig r e' := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e' + (t + 1) := ⟨e - e' - 1, by omega⟩
  unfold dig
  rw [Nat.pow_add, show q * (256 ^ e' * 256 ^ (t + 1)) + r =
      r + (q * 256 ^ (t + 1)) * 256 ^ e' by ring,
    Nat.add_mul_div_right _ _ (pow256_pos e'), Nat.pow_succ]
  rw [show q * (256 ^ t * 256) = (q * 256 ^ t) * 256 by ring, Nat.add_mul_mod_self_right]

/-- Adding `b * 256^e` (`b < 256`) to a word whose digit `e` is zero sets digit `e` to `b`
    and leaves all other base-256 digits unchanged. -/
theorem dig_add {v b e e' : Nat} (hz : dig v e = 0) (hb : b < 256) :
    dig (v + b * 256 ^ e) e' = if e' = e then b else dig v e' := by
  have hsplit := Nat.div_add_mod v (256 ^ e)
  set q := v / 256 ^ e
  set r := v % 256 ^ e
  have hr : r < 256 ^ e := Nat.mod_lt _ (pow256_pos e)
  have hq0 : q % 256 = 0 := hz
  have hv : v = q * 256 ^ e + r := by rw [Nat.mul_comm]; omega
  have hv' : v + b * 256 ^ e = (q + b) * 256 ^ e + r := by rw [hv]; ring
  rcases Nat.lt_trichotomy e' e with h | h | h
  · rw [if_neg (by omega), hv', dig_low hr h, hv, dig_low hr h]
  · subst h
    rw [if_pos rfl, hv']
    unfold dig
    rw [show (q + b) * 256 ^ e' + r = r + (q + b) * 256 ^ e' by ring,
      Nat.add_mul_div_right _ _ (pow256_pos e'), Nat.div_eq_of_lt hr, Nat.zero_add]
    omega
  · rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k, e' = e + (k + 1) := ⟨e' - e - 1, by omega⟩
    unfold dig
    rw [hv', div_split hr, hv, div_split hr, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul]
    have : (q + b) / 256 = q / 256 := by omega
    rw [this]

/-- Adding `b * 256^e` into a zero digit `e < 32` of a 256-bit word does not overflow. -/
theorem add_digit_lt {v b e : Nat} (hv : v < 256 ^ 32) (he : e < 32) (hz : dig v e = 0)
    (hb : b < 256) : v + b * 256 ^ e < 256 ^ 32 := by
  have hsplit := Nat.div_add_mod v (256 ^ e)
  set q := v / 256 ^ e
  set r := v % 256 ^ e
  have hr : r < 256 ^ e := Nat.mod_lt _ (pow256_pos e)
  have hq0 : q % 256 = 0 := hz
  obtain ⟨m, hm⟩ : ∃ m, 32 = e + (m + 1) := ⟨31 - e, by omega⟩
  have hqlt : q < 256 ^ (m + 1) := by
    rw [hm, Nat.pow_add] at hv
    exact Nat.div_lt_of_lt_mul hv
  have hq' : q + b < 256 ^ (m + 1) := by
    rw [Nat.pow_succ] at hqlt ⊢
    have : q / 256 < 256 ^ m := by omega
    omega
  have : (q + b) * 256 ^ e + r < 256 ^ (m + 1) * 256 ^ e := by
    have := Nat.mul_le_mul_right (256 ^ e) (Nat.succ_le_of_lt hq')
    rw [Nat.succ_mul] at this
    omega
  rw [hm, Nat.pow_add, Nat.mul_comm (256 ^ e)]
  have hv2 : v + b * 256 ^ e = (q + b) * 256 ^ e + r := by
    rw [Nat.mul_comm] at hsplit; rw [← hsplit]; ring
  omega

/-- Non-wrapping `Uint256` addition. -/
theorem u_add {a b : Nat} (h : a + b < 2 ^ 256) :
    ((Uint256.ofNat a) + (Uint256.ofNat b)).val = a + b := by
  show (Uint256.add _ _).val = _
  simp only [Uint256.add, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 256), Nat.mod_eq_of_lt (by omega : b < 2 ^ 256),
    Nat.mod_eq_of_lt h]

/-- Non-wrapping `Uint256` subtraction. -/
theorem u_sub {a b : Nat} (ha : a < 2 ^ 256) (h : b ≤ a) :
    ((Uint256.ofNat a) - (Uint256.ofNat b)).val = a - b := by
  show (Uint256.sub _ _).val = _
  simp only [Uint256.sub, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 256), if_pos h]
  simp only [Uint256.val_ofNat, modulus_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- Non-wrapping `Uint256` multiplication. -/
theorem u_mul {a b : Nat} (h : a * b < 2 ^ 256) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    ((Uint256.ofNat a) * (Uint256.ofNat b)).val = a * b := by
  show (Uint256.mul _ _).val = _
  simp only [Uint256.mul, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

/-- Non-wrapping `Uint256` division. -/
theorem u_div {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hb0 : 0 < b) :
    ((Uint256.ofNat a) / (Uint256.ofNat b)).val = a / b := by
  show (Uint256.div _ _).val = _
  simp only [Uint256.div, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, if_neg (by omega)]
  simp only [Uint256.val_ofNat, modulus_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)

/-- `(w >> 8*e) & 255` extracts base-256 digit `e` of `w`. -/
theorem shr_and_255 {w e : Nat} (hw : w < 2 ^ 256) (he : 8 * e < 2 ^ 256) :
    (Uint256.and (Uint256.ofNat (Uint256.shr (Uint256.ofNat (8 * e)) (Uint256.ofNat w)).val)
      (Uint256.ofNat 255)).val = dig w e := by
  simp only [Uint256.and, Uint256.shr, Uint256.val_ofNat, modulus_eq]
  rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt he, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw),
    Nat.mod_eq_of_lt (by decide : 255 < 2 ^ 256)]
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
  show (w / 2 ^ (8 * e) % 2 ^ 256 &&& 255) % 2 ^ 256 = _
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw), h255,
    Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt (w / 2 ^ (8 * e)) (by decide : 0 < 2 ^ 8))
      (by decide : 2 ^ 8 ≤ 2 ^ 256))]
  unfold dig
  rw [Nat.pow_mul]
  rfl

/-- Shifting a byte `b < 256` left by `8*e` bits (`e < 32`) produces `b * 256^e` without wrap. -/
theorem shl_byte {b e : Nat} (hb : b < 256) (he : e < 32) :
    (Uint256.shl (Uint256.ofNat (8 * e)) (Uint256.ofNat b)).val = b * 256 ^ e := by
  simp only [Uint256.shl, Uint256.val_ofNat, modulus_eq]
  have hlt : b * 256 ^ e < 2 ^ 256 := by
    have : 256 ^ e ≤ 256 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have : b * 256 ^ e < 256 * 256 ^ 31 := by
      calc b * 256 ^ e < 256 * 256 ^ e := Nat.mul_lt_mul_of_pos_right hb (pow256_pos e)
        _ ≤ 256 * 256 ^ 31 := Nat.mul_le_mul_left _ this
    simpa using this
  rw [Nat.mod_eq_of_lt (by omega : b < 2 ^ 256), Nat.mod_eq_of_lt (by omega : 8 * e < 2 ^ 256),
    Nat.shiftLeft_eq, Nat.pow_mul]
  simp only [show (2 : Nat) ^ 8 = 256 from rfl]
  exact Nat.mod_eq_of_lt hlt

end VeritySolidCore.Direct.Bytes
