import VeritySolidCore.Direct.Bytes.MemStep
import VeritySolidCore.Direct.EventEncoding

/-!
# Bytes observation relation (`BytesObs`)

`BytesObs m p bs` states that model byte-memory `m` holds the byte string `bs` at window
`[p, p + bs.length)`. This module provides the core structural, word-write, framing, and
calldata-extraction rules for `BytesObs`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel.DenoteMemory
open SolidCore.Solidity.Source
open Verity.Core

/-- 32 big-endian bytes of a word (SolidCore's ABI word encoding). -/
abbrev w32 (v : Nat) : List Nat := wordToBytesBE SolidCore.Solidity.Source.wordBytes v

/-- **Bytes observation**: physical byte memory `m` holds byte list `bs` starting at offset `p`. -/
def BytesObs (m : Memory) (p : Nat) (bs : List Nat) : Prop :=
  ∀ k (h : k < bs.length), (m.readByte (p + k)).val = bs[k]

/-- Length of `wordToBytesBE n v` is `n`. -/
theorem length_wordToBytesBE : ∀ (n v : Nat), (wordToBytesBE n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [wordToBytesBE, length_wordToBytesBE n]

/-- Length of `w32 v` is `32`. -/
theorem length_w32 (v : Nat) : (w32 v).length = 32 :=
  length_wordToBytesBE _ _

/-- The `k`-th byte of `wordToBytesBE n v` is the big-endian base-256 digit `n - 1 - k`. -/
theorem getElem_wordToBytesBE : ∀ (n v k : Nat) (h : k < (wordToBytesBE n v).length),
    (wordToBytesBE n v)[k] = v / 256 ^ (n - 1 - k) % 256
  | 0, _, _, h => by simp [wordToBytesBE] at h
  | n + 1, v, k, h => by
      simp only [wordToBytesBE]
      by_cases hk : k < n
      · rw [List.getElem_append_left (by rw [length_wordToBytesBE]; exact hk),
          getElem_wordToBytesBE n _ k (by rw [length_wordToBytesBE]; exact hk),
          Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        congr 3
        omega
      · have hk' : k = n := by simp [length_wordToBytesBE] at h; omega
        subst hk'
        simp [length_wordToBytesBE, normByte, SolidCore.Solidity.Shared.Account.byte]

/-- Every empty byte list is trivially observed at any offset. -/
theorem bytesObs_nil (m : Memory) (p : Nat) : BytesObs m p [] := by
  intro k hk; simp at hk

/-- Concatenation of adjacent observations. -/
theorem bytesObs_append {m : Memory} {p : Nat} {a b : List Nat}
    (ha : BytesObs m p a) (hb : BytesObs m (p + a.length) b) : BytesObs m p (a ++ b) := by
  intro k hk
  by_cases h : k < a.length
  · rw [List.getElem_append_left h]; exact ha k h
  · rw [List.getElem_append_right (by omega)]
    have := hb (k - a.length) (by simp at hk; omega)
    rw [show p + a.length + (k - a.length) = p + k by omega] at this
    exact this

/-- Prefix of an observation. -/
theorem bytesObs_take {m : Memory} {p : Nat} {a : List Nat} (n : Nat) (ha : BytesObs m p a) :
    BytesObs m p (a.take n) := by
  intro k hk
  rw [List.getElem_take]
  exact ha k (by simp at hk; omega)

/-- Suffix of an observation. -/
theorem bytesObs_drop {m : Memory} {p : Nat} {a : List Nat} (n : Nat) (ha : BytesObs m p a) :
    BytesObs m (p + n) (a.drop n) := by
  intro k hk
  rw [List.getElem_drop]
  have := ha (n + k) (by simp at hk; omega)
  rwa [← Nat.add_assoc] at this

/-- Transfer an observation across two memories that agree on the observed window. -/
theorem bytesObs_congr {m₁ m₂ : Memory} {p : Nat} {bs : List Nat}
    (heq : ∀ k, k < bs.length → (m₂.readByte (p + k)).val = (m₁.readByte (p + k)).val)
    (ho : BytesObs m₁ p bs) : BytesObs m₂ p bs := by
  intro k hk
  rw [heq k hk]
  exact ho k hk

/-- A word write at `p` is observed as its 32 big-endian bytes `w32 v`. -/
theorem bytesObs_writeWord (m : Memory) (p v : Nat) (hv : v < 2 ^ 256) :
    BytesObs (m.writeWord p (valueWord (Uint256.ofNat v))) p (w32 v) := by
  intro k hk
  have hk' : k < 32 := by rw [length_w32] at hk; exact hk
  have hr := Memory.readByte_writeWord_at m p (valueWord (Uint256.ofNat v)) ⟨k, hk'⟩
  simp only at hr
  rw [hr, getElem_wordToBytesBE]
  show (Uint256.ofNat v).val / 256 ^ (31 - k) % 256 = v / 256 ^ (32 - 1 - k) % 256
  rw [Uint256.val_ofNat, modulus_eq, Nat.mod_eq_of_lt hv]

/-- Writing a zero word produces 32 zero bytes at `p`. -/
theorem bytesObs_writeWord_zero (m : Memory) (p : Nat) :
    BytesObs (m.writeWord p (valueWord (Uint256.ofNat 0))) p (List.replicate 32 0) := by
  intro k hk
  have hk' : k < 32 := by simpa using hk
  have hr := Memory.readByte_writeWord_at m p (valueWord (Uint256.ofNat 0)) ⟨k, hk'⟩
  simp only at hr
  rw [hr, valueWord_zero, List.getElem_replicate]
  rfl

/-- Word writes disjoint from `[p, p + bs.length)` preserve `BytesObs`. -/
theorem bytesObs_writeWord_outside {m : Memory} {p : Nat} {bs : List Nat}
    (q : Nat) (w : Compiler.CompilationModel.DenoteMemory.Word)
    (h : q + 32 ≤ p ∨ p + bs.length ≤ q) (ho : BytesObs m p bs) :
    BytesObs (m.writeWord q w) p bs := by
  intro k hk
  rw [Memory.readByte_writeWord_outside _ _ _ _ (by omega)]
  exact ho k hk

/-- The model's request calldata slice `(List.range n).map (UInt8.ofNat ∘ readByte)` read
    back as natural numbers equals the observed byte string `bs`. -/
theorem request_calldata_of_obs {m : Memory} {p : Nat} {bs : List Nat} (ho : BytesObs m p bs) :
    ((List.range bs.length).map fun i => UInt8.ofNat (m.readByte (p + i)).val).map
      UInt8.toNat = bs := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [ho k h2]
    have : bs[k] < 256 := by rw [← ho k h2]; exact (m.readByte (p + k)).isLt
    simp [Nat.mod_eq_of_lt this]

end VeritySolidCore.Direct.Bytes
