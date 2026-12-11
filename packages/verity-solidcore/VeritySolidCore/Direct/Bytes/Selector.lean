import VeritySolidCore.Direct.Bytes.ByteObs

/-!
# Selector extraction and `bytesN` left-vs-right alignment ABI lemmas (`Selector`)

Relates the model's left-aligned `bytesN` word representation (`v * 2^(8*(32 - k))`)
to SolidCore's right-aligned `Value.fixedBytes k v` representation:
- `wordToBytesBE_shift` and `fixedBytes_eq_word` (generalized to any `k ≤ 32`, plus `b4_bytes_eq_word`).
- `slice_prefix4`, `slice_prefix4_short`, `fixedBytes_of_prefix`, `fixedBytes4_of_prefix`.
- `selector_mask`, `model_selector`, `sc_selector`.
- `drop_w32_eq_wordToBytesBE`: the low `k` bytes of `w32 v` are `wordToBytesBE k v`.
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source

/-- Shifting left by `k` bytes appends `k` zero bytes (no upper bound needed). -/
theorem wordToBytesBE_shift (n v : Nat) : ∀ k : Nat,
    wordToBytesBE (n + k) (v * 256 ^ k) = wordToBytesBE n v ++ List.replicate k 0
  | 0 => by simp
  | k + 1 => by
      rw [show n + (k + 1) = (n + k) + 1 by omega, wordToBytesBE,
        show v * 256 ^ (k + 1) / 256 = v * 256 ^ k by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)],
        wordToBytesBE_shift n v k]
      have h0 : normByte (v * 256 ^ (k + 1)) = 0 := by
        simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.pow_succ, ← Nat.mul_assoc,
          Nat.mul_mod_left]
      rw [h0, List.append_assoc, List.replicate_succ']

/-- Left-aligned `bytes k` word (`s * 2^(8*(32 - k))`) encodes to the same 32 bytes as
    SolidCore's right-aligned `bytes k` (`wordToBytesBE k s ++ replicate (32 - k) 0`). -/
theorem fixedBytes_eq_word (k s : Nat) (hk : k ≤ 32) :
    wordToBytesBE k s ++ List.replicate (32 - k) 0 = w32 (s * 2 ^ (8 * (32 - k))) := by
  have h := wordToBytesBE_shift k s (32 - k)
  rw [show k + (32 - k) = 32 by omega] at h
  rw [show (2 : Nat) ^ (8 * (32 - k)) = 256 ^ (32 - k) by rw [Nat.pow_mul]]
  exact h.symm

/-- Left-aligned `bytes4` word (`s * 2^224`) equals `wordToBytesBE 4 s ++ replicate 28 0`. -/
theorem b4_bytes_eq_word (s : Nat) :
    wordToBytesBE 4 s ++ List.replicate 28 0 = w32 (s * 2 ^ 224) := by
  simpa using fixedBytes_eq_word 4 s (by omega)

/-- The last `k` bytes (`k ≤ 32`) of `w32 v` are `wordToBytesBE k v`. -/
theorem drop_w32_eq_wordToBytesBE (k v : Nat) (hk : k ≤ 32) :
    (w32 v).drop (32 - k) = wordToBytesBE k v := by
  apply List.ext_getElem
  · simp [SolidCore.Solidity.Source.wordBytes, length_wordToBytesBE]; omega
  · intro i h1 h2
    simp only [List.getElem_drop]
    rw [getElem_wordToBytesBE, getElem_wordToBytesBE]
    congr 2; congr 1
    simp only [SolidCore.Solidity.Source.wordBytes]
    omega

/-- Slicing `Value.bytes cd` on `[0, 4)` when `4 ≤ cd.length`. -/
theorem slice_prefix4 (cd : List Nat) (h : 4 ≤ cd.length) :
    (Value.bytes cd).slice? (some 0) (some 4) =
      .ok (Value.bytes ((cd.map normByte).take 4)) := by
  simp only [Value.slice?, sliceListByWords?, List.length_map, SolidCore.Solidity.Shared.norm,
    VeritySolidCore.Core.wordModulus_eq]
  simp [h]

/-- Slicing `Value.bytes cd` on `[0, 4)` reverts with empty data when `cd.length < 4`. -/
theorem slice_prefix4_short (cd : List Nat) (h : cd.length < 4) :
    (Value.bytes cd).slice? (some 0) (some 4) = .error RevertData.empty := by
  simp only [Value.slice?, sliceListByWords?, List.length_map, SolidCore.Solidity.Shared.norm,
    VeritySolidCore.Core.wordModulus_eq]
  have hn : ¬ 4 ≤ cd.length := by omega
  simp [hn]

/-- Converting a `k`-byte prefix (`1 ≤ k ≤ 32`) to `Value.fixedBytes k`. -/
theorem fixedBytes_of_prefix (k : Nat) (bs : List Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 32)
    (h : bs.length = k) :
    fixedBytesFromBytes? k bs =
      .ok (Value.fixedBytes k (bytesToWordBE (bs.map normByte))) := by
  have ht : (bs.map normByte).take k = bs.map normByte :=
    List.take_of_length_le (by simp [h])
  have hne : k ≠ 0 := by omega
  simp [fixedBytesFromBytes?, bytesPrefixRightPadded, SolidCore.Solidity.Source.wordBytes,
    hne, hk2, h, ht]

/-- Converting a 4-byte prefix to `Value.fixedBytes 4`. -/
theorem fixedBytes4_of_prefix (bs : List Nat) (h : bs.length = 4) :
    fixedBytesFromBytes? 4 bs =
      .ok (Value.fixedBytes 4 (bytesToWordBE (bs.map normByte))) :=
  fixedBytes_of_prefix 4 bs (by omega) (by omega) h

/-- High-mask of a word whose high 32 bits are `s` and whose low 224 bits are `b`. -/
theorem selector_mask (s b : Nat) (hs : s < 2 ^ 32) (hb : b < 2 ^ 224) :
    (s * 2 ^ 224 ||| b) &&& ((2 ^ 32 - 1) * 2 ^ 224) = s * 2 ^ 224 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hi : 224 ≤ i
  · have hb' : b.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    simp only [hi, decide_true, Bool.true_and, hb', Bool.or_false]
    by_cases hi2 : i - 224 < 32
    · simp [hi2]
    · have : s.testBit (i - 224) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

/-- The model's masked word 0 equals the left-aligned word of SolidCore's `bytes4` selector. -/
theorem model_selector (sel x : Nat) (hx : x < 2 ^ 256) :
    ((sel % 2 ^ 32) * 2 ^ 224 ||| x >>> 32) &&& ((2 ^ 32 - 1) * 2 ^ 224) =
      (sel % 2 ^ 32) * 2 ^ 224 := by
  apply selector_mask _ _ (Nat.mod_lt _ (by decide))
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hx)

/-- `normByte` is idempotent on `wordToBytesBE`. -/
theorem map_normByte_wordToBytesBE : ∀ (n v : Nat),
    (wordToBytesBE n v).map normByte = wordToBytesBE n v
  | 0, _ => rfl
  | n + 1, v => by
      have nb : normByte (normByte v) = normByte v := by
        simp [normByte, SolidCore.Solidity.Shared.Account.byte]
      rw [wordToBytesBE, List.map_append, map_normByte_wordToBytesBE n]
      simp [nb]

/-- Big-endian fold over `(wordToBytesBE n v).map normByte`. -/
theorem foldl_wordToBytesBE' (acc n v : Nat) :
    ((wordToBytesBE n v).map normByte).foldl (fun a b => a * 256 + normByte b) acc =
      acc * 256 ^ n + v % 256 ^ n := by
  rw [map_normByte_wordToBytesBE]
  exact VeritySolidCore.Direct.foldl_wordToBytesBE acc n v

/-- SolidCore's `bytes4(msg.data[0:4])` of calldata starting with `wordToBytesBE 4 sel`
    equals `sel % 2 ^ 32`. -/
theorem sc_selector (sel : Nat) (rest : List Nat) :
    bytesToWordBE (((wordToBytesBE 4 sel ++ rest).map normByte).take 4) = sel % 2 ^ 32 := by
  have hl : (wordToBytesBE 4 sel).length = 4 := length_wordToBytesBE 4 sel
  rw [List.map_append, List.take_append_of_le_length (by simp [hl]),
    List.take_of_length_le (by simp [hl])]
  unfold bytesToWordBE
  rw [foldl_wordToBytesBE']
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num]
  exact VeritySolidCore.Core.norm_of_lt (by omega)

end VeritySolidCore.Direct.Bytes
