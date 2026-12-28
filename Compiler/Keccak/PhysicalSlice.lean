import Compiler.Keccak.MemorySlice
import Verity.Core.Model.ByteMemoryInverse
import Compiler.Imports.Tactics

/-!
# Byte slices of physical memory read through a word view

Big-endian encodings and the bytes `keccak256(offset, size)` hashes (`bytesBE`), stated for
any word view `Nat → Nat`, so the proof IR (`IRState.memory`), the model and the EDSL
(`ContractState.memory`) share them. `Contracts.ProofKit` re-exports every name here.

- `toBE n x` / `fromBE`: `n`-byte big-endian encoding of `x mod 256^n` and its inverse, with
  `toBE_append`, `toBE_concat`, `toBE_congr`, `toBE_fromBE`, `getElem_toBE`.
- `getElem_bytesBE`, `length_bytesBE`, `bytesBE_eq_flatMap`: the hashed bytes, byte by byte.
- `bytesBE_physical`: over a physical memory's word view (`wordValue ∘ readWord`), the hashed
  bytes are the physical slice at any offset.
- `bytesBE_of_words`: words at `b, b + 32, …` read back as their concatenation.
- `keccak_eq_keccakBytes`: `keccak` of a slice equals `keccakBytes` of its bytes;
  `encodeWords`, `keccak_of_words`; `eip712_pack`.
- `physicalSlice` of a `ContractState` and its `mstore` frame lemmas
  (`physicalSlice_writePhysicalMemoryValue_at`, `…_outside`, `physicalSlice_add`,
  `physicalSlice_take`); `digit_clearLow_keep` / `_zero` for zero-padded words.
-/

namespace Compiler.Keccak.MemorySlice

/-- `n`-byte big-endian encoding of `x mod 256^n`. -/
def toBE : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => toBE n (x / 256) ++ [UInt8.ofNat (x % 256)]

@[simp] theorem toBE_length (n x : Nat) : (toBE n x).length = n := by
  induction n generalizing x <;> simp [toBE, *]

theorem toBE_append (a b x : Nat) : toBE (a + b) x = toBE a (x / 256 ^ b) ++ toBE b x := by
  induction b generalizing x with
  | zero => simp [toBE]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, toBE, ih, toBE, List.append_assoc,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (256 ^ b)]

theorem toBE_congr (n : Nat) : ∀ x y, x % 256 ^ n = y % 256 ^ n → toBE n x = toBE n y := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x y h
    simp only [toBE]
    have hd : (x / 256) % 256 ^ n = (y / 256) % 256 ^ n := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ', h]
    have hm : x % 256 = y % 256 := by
      have hd2 : 256 ∣ 256 ^ (n + 1) := dvd_pow_self 256 (by omega)
      rw [← Nat.mod_mod_of_dvd x hd2, h, Nat.mod_mod_of_dvd y hd2]
    rw [ih _ _ hd, hm]

/-- `wordToBytesBE` is the 32-byte big-endian encoding. -/
theorem range_map_eq_toBE (n x : Nat) :
    (List.range n).map (fun i => UInt8.ofNat (x / 256 ^ (n - 1 - i) % 256)) = toBE n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, toBE, ← ih (x / 256)]
    simp only [List.map_cons, List.map_nil, Nat.sub_self, pow_zero, Nat.div_one, Nat.add_sub_cancel]
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have : n - i = (n - 1 - i) + 1 := by omega
    rw [this, pow_succ', Nat.div_div_eq_div_mul]

theorem wordToBytesBE_data (w : Nat) :
    (Compiler.Keccak.MemorySlice.wordToBytesBE w).data.toList = toBE 32 w := by
  rw [← range_map_eq_toBE]
  simp [Compiler.Keccak.MemorySlice.wordToBytesBE]

theorem toBE_concat (a b x y : Nat) (hy : y < 256 ^ b) :
    toBE a x ++ toBE b y = toBE (a + b) (x * 256 ^ b + y) := by
  rw [toBE_append]
  have hpos : 0 < 256 ^ b := by positivity
  congr 1
  · congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, Nat.zero_add]
  · apply toBE_congr
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

set_option maxRecDepth 20000 in
/-- The three aligned words an EIP-712 digest computation writes for `"\x19\x01" ‖ ds ‖ sh`
(domain separator `ds`, struct hash `sh`), read as 66 bytes, are that byte string. -/
theorem eip712_pack (ds sh : Nat) (hds : ds < 2 ^ 256) (hsh : sh < 2 ^ 256) :
    (toBE 32 (0x1901 * 2 ^ 240 + ds / 2 ^ 16) ++ toBE 32 (ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16) ++
        toBE 32 (sh % 2 ^ 16 * 2 ^ 240)).take 66 =
      toBE 2 0x1901 ++ toBE 32 ds ++ toBE 32 sh := by
  have h1 : ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16 < 256 ^ 32 := by
    have := Nat.mod_lt ds (show 2 ^ 16 > 0 by norm_num)
    have := Nat.div_lt_iff_lt_mul (show 2 ^ 16 > 0 by norm_num) |>.mpr
      (show sh < 2 ^ 240 * 2 ^ 16 by norm_num; omega)
    norm_num at *; omega
  have h2 : sh % 2 ^ 16 * 2 ^ 240 < 256 ^ 32 := by
    have := Nat.mod_lt sh (show 2 ^ 16 > 0 by norm_num)
    clear h1 hds hsh
    norm_num at *; omega
  rw [toBE_concat _ _ _ _ h1, toBE_concat _ _ _ _ h2,
    toBE_concat 2 32 _ _ (by norm_num; omega), toBE_concat _ 32 _ _ (by norm_num; omega)]
  have hx : ((0x1901 * 2 ^ 240 + ds / 2 ^ 16) * 256 ^ 32 + (ds % 2 ^ 16 * 2 ^ 240 + sh / 2 ^ 16)) *
        256 ^ 32 + sh % 2 ^ 16 * 2 ^ 240 =
      ((0x1901 * 256 ^ 32 + ds) * 256 ^ 32 + sh) * 256 ^ 30 := by
    have e1 := Nat.div_add_mod ds (2 ^ 16)
    have e2 := Nat.div_add_mod sh (2 ^ 16)
    norm_num at *
    omega
  rw [hx, show 32 + 32 + 32 = 66 + 30 by rfl, toBE_append, Nat.mul_div_cancel _ (by positivity),
    List.take_left' (by simp)]

theorem foldl_wordBytes (ws : List Nat) (acc : ByteArray) :
    (ws.foldl (fun acc w => acc ++ wordToBytesBE w) acc).data.toList =
      acc.data.toList ++ ws.flatMap (toBE 32) := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp [ByteArray.data_append, wordToBytesBE_data]

/-- The bytes `keccak256(offset, size)` hashes, as a list. -/
theorem bytesBE_toList (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList =
      ((words mem offset size).flatMap (toBE 32)).take size := by
  unfold bytesBE
  simp [ByteArray.data_extract, foldl_wordBytes]

/-- Big-endian value of a byte list. -/
def fromBE (l : List UInt8) : Nat := l.foldl (fun acc b => acc * 256 + b.toNat) 0

theorem toBE_fromBE (l : List UInt8) : toBE l.length (fromBE l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [List.length_append, List.length_singleton, toBE]
    unfold fromBE at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hb := b.toNat_lt
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt hb,
        Nat.zero_add, ih]
    · simp [Nat.mod_eq_of_lt hb]

theorem getElem_toBE (n x j : Nat) (hj : j < n) :
    (toBE n x)[j]'(by simp [hj]) = UInt8.ofNat (x / 256 ^ (n - 1 - j) % 256) := by
  simp [← range_map_eq_toBE]

theorem length_flatMap_range {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 32)
    (m : Nat) : ((List.range m).flatMap f).length = 32 * m := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; ring

theorem getElem_flatMap_range {α : Type} (f : Nat → List α) (hf : ∀ i, (f i).length = 32)
    (m k : Nat) (hk : k < ((List.range m).flatMap f).length) :
    ((List.range m).flatMap f)[k] = (f (k / 32))[k % 32]'(by rw [hf]; omega) := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    have hl := length_flatMap_range f hf
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hl] at hk
    by_cases h : k < 32 * m
    · rw [List.getElem_append_left (by rw [hl]; exact h)]
      exact ih (by rw [hl]; exact h)
    · rw [List.getElem_append_right (by rw [hl]; omega)]
      have hq : k / 32 = m := by omega
      simp only [hl, hq]
      congr 1; omega

theorem bytesBE_eq_flatMap (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList =
      ((List.range (byteWordCount size)).flatMap
        (fun i => toBE 32 (mem ((offset + i * 32) % Compiler.Constants.evmModulus)))).take
          size := by
  rw [bytesBE_toList, words, List.flatMap_map]

/-- Byte `k` of `keccak256(offset, size)`'s input is byte `k % 32` of the word at
`offset + 32 * (k / 32)`. -/
theorem getElem_bytesBE (mem : Nat → Nat) (offset size k : Nat)
    (hk' : k < (bytesBE mem offset size).data.toList.length) :
    (bytesBE mem offset size).data.toList[k] =
      UInt8.ofNat (mem ((offset + k / 32 * 32) % Compiler.Constants.evmModulus) /
        256 ^ (31 - k % 32) % 256) := by
  simp only [bytesBE_eq_flatMap, List.getElem_take]
  rw [getElem_flatMap_range _ (fun i => toBE_length 32 _), getElem_toBE _ _ _ (by omega)]

theorem length_bytesBE (mem : Nat → Nat) (offset size : Nat) :
    (bytesBE mem offset size).data.toList.length = size := by
  rw [bytesBE_eq_flatMap, List.length_take, length_flatMap_range _ (fun i => toBE_length 32 _)]
  unfold byteWordCount; omega

theorem fromBE_lt (l : List UInt8) : fromBE l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [fromBE]
  | append_singleton l b ih =>
    unfold fromBE at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ]
    have := b.toNat_lt
    omega

open Compiler.CompilationModel.DenoteMemory in
/-- Byte `j` of the word view at `q` is the physical byte at `q + j`. -/
theorem digit_wordValue_readWord (m : Memory) (q j : Nat) (hj : j < 32) :
    (wordValue (m.readWord q)).val / 256 ^ (31 - j) % 256 = (m.readByte (q + j)).val :=
  congrArg Fin.val (congrFun (valueWord_wordValue (m.readWord q)) ⟨j, hj⟩)

open Compiler.CompilationModel.DenoteMemory in
/-- `keccak256(o, size)` over a physical memory's word view hashes the physical bytes
`o … o + size - 1`, at any (unaligned) `o`. -/
theorem bytesBE_physical (m : Memory) (o size : Nat) (ho : o + size ≤ 2 ^ 256) :
    (bytesBE (fun a => (wordValue (m.readWord a)).val) o size).data.toList =
      (m.slice o size).map (fun b => UInt8.ofNat b.val) := by
  apply List.ext_getElem
  · rw [length_bytesBE]; simp [Memory.slice]
  intro k hk _
  rw [length_bytesBE] at hk
  have hkey : (o + k / 32 * 32) % Compiler.Constants.evmModulus = o + k / 32 * 32 := by
    apply Nat.mod_eq_of_lt; unfold Compiler.Constants.evmModulus; omega
  rw [getElem_bytesBE, hkey, digit_wordValue_readWord _ _ _ (Nat.mod_lt _ (by norm_num))]
  simp only [Memory.slice, List.getElem_map, List.getElem_range]
  rw [show o + k / 32 * 32 + k % 32 = o + k by omega]

/-- Words `ws` at `b, b + 32, …` read back as their concatenation, cut to `size`. -/
theorem bytesBE_of_words (mem : Nat → Nat) (b size : Nat) (ws : List Nat)
    (hlen : ws.length = byteWordCount size)
    (h : ∀ i (hi : i < ws.length), mem ((b + i * 32) % Compiler.Constants.evmModulus) = ws[i]) :
    (bytesBE mem b size).data.toList = (ws.flatMap (toBE 32)).take size := by
  rw [bytesBE_eq_flatMap]
  have hws : (List.range (byteWordCount size)).map
      (fun i => mem ((b + i * 32) % Compiler.Constants.evmModulus)) = ws := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp only [List.getElem_map, List.getElem_range]; exact h i h2
  rw [← hws, List.flatMap_map]

/-- Keccak-256 of a byte string, as a word: what `keccak256` returns for those bytes. -/
def keccakBytes (bytes : List UInt8) : Nat :=
  KeccakEngine.byteArrayToNatBE (KeccakEngine.keccak256 ⟨bytes.toArray⟩) % 2 ^ 256

theorem keccakBytes_lt (bytes : List UInt8) : keccakBytes bytes < 2 ^ 256 :=
  Nat.mod_lt _ (by norm_num)

theorem keccak_eq_keccakBytes (mem : Nat → Nat) (o z : Nat) (l : List UInt8)
    (h : (bytesBE mem o z).data.toList = l) : keccak mem o z = keccakBytes l := by
  unfold keccak keccakBytes
  congr 3
  cases hb : bytesBE mem o z with
  | mk d => rw [hb] at h; simp at h; subst h; simp

/-- The ABI encoding of words: each word as 32 big-endian bytes (`abi.encode` of `uint256`s). -/
def encodeWords (ws : List Nat) : List UInt8 := ws.flatMap (toBE 32)

@[simp] theorem length_encodeWords (ws : List Nat) : (encodeWords ws).length = 32 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [encodeWords, List.flatMap_cons, List.length_append, toBE_length] at ih ⊢
    rw [ih, List.length_cons]; ring

/-- Words `ws` at `b, b + 32, …`, hashed over `32 * ws.length` bytes, give
`keccakBytes (encodeWords ws)`. -/
theorem keccak_of_words (mem : Nat → Nat) (b : Nat) (ws : List Nat)
    (h : ∀ i (hi : i < ws.length), mem ((b + i * 32) % Compiler.Constants.evmModulus) = ws[i]) :
    keccak mem b (32 * ws.length) = keccakBytes (encodeWords ws) := by
  apply keccak_eq_keccakBytes
  rw [bytesBE_of_words mem b _ ws (by simp only [byteWordCount]; omega) h]
  exact List.take_of_length_le (by rw [← encodeWords, length_encodeWords])

open Compiler.CompilationModel.DenoteMemory Compiler.CompilationModel.PhysicalMemory

/-- The physical bytes of `memory`'s word view, as `keccakBytes` hashes them. -/
def physicalSlice (s : Verity.ContractState) (o size : Nat) : List UInt8 :=
  (s.byteMemory.slice o size).map fun b => UInt8.ofNat b.val

@[simp] theorem length_physicalSlice (s : Verity.ContractState) (o n : Nat) :
    (physicalSlice s o n).length = n := by
  simp [physicalSlice, Memory.slice]

/-- Physical slices split at any length. -/
theorem physicalSlice_add (s : Verity.ContractState) (o a b : Nat) :
    physicalSlice s o (a + b) = physicalSlice s o a ++ physicalSlice s (o + a) b := by
  simp only [physicalSlice, Memory.slice, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Nat.add_assoc]

/-- A prefix of a physical slice is the shorter slice. -/
theorem physicalSlice_take (s : Verity.ContractState) (o a b : Nat) :
    (physicalSlice s o (a + b)).take a = physicalSlice s o a := by
  rw [physicalSlice_add]
  exact List.take_left' (length_physicalSlice s o a)

/-- `mstore(o, v)` leaves the 32 big-endian bytes of `v` at `o`. -/
theorem physicalSlice_writePhysicalMemoryValue_at (s : Verity.ContractState) (o : Nat)
    (v : Verity.Core.Uint256) :
    physicalSlice (s.writePhysicalMemoryValue o v) o 32 = toBE 32 v.val := by
  rw [← range_map_eq_toBE]
  unfold physicalSlice Memory.slice
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  have hbyte := writePhysicalMemoryValue_byte_at s o v ⟨j, List.mem_range.mp hj⟩
  unfold Verity.ContractState.physicalByte at hbyte
  simp only [Function.comp_apply, hbyte]
  rfl

/-- `mstore(o, v)` leaves every physical byte outside `o … o + 31` unchanged. -/
theorem physicalSlice_writePhysicalMemoryValue_outside (s : Verity.ContractState) (o : Nat)
    (v : Verity.Core.Uint256) (q n : Nat) (h : q + n ≤ o ∨ o + 32 ≤ q) :
    physicalSlice (s.writePhysicalMemoryValue o v) q n = physicalSlice s q n := by
  unfold physicalSlice Memory.slice
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro j hj
  have hbyte := writePhysicalMemoryValue_byte_outside s o v (q + j)
    (by have := List.mem_range.mp hj; omega)
  unfold Verity.ContractState.physicalByte at hbyte
  simp only [Function.comp_apply, hbyte]

/-- Clearing the low `8 b` bits of `w` keeps byte digit `a` (counted from the low end) when
`b ≤ a`. -/
theorem digit_clearLow_keep (w a b : Nat) (h : b ≤ a) :
    w / 2 ^ (8 * b) * 2 ^ (8 * b) / 2 ^ (8 * a) = w / 2 ^ (8 * a) := by
  have hsplit : 2 ^ (8 * a) = 2 ^ (8 * b) * 2 ^ (8 * a - 8 * b) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity)]

/-- Clearing the low `8 b` bits of `w` zeroes byte digit `a` when `a < b`. -/
theorem digit_clearLow_zero (w a b : Nat) (h : a < b) :
    w / 2 ^ (8 * b) * 2 ^ (8 * b) / 2 ^ (8 * a) % 256 = 0 := by
  have hsplit : 2 ^ (8 * b) = 2 ^ (8 * a) * 2 ^ (8 * b - 8 * a) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm _ (2 ^ (8 * a)), Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]
  apply Nat.mod_eq_zero_of_dvd
  exact Dvd.dvd.mul_left (show (256 : Nat) ∣ 2 ^ (8 * b - 8 * a) from
    (show (256 : Nat) = 2 ^ 8 by norm_num) ▸ pow_dvd_pow 2 (by omega)) _

end Compiler.Keccak.MemorySlice
