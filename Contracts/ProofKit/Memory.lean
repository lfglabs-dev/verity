import Contracts.Common
import Compiler.Keccak.PhysicalSlice
import Verity.Core.Model.ByteMemoryInverse
import Verity.Core.Model.InitCodeExecution
import Compiler.Imports.Tactics

/-!
# Memory and hashing facts for the executable EDSL

`keccak256Live offset size` hashes `Compiler.Keccak.MemorySlice.bytesBE mem offset size`: the
words at `offset, offset + 32, …`, serialized big-endian and cut to `size` bytes. These lemmas say
which bytes that is after `copyBytes` and `mstore`, so a theorem can state "this hash is
`keccak256` of these bytes" (`keccakBytes`).

- `toBE n x` / `fromBE`: `n`-byte big-endian encoding of `x mod 256^n` and its inverse, with
  `toBE_append`, `toBE_concat`, `toBE_congr`, `toBE_fromBE`, `getElem_toBE`.
- `getElem_bytesBE`, `length_bytesBE`, `bytesBE_eq_flatMap`: the hashed bytes, byte by byte.
- `bytesBE_physical`: over physical memory's word view, the hashed bytes are the physical
  slice at any offset; `bytesBE_copyBytes`: after `copyBytes data dest` they are `data`.
- `bytesBE_of_words`: words written at `b, b + 32, …` read back as their concatenation.
- `keccak_eq_keccakBytes`: `MemorySlice.keccak` of a slice equals `keccakBytes` of its bytes.
- `encodeWords ws`: `abi.encode` of words; `keccak_of_words`: words at `b, b + 32, …` hash to
  `keccakBytes (encodeWords ws)`.
- `eip712_pack`: the three aligned words for `"\x19\x01" ‖ a ‖ b` read as 66 bytes are that string.
- Reads over physical memory, for `PhysicalMemory.Coherent` states (every state an EDSL write
  produces): `mloadLive_physical`, `keccak256Live_physical` (over `physicalSlice`),
  `evmCalldataWord_byte_physical`; slices after `mstore`:
  `physicalSlice_writePhysicalMemoryValue_at`, `…_outside`, `physicalSlice_add`,
  `physicalSlice_take`.
- Word arithmetic: `add_val`, `shl_val`, `shr_val`, `bitOr_val_of_lt`, `ofNat_val`,
  `val_ofNat_keccakBytes`.

EDSL memory writes are physical (`ContractState.byteMemory`); `memory` is its recomputed word view,
so the word at any offset, aligned or not, is the 32 bytes there.
-/

namespace Contracts.ProofKit

/-! The byte-slice lemmas live in `Compiler.Keccak.MemorySlice`
(`Compiler/Keccak/PhysicalSlice.lean`), so the proof IR can use them; they are re-exported here
under their `Contracts.ProofKit` names. -/
export Compiler.Keccak.MemorySlice (toBE toBE_length toBE_append toBE_congr range_map_eq_toBE
  wordToBytesBE_data toBE_concat eip712_pack foldl_wordBytes bytesBE_toList fromBE toBE_fromBE
  getElem_toBE length_flatMap_range getElem_flatMap_range bytesBE_eq_flatMap getElem_bytesBE
  length_bytesBE fromBE_lt digit_wordValue_readWord bytesBE_physical bytesBE_of_words keccakBytes
  keccakBytes_lt keccak_eq_keccakBytes encodeWords length_encodeWords keccak_of_words
  physicalSlice length_physicalSlice physicalSlice_add physicalSlice_take
  physicalSlice_writePhysicalMemoryValue_at physicalSlice_writePhysicalMemoryValue_outside
  digit_clearLow_keep digit_clearLow_zero)

theorem byteArrayWordBE_eq (data : ByteArray) (start : Nat) :
    Contracts.byteArrayWordBE data start =
      fromBE ((List.range 32).map (fun j => data.get! (start + j))) := by
  unfold Contracts.byteArrayWordBE fromBE
  rw [List.foldl_map]

theorem byteArrayWordBE_lt (data : ByteArray) (start : Nat) :
    Contracts.byteArrayWordBE data start < 2 ^ 256 := by
  rw [byteArrayWordBE_eq]
  have := fromBE_lt ((List.range 32).map (fun j => data.get! (start + j)))
  simp at this
  norm_num at this ⊢
  exact this

theorem digit_byteArrayWordBE (data : ByteArray) (start j : Nat) (hj : j < 32) :
    UInt8.ofNat (Contracts.byteArrayWordBE data start / 256 ^ (31 - j) % 256) =
      data.get! (start + j) := by
  rw [byteArrayWordBE_eq]
  have h := getElem_toBE 32 (fromBE ((List.range 32).map (fun j => data.get! (start + j)))) j hj
  have hl := toBE_fromBE ((List.range 32).map (fun j => data.get! (start + j)))
  simp only [List.length_map, List.length_range] at hl
  simp only [hl, List.getElem_map, List.getElem_range] at h
  rw [← h]

open Compiler.CompilationModel.DenoteMemory in
/-- The physical source bytes `Contracts.copyBytes data` copies: byte `i` of `data`. -/
def dataByte (data : ByteArray) (i : Nat) : Byte :=
  ⟨(data.get! i).toNat, UInt8.toNat_lt _⟩

theorem copyBytes_run (data : ByteArray) (dest : Verity.Core.Uint256) (st : Verity.ContractState) :
    Contracts.copyBytes data dest st =
      .success () (st.copyPhysicalMemory (dataByte data) dest.val 0 data.size) :=
  rfl

open Compiler.CompilationModel.DenoteMemory in
/-- After copying `data` to `d`, the `data.size` physical bytes at `d` are `data`. -/
theorem slice_copyFrom_dataByte (m : Memory) (data : ByteArray) (d : Nat) :
    ((m.copyFrom (dataByte data) d 0 data.size).slice d data.size).map
      (fun b => UInt8.ofNat b.val) = data.data.toList := by
  apply List.ext_getElem (by simp [Memory.slice])
  intro k hk _
  simp only [Memory.slice, List.length_map, List.length_range] at hk
  simp only [Memory.slice, List.getElem_map, List.getElem_range]
  rw [Compiler.CompilationModel.InitCodeExecution.copyFrom_readByte_at m _ d 0 _ ⟨k, hk⟩]
  simp [dataByte, ByteArray.get!, getElem!_pos data.data k (show k < data.data.size from hk)]

open Compiler.Keccak.MemorySlice in
/-- `keccak256(dest, data.size)` after `copyBytes data dest` reads exactly `data`. -/
theorem bytesBE_copyBytes (data : ByteArray) (d : Nat) (st : Verity.ContractState)
    (hd : d + data.size ≤ 2 ^ 256) :
    (bytesBE (fun a => ((st.copyPhysicalMemory (dataByte data) d 0 data.size).memory a).val)
      d data.size).data.toList = data.data.toList := by
  rw [← slice_copyFrom_dataByte st.byteMemory data d]
  exact bytesBE_physical _ d data.size hd

/-! ## Word arithmetic -/

theorem ofNat_val (x : Verity.Core.Uint256) : Verity.Core.Uint256.ofNat x.val = x :=
  Verity.Core.Uint256.ext (Nat.mod_eq_of_lt x.isLt)

theorem val_ofNat_keccakBytes (l : List UInt8) :
    (Verity.Core.Uint256.ofNat (keccakBytes l)).val = keccakBytes l :=
  Nat.mod_eq_of_lt (keccakBytes_lt l)

theorem add_val (b : Verity.Core.Uint256) (c : Nat) (hc : c < 2 ^ 256) :
    (Verity.EVM.Uint256.add b (Verity.Core.Uint256.ofNat c)).val = (b.val + c) % 2 ^ 256 := by
  show (Verity.Core.Uint256.ofNat (b.val + (Verity.Core.Uint256.ofNat c).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.val_ofNat,
    Nat.mod_eq_of_lt (show c < Verity.Core.Uint256.modulus from hc)]
  rfl

theorem shr_val (n x : Verity.Core.Uint256) :
    (Verity.EVM.Uint256.shr n x).val = x.val / 2 ^ n.val := by
  show (Verity.Core.Uint256.ofNat (x.val >>> n.val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)

theorem shl_val (k : Nat) (hk : k ≤ 256) (x : Verity.Core.Uint256) :
    (Verity.EVM.Uint256.shl (Verity.Core.Uint256.ofNat k) x).val = x.val % 2 ^ (256 - k) * 2 ^ k := by
  show (Verity.Core.Uint256.ofNat (x.val <<< (Verity.Core.Uint256.ofNat k).val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, Verity.Core.Uint256.val_ofNat,
    Nat.mod_eq_of_lt (show k < Verity.Core.Uint256.modulus from
      Nat.lt_of_le_of_lt hk (by decide)), Nat.shiftLeft_eq]
  show x.val * 2 ^ k % 2 ^ 256 = _
  rw [show (2 : Nat) ^ 256 = 2 ^ (256 - k) * 2 ^ k by rw [← pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right]

/-- `a ||| b` is `a + b` when `a` is a multiple of `2^k` and `b < 2^k`. -/
theorem bitOr_val_of_lt (a b : Verity.Core.Uint256) (k q : Nat) (ha : a.val = q * 2 ^ k)
    (hb : b.val < 2 ^ k) : (Contracts.bitOr a b).val = a.val + b.val := by
  show (Verity.Core.Uint256.ofNat (Nat.lor a.val b.val)).val = _
  rw [Verity.Core.Uint256.val_ofNat, show Nat.lor a.val b.val = a.val ||| b.val from rfl, ha,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq, ← ha]
  apply Nat.mod_eq_of_lt
  have haw : a.val < 2 ^ 256 := a.isLt
  have hbw : b.val < 2 ^ 256 := b.isLt
  show a.val + b.val < 2 ^ 256
  rcases Nat.lt_or_ge 256 k with hk | hk
  · have hpow : 2 ^ 256 < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hk
    have hq : q = 0 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · exact h0
      · exfalso; rw [ha] at haw; nlinarith
    rw [ha, hq]; simpa using hbw
  · have hsplit : (2 : Nat) ^ 256 = 2 ^ (256 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hq : q < 2 ^ (256 - k) := by
      rw [ha, hsplit] at haw; exact Nat.lt_of_mul_lt_mul_right haw
    have h2 : (q + 1) * 2 ^ k ≤ 2 ^ (256 - k) * 2 ^ k := Nat.mul_le_mul_right _ hq
    rw [← hsplit] at h2
    rw [ha]; nlinarith

/-! ## Reads over physical memory

`mloadLive`, `keccak256Live` and a raw call's calldata (`evmCalldata`) read the word view
`memory`. In a `PhysicalMemory.Coherent` state, which every EDSL memory write produces, they
read the physical bytes `byteMemory`, at any offset. -/

open Compiler.CompilationModel.DenoteMemory Compiler.CompilationModel.PhysicalMemory

/-- `mload(o)` in a coherent state is the 32 physical bytes at `o`. -/
theorem mloadLive_physical (o : Verity.Core.Uint256) (s : Verity.ContractState)
    (h : Coherent s) :
    Contracts.mloadLive o s = .success (wordValue (s.byteMemory.readWord o.val)) s := by
  show Verity.ContractResult.success (s.memory o.val) s = _
  rw [h o.val]

/-- `keccak256(o, size)` in a coherent state hashes the `size` physical bytes at `o`. -/
theorem keccak256Live_physical (o size : Verity.Core.Uint256) (s : Verity.ContractState)
    (h : Coherent s) (ho : o.val + size.val ≤ 2 ^ 256) :
    Contracts.keccak256Live o size s =
      .success (Verity.Core.Uint256.ofNat (keccakBytes (physicalSlice s o.val size.val))) s := by
  have hmem : (fun a => (s.memory a).val) = fun a => (wordValue (s.byteMemory.readWord a)).val :=
    funext fun a => by rw [h a]
  show Verity.ContractResult.success (Verity.Core.Uint256.ofNat
    (Compiler.Keccak.MemorySlice.keccak (fun a => (s.memory a).val) o.val size.val)) s = _
  rw [hmem, keccak_eq_keccakBytes _ _ _ _ (bytesBE_physical _ _ _ ho)]
  rfl

/-- Byte `j` of calldata word `i` of a raw call from a coherent state is the physical byte
`o + 32 i + j` when it lies below `o + n`, and zero from `o + n` on: the callee receives
exactly the `n` physical bytes at `o`. -/
theorem evmCalldataWord_byte_physical (s : Verity.ContractState) (h : Coherent s)
    (o n i j : Nat) (hj : j < 32) :
    Contracts.evmCalldataWord s o n i / 256 ^ (31 - j) % 256 =
      if 32 * i + j < n then (s.byteMemory.readByte (o + 32 * i + j)).val else 0 := by
  have hpow : (256 : Nat) ^ (31 - j) = 2 ^ (8 * (31 - j)) := by rw [pow_mul]; norm_num
  have hdigit := digit_wordValue_readWord s.byteMemory (o + 32 * i) j hj
  rw [← h, hpow] at hdigit
  have hmin : Nat.min 32 (n - 32 * i) = Min.min (32 : Nat) (n - 32 * i) := rfl
  unfold Contracts.evmCalldataWord
  simp only [hpow, hmin]
  split
  · rw [digit_clearLow_keep _ _ _ (by omega), hdigit]
  · exact digit_clearLow_zero _ _ _ (by omega)

/-- A raw call's calldata has one word per started 32 bytes of `inSize`. -/
@[simp] theorem length_evmCalldata (s : Verity.ContractState) (o n : Verity.Core.Uint256) :
    (Contracts.evmCalldata s o n).length = (n.val + 31) / 32 := by
  simp [Contracts.evmCalldata]

end Contracts.ProofKit
