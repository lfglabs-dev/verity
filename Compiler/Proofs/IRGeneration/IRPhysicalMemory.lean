import Compiler.Proofs.IRGeneration.KeccakMemorySliceBridge
import Compiler.Keccak.PhysicalSlice
import Verity.Core.Model.InitCodeExecution

/-!
# Proof-IR memory reads over physical bytes

The proof IR writes memory physically: `mstore` (`IRState.writePhysicalMemoryValue`),
`calldatacopy` and `returndatacopy` (`IRState.copyPhysicalMemory`) update the byte carrier
`IRState.byteMemory` and recompute the word view `IRState.memory` from it. In such a
`Coherent` state the IR's readers see the physical bytes at any offset, aligned or not:

- `evalIRCall_mload_physical`: `mload(o)` is the 32 physical bytes at `o`;
- `abstractKeccakMemorySlice_physical`, `evalIRCall_keccak256_physical`: `keccak256(o, n)`
  hashes the `n` physical bytes at `o` (`irPhysicalSlice`);
- `copyPhysicalMemory_byte_at` / `_outside`, `irPhysicalSlice_copyPhysicalMemory_at`: a copy
  places exactly its source bytes and preserves every other byte.

These mirror the EDSL's `Contracts.ProofKit.mloadLive_physical` and
`keccak256Live_physical`.
-/

namespace Compiler.Proofs.IRGeneration.IRPhysicalMemory

open Compiler.CompilationModel.DenoteMemory
open Compiler.Keccak.MemorySlice
open Compiler.Yul

/-- The IR word view is the word view of the physical bytes. -/
def Coherent (s : IRState) : Prop :=
  ∀ offset, s.memory offset = (wordValue (s.byteMemory.readWord offset)).val

theorem installPhysicalMemory_coherent (s : IRState) (m : Memory) :
    Coherent (s.installPhysicalMemory m) :=
  fun _ => rfl

theorem writePhysicalMemoryValue_coherent (s : IRState) (offset value : Nat) :
    Coherent (s.writePhysicalMemoryValue offset value) :=
  installPhysicalMemory_coherent _ _

theorem copyPhysicalMemory_coherent (s : IRState) (source : Nat → Byte)
    (destOffset sourceOffset size : Nat) :
    Coherent (s.copyPhysicalMemory source destOffset sourceOffset size) :=
  installPhysicalMemory_coherent _ _

/-- Fresh memory (all zero words, no bytes) is coherent. -/
theorem initial_coherent (sender : Nat) : Coherent (IRState.initial sender) := by
  intro offset
  have hword : Memory.empty.readWord offset = valueWord (Verity.Core.Uint256.ofNat 0) := by
    funext index
    apply Fin.ext
    simp [Memory.readWord, Memory.empty, Memory.readByte, valueWord, zeroByte]
  show 0 = (wordValue (Memory.empty.readWord offset)).val
  rw [hword, wordValue_valueWord]
  rfl

/-- `mload(o)` in a coherent state is the 32 physical bytes at `o`. -/
theorem evalIRCall_mload_physical (s : IRState) (h : Coherent s) (e : YulExpr) (o : Nat)
    (he : evalIRExpr s e = some o) :
    evalIRCall s "mload" [e] = some (wordValue (s.byteMemory.readWord o)).val := by
  simp [evalIRCall_mload_singleton, he, h o]

/-- The `n` physical bytes at `o`, as `keccakBytes` hashes them. -/
def irPhysicalSlice (s : IRState) (o n : Nat) : List UInt8 :=
  (s.byteMemory.slice o n).map fun b => UInt8.ofNat b.val

@[simp] theorem length_irPhysicalSlice (s : IRState) (o n : Nat) :
    (irPhysicalSlice s o n).length = n := by
  simp [irPhysicalSlice, Memory.slice]

/-- The IR's `keccak256` model over a coherent word view hashes the physical bytes. -/
theorem abstractKeccakMemorySlice_physical (s : IRState) (h : Coherent s) (o n : Nat)
    (ho : o + n ≤ 2 ^ 256) :
    abstractKeccakMemorySlice s.memory o n = keccakBytes (irPhysicalSlice s o n) := by
  have hmem : s.memory = fun a => (wordValue (s.byteMemory.readWord a)).val := funext h
  rw [abstractKeccakMemorySlice_eq_memorySlice, hmem]
  exact keccak_eq_keccakBytes _ _ _ _ (bytesBE_physical _ _ _ ho)

/-- `keccak256(o, n)` in a coherent state hashes the `n` physical bytes at `o`. -/
theorem evalIRCall_keccak256_physical (s : IRState) (h : Coherent s) (eo en : YulExpr)
    (o n : Nat) (heo : evalIRExpr s eo = some o) (hen : evalIRExpr s en = some n)
    (ho : o + n ≤ 2 ^ 256) :
    evalIRCall s "keccak256" [eo, en] = some (keccakBytes (irPhysicalSlice s o n)) := by
  rw [← abstractKeccakMemorySlice_physical s h o n ho]
  simp [evalIRCall, evalIRExprs, heo, hen]

/-- A copy places source byte `sourceOffset + i` at `destOffset + i`. -/
theorem copyPhysicalMemory_byte_at (s : IRState) (source : Nat → Byte)
    (destOffset sourceOffset size : Nat) (index : Fin size) :
    (s.copyPhysicalMemory source destOffset sourceOffset size).byteMemory.readByte
      (destOffset + index) = source (sourceOffset + index) :=
  Compiler.CompilationModel.InitCodeExecution.copyFrom_readByte_at _ _ _ _ _ index

/-- A copy preserves every physical byte outside its destination. -/
theorem copyPhysicalMemory_byte_outside (s : IRState) (source : Nat → Byte)
    (destOffset sourceOffset size address : Nat)
    (outside : address < destOffset ∨ destOffset + size ≤ address) :
    (s.copyPhysicalMemory source destOffset sourceOffset size).byteMemory.readByte address =
      s.byteMemory.readByte address :=
  Compiler.CompilationModel.InitCodeExecution.copyFrom_readByte_outside _ _ _ _ _ _ outside

/-- After a copy, the `size` physical bytes at `destOffset` are the source bytes. -/
theorem irPhysicalSlice_copyPhysicalMemory_at (s : IRState) (source : Nat → Byte)
    (destOffset sourceOffset size : Nat) :
    irPhysicalSlice (s.copyPhysicalMemory source destOffset sourceOffset size) destOffset size =
      (List.range size).map fun i => UInt8.ofNat (source (sourceOffset + i)).val := by
  unfold irPhysicalSlice Memory.slice
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hbyte := copyPhysicalMemory_byte_at s source destOffset sourceOffset size
    ⟨i, List.mem_range.mp hi⟩
  simp only [Function.comp_apply, hbyte]

end Compiler.Proofs.IRGeneration.IRPhysicalMemory
