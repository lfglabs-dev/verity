import VeritySolidCore.Direct.Bytes.AbiEncode
import VeritySolidCore.Core.StmtSteps

/-!
# SolidCore `Runtime` memory-cell helpers (`ScMemory`)

Helpers for SolidCore's `Runtime` memory cells and local bindings:
- `allocMemory` read/frame lemmas (`loadMemory?_allocMemory_same`, `loadMemory?_allocMemory_other`,
  `state_allocMemory`, `locals_allocMemory`, `nextMemory_allocMemory`).
- `derefMemoryValue` and `derefMemoryValueDeep` on words, bytes, and memory references.
- `declareMemoryLocal` for `bytes` locals (`declareMemoryLocal_bytes`,
  `declareMemoryLocal_bytes_lookup`).
- Frame lemmas for `declareLocal` and `assignLocalRaw?` on `loadMemory?`.
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-! ## `Runtime.allocMemory` and `loadMemory?` -/

/-- Loading the newly allocated memory cell returns the stored value. -/
theorem loadMemory?_allocMemory_same (rt : Runtime) (v : Value) :
    (rt.allocMemory v).1.loadMemory? rt.nextMemory = some v := by
  simp [Runtime.allocMemory, Runtime.loadMemory?, MemoryMap.lookup?, MemoryMap.insertLoop]

/-- Loading any memory cell other than `rt.nextMemory` is unaffected by `allocMemory`. -/
theorem loadMemory?_allocMemory_other (rt : Runtime) (v : Value) {id : Nat}
    (hne : id ≠ rt.nextMemory) :
    (rt.allocMemory v).1.loadMemory? id = rt.loadMemory? id := by
  simp [Runtime.allocMemory, Runtime.loadMemory?, MemoryMap.lookup?, MemoryMap.insertLoop,
    Std.HashMap.getElem?_insert, beq_iff_eq, hne.symm]

/-- `allocMemory` does not modify `rt.state`. -/
theorem state_allocMemory (rt : Runtime) (v : Value) :
    (rt.allocMemory v).1.state = rt.state := rfl

/-- `allocMemory` does not modify `rt.locals`. -/
theorem locals_allocMemory (rt : Runtime) (v : Value) :
    (rt.allocMemory v).1.locals = rt.locals := rfl

/-- `allocMemory` returns `Value.memoryRef rt.nextMemory`. -/
theorem ref_allocMemory (rt : Runtime) (v : Value) :
    (rt.allocMemory v).2 = Value.memoryRef rt.nextMemory := rfl

/-- `allocMemory` increments `nextMemory` by 1. -/
theorem nextMemory_allocMemory (rt : Runtime) (v : Value) :
    (rt.allocMemory v).1.nextMemory = rt.nextMemory + 1 := rfl

/-! ## `Runtime.derefMemoryValue` and `derefMemoryValueDeep` -/

/-- Dereferencing a `Value.word` is the identity. -/
theorem derefMemoryValue_word (rt : Runtime) (w : Word) :
    rt.derefMemoryValue (Value.word w) = .ok (Value.word w) := rfl

/-- Dereferencing a `Value.bytes` is the identity. -/
theorem derefMemoryValue_bytes (rt : Runtime) (bs : List Byte) :
    rt.derefMemoryValue (Value.bytes bs) = .ok (Value.bytes bs) := rfl

/-- Dereferencing a `Value.memoryRef id` loads cell `id` when present. -/
theorem derefMemoryValue_memoryRef (rt : Runtime) {id : Nat} {v : Value}
    (h : rt.loadMemory? id = some v) :
    rt.derefMemoryValue (Value.memoryRef id) = .ok v := by
  simp [Runtime.derefMemoryValue, h]

/-- Deep-dereferencing a `Value.word` is the identity. -/
theorem derefMemoryValueDeep_word (rt : Runtime) (w : Word) :
    rt.derefMemoryValueDeep (Value.word w) = .ok (Value.word w) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

/-- Deep-dereferencing a `Value.bytes` is the identity. -/
theorem derefMemoryValueDeep_bytes (rt : Runtime) (bs : List Byte) :
    rt.derefMemoryValueDeep (Value.bytes bs) = .ok (Value.bytes bs) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

/-- Deep-dereferencing a `Value.memoryRef id` pointing to `Value.bytes bs` returns `Value.bytes bs`
    whenever `rt.nextMemory ≥ 1`. -/
theorem derefMemoryValueDeep_memoryRef_bytes (rt : Runtime) {id : Nat} {bs : List Byte}
    (h : rt.loadMemory? id = some (Value.bytes bs)) (hnm : 1 ≤ rt.nextMemory) :
    rt.derefMemoryValueDeep (Value.memoryRef id) = .ok (Value.bytes bs) := by
  obtain ⟨k, hk⟩ : ∃ k, rt.nextMemory = k + 1 := ⟨rt.nextMemory - 1, by omega⟩
  unfold Runtime.derefMemoryValueDeep
  rw [hk]
  simp [Runtime.derefMemoryValueWithFuel, h]

/-! ## `Runtime.declareMemoryLocal` for `bytes` -/

/-- `Runtime.declareLocal` preserves `loadMemory?` at every address. -/
theorem loadMemory?_declareLocal (rt : Runtime) (name : String) (v : Value) (id : Nat) :
    (rt.declareLocal name v).loadMemory? id = rt.loadMemory? id := rfl

/-- `Runtime.declareMemoryLocal` for `Ty.bytesCalldata` and `Value.bytes bs` allocates a fresh
    cell `id = rt.nextMemory` storing `Value.bytes bs` and binds `name` to `Value.memoryRef id`. -/
theorem declareMemoryLocal_bytes (rt : Runtime) (name : String) (bs : List Byte) :
    rt.declareMemoryLocal Ty.bytesCalldata name (Value.bytes bs) =
      some ((rt.allocMemory (Value.bytes bs)).1.declareLocal name
        (Value.memoryRef rt.nextMemory)) := by
  simp [Runtime.declareMemoryLocal, Ty.coerceValue?, Runtime.memoryStoredValue,
    Runtime.allocMemory]

/-- Looking up a freshly declared `bytes` memory local yields `Value.memoryRef rt.nextMemory`,
    which dereferences to `Value.bytes bs` while preserving `rt.state`. -/
theorem declareMemoryLocal_bytes_lookup (rt : Runtime) (name : String) (bs : List Byte) :
    let rt' := (rt.allocMemory (Value.bytes bs)).1.declareLocal name
      (Value.memoryRef rt.nextMemory)
    rt'.loadMemory? rt.nextMemory = some (Value.bytes bs) ∧
      rt'.state = rt.state ∧
      rt'.derefMemoryValue (Value.memoryRef rt.nextMemory) = .ok (Value.bytes bs) := by
  have hload : ((rt.allocMemory (Value.bytes bs)).1.declareLocal name
      (Value.memoryRef rt.nextMemory)).loadMemory? rt.nextMemory =
      some (Value.bytes bs) := by
    rw [loadMemory?_declareLocal]
    exact loadMemory?_allocMemory_same rt (Value.bytes bs)
  exact ⟨hload, rfl, derefMemoryValue_memoryRef _ hload⟩

/-- `Runtime.assignLocalRaw?` preserves `loadMemory?` when it succeeds. -/
theorem loadMemory?_assignLocalRaw? {rt rt' : Runtime} {name : String} {v : Value}
    (h : rt.assignLocalRaw? name v = some rt') (id : Nat) :
    rt'.loadMemory? id = rt.loadMemory? id := by
  unfold Runtime.assignLocalRaw? at h
  cases ha : rt.locals.assign? name v with
  | none => simp [ha] at h
  | some locals' =>
      simp only [ha, Option.some.injEq] at h
      subst h; rfl

end VeritySolidCore.Direct.Bytes
