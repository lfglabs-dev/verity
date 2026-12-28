/-
Copyright (c) 2026 Verity Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Construct-Generic Immutable Byte-Offset Patching (`Compiler.SolcCert.Patch`).

Proves that patching `solc`-reported `immutableReferences` inside `[0, codeEndOffset)`
preserves the total bytecode length AND leaves every trailing byte at index `i ≥ codeEndOffset`
(the compiler-emitted CBOR/auxdata tail) strictly unchanged.
-/
import Compiler.SolcCert.Core

set_option autoImplicit false

namespace Compiler.SolcCert

/-- Overwrite `code` starting at `offset` with `bytes`. -/
def patchRange (code : List UInt8) (offset : Nat) (bytes : List UInt8) : List UInt8 :=
  code.take offset ++ bytes ++ code.drop (offset + bytes.length)

/-- Patching a valid in-bounds range preserves total bytecode length. -/
theorem patchRange_length (code : List UInt8) (offset : Nat) (bytes : List UInt8)
    (h : offset + bytes.length ≤ code.length) :
    (patchRange code offset bytes).length = code.length := by
  unfold patchRange
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- Patching a range ending at `≤ codeEndOffset` preserves every byte at `i ≥ codeEndOffset`. -/
theorem patchRange_drop_codeEnd (code : List UInt8) (offset : Nat) (bytes : List UInt8)
    (codeEndOffset : Nat)
    (hEnd : codeEndOffset ≤ code.length)
    (h : offset + bytes.length ≤ codeEndOffset) :
    (patchRange code offset bytes).drop codeEndOffset = code.drop codeEndOffset := by
  unfold patchRange
  have h1 : (code.take offset ++ bytes).length ≤ codeEndOffset := by
    simp only [List.length_append, List.length_take]
    omega
  rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append, List.drop_drop]
  simp only [List.length_append, List.length_take]
  congr 1
  omega

/-- Patch a sequence of `(ImmutableRef, valueBytes)` pairs into `code`. -/
def patchImmutables (code : List UInt8) : List (ImmutableRef × List UInt8) → List UInt8
  | [] => code
  | (ref, bytes) :: rest =>
      if bytes.length == ref.length then
        patchImmutables (patchRange code ref.offset bytes) rest
      else
        patchImmutables code rest

/-- Well-formed immutable assignment: every patch lies in `[0, codeEndOffset)` and matches `ref.length`. -/
def ValidPatchList (codeEndOffset : Nat) (patches : List (ImmutableRef × List UInt8)) : Prop :=
  ∀ p ∈ patches, p.2.length = p.1.length ∧ p.1.offset + p.1.length ≤ codeEndOffset

/-- Applying any valid `patchImmutables` list preserves total bytecode length. -/
theorem patchImmutables_length (code : List UInt8) (codeEndOffset : Nat)
    (patches : List (ImmutableRef × List UInt8))
    (hEnd : codeEndOffset ≤ code.length)
    (hValid : ValidPatchList codeEndOffset patches) :
    (patchImmutables code patches).length = code.length := by
  induction patches generalizing code with
  | nil => rfl
  | cons hd tl ih =>
      unfold patchImmutables
      obtain ⟨hLen, hBound⟩ := hValid hd (List.mem_cons_self ..)
      have hTail : ValidPatchList codeEndOffset tl :=
        fun p hp => hValid p (List.mem_cons_of_mem _ hp)
      have hbeq : (hd.2.length == hd.1.length) = true := by
        simp [hLen]
      simp only [hbeq, ↓reduceIte]
      have hPLen : (patchRange code hd.1.offset hd.2).length = code.length :=
        patchRange_length code hd.1.offset hd.2 (by omega)
      rw [ih (patchRange code hd.1.offset hd.2) (by omega) hTail, hPLen]

/-- Applying any valid `patchImmutables` list leaves the compiler's CBOR/auxdata tail
    (`code.drop codeEndOffset`) **byte-for-byte unchanged**. -/
theorem patchImmutables_preserves_tail (code : List UInt8) (codeEndOffset : Nat)
    (patches : List (ImmutableRef × List UInt8))
    (hEnd : codeEndOffset ≤ code.length)
    (hValid : ValidPatchList codeEndOffset patches) :
    (patchImmutables code patches).drop codeEndOffset = code.drop codeEndOffset := by
  induction patches generalizing code with
  | nil => rfl
  | cons hd tl ih =>
      unfold patchImmutables
      obtain ⟨hLen, hBound⟩ := hValid hd (List.mem_cons_self ..)
      have hTail : ValidPatchList codeEndOffset tl :=
        fun p hp => hValid p (List.mem_cons_of_mem _ hp)
      have hbeq : (hd.2.length == hd.1.length) = true := by
        simp [hLen]
      simp only [hbeq, ↓reduceIte]
      have hPLen : (patchRange code hd.1.offset hd.2).length = code.length :=
        patchRange_length code hd.1.offset hd.2 (by omega)
      rw [ih (patchRange code hd.1.offset hd.2) (by omega) hTail,
          patchRange_drop_codeEnd code hd.1.offset hd.2 codeEndOffset hEnd (by omega)]

end Compiler.SolcCert
