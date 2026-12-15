import Verity.Core.Model.Denote

/-! Kernel-checked lemmas for the closed raw-slice `return(offset, size)` transport
(`Compiler.ECM.SolidityReturnRawMemory`): the exact in-bounds slice, a zero size at any offset, and
the oversized (including wrapped) failure, for arbitrary argument expressions. The
argument-evaluation hypothesis is the caller's, as in
`DenoteExternalCodeCopy.executeByteReturnMemory_eq`: these lemmas state what the transport does with
the two evaluated words, so later proofs over dynamic expressions (a `sub(returndatasize(), 64)`
range) can reuse them. -/

namespace Compiler.CompilationModel.DenoteReturnRawMemory

open Denote

theorem module_beq_self :
    (Compiler.ECM.SolidityReturnRawMemory.module ==
      Compiler.ECM.SolidityReturnRawMemory.module) = true := by
  decide

/-- A zero size reads nothing and succeeds at any offset with exactly no bytes. -/
theorem executeByteReturnRawMemory_zero (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offsetExpr sizeExpr : Expr) (offset : Nat)
    (hargs : evalExprList oracle fields state [offsetExpr, sizeExpr] = some [offset, 0]) :
    executeByteReturnRawMemory oracle fields state
        Compiler.ECM.SolidityReturnRawMemory.module [offsetExpr, sizeExpr] =
      .ok (.stop { state with observedReturnBytes := some [], observedStop := false }) := by
  unfold executeByteReturnRawMemory
  simp only [hargs, module_beq_self, ite_true]
  simp
  rfl

/-- An in-bounds slice returns exactly the physical bytes in `[offset, offset + size)`. -/
theorem executeByteReturnRawMemory_slice (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offsetExpr sizeExpr : Expr) (offset size : Nat)
    (hargs : evalExprList oracle fields state [offsetExpr, sizeExpr] = some [offset, size])
    (hbound : offset + size ≤ yulMemoryCallRangeLimit) :
    executeByteReturnRawMemory oracle fields state
        Compiler.ECM.SolidityReturnRawMemory.module [offsetExpr, sizeExpr] =
      .ok (.stop { state with
        observedReturnBytes :=
          some ((List.range size).map fun index =>
            UInt8.ofNat (state.world.physicalByte (offset + index)).val)
        observedStop := false }) := by
  unfold executeByteReturnRawMemory
  simp only [hargs, module_beq_self, ite_true]
  by_cases h : size = 0
  · subst h
    simp
    rfl
  · have hover : ¬ yulMemoryCallRangeLimit < offset + size := Nat.not_lt.mpr hbound
    simp [hover]
    rfl

/-- A nonempty range beyond the memory bound is an exceptional halt with no return data; it is
never allocated, truncated into a success, or turned into an empty return. -/
theorem executeByteReturnRawMemory_oversized (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offsetExpr sizeExpr : Expr) (offset size : Nat)
    (hargs : evalExprList oracle fields state [offsetExpr, sizeExpr] = some [offset, size])
    (hsize : size ≠ 0) (hover : yulMemoryCallRangeLimit < offset + size) :
    executeByteReturnRawMemory oracle fields state
        Compiler.ECM.SolidityReturnRawMemory.module [offsetExpr, sizeExpr] =
      .ok (.revertWithData []) := by
  unfold executeByteReturnRawMemory
  simp only [hargs, module_beq_self, ite_true]
  simp [hsize, hover]
  rfl

/-- The wrapped size of `sub(returndatasize(), 64)` below 64 — `2^256 - 64 + n` for `n < 64` — is
far above the bound, so a short `returndatasize()` cannot become an empty success. -/
theorem executeByteReturnRawMemory_wrapped (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (offsetExpr sizeExpr : Expr) (offset : Nat) (n : Nat) (_hn : n < 64)
    (hargs : evalExprList oracle fields state [offsetExpr, sizeExpr] =
      some [offset, 2 ^ 256 - 64 + n]) :
    executeByteReturnRawMemory oracle fields state
        Compiler.ECM.SolidityReturnRawMemory.module [offsetExpr, sizeExpr] =
      .ok (.revertWithData []) := by
  have hpos : 0 < 2 ^ 256 - 64 := by decide
  have hsize : 2 ^ 256 - 64 + n ≠ 0 :=
    Nat.ne_of_gt (Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _))
  have hbig : yulMemoryCallRangeLimit < 2 ^ 256 - 64 := by decide
  have hle : 2 ^ 256 - 64 ≤ offset + (2 ^ 256 - 64 + n) := by
    have h₂ : 2 ^ 256 - 64 ≤ 2 ^ 256 - 64 + n := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_add_left _ offset) (Nat.add_le_add_left h₂ offset)
  exact executeByteReturnRawMemory_oversized oracle fields state offsetExpr sizeExpr offset _
    hargs hsize (Nat.lt_of_lt_of_le hbig hle)

end Compiler.CompilationModel.DenoteReturnRawMemory
