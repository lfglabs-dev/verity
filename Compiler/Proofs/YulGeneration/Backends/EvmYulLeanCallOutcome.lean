import Compiler.Proofs.IRGeneration.SourceSemantics
import EvmYul.Yul.Interpreter

/-!
# External-call outcome bridge

This module projects the actual `EvmYul.Yul.finishChildCallOutcome` result and
states conditional correspondences with source receipts. It deliberately stops
at the child result: relating an arbitrary source oracle receipt to the executed
foreign contract requires a caller-supplied foreign-code specification.
-/

namespace Compiler.Proofs.YulGeneration.Backends

open Compiler.CompilationModel
open Compiler.Proofs.IRGeneration

/-- Success and exact EIP-211 returndata projected from a native call result. -/
structure NativeCallOutcome where
  succeeded : Bool
  returndata : List UInt8
  deriving DecidableEq

/-- Project the observable returned by a native call-family primitive. -/
def observeNativeCallOutcome :
    Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Yul.Ast.Literal) →
      Option NativeCallOutcome
  | .ok (state, [flag]) =>
      some {
        succeeded := flag != 0
        returndata := state.toMachineState.returnData.data.toList }
  | _ => none

/-- ABI-word bytes used to relate successful source receipts to native returndata. -/
def externalCallReturnBytes (outcome : SourceSemantics.ExternalCallOutcome) :
    List UInt8 :=
  (outcome.returnValues.map SourceSemantics.wordNormalize).flatMap
    Denote.wordBytes

/-- A native successful child result exposes the child's complete return buffer. -/
theorem observe_finishChildCallOutcome_success
    (parent child : EvmYul.SharedState .Yul)
    (parentVars childVars : EvmYul.Yul.VarStore)
    (outOffset outSize : EvmYul.UInt256) (value : α) :
    observeNativeCallOutcome
      (EvmYul.Yul.finishChildCallOutcome (.Ok parent parentVars) parentVars
        outOffset outSize (.ok (.Ok child childVars, value))) =
      some { succeeded := true, returndata := child.H_return.data.toList } := by
  rfl

/-- A native reverted child exposes the failure flag and complete revert buffer. -/
theorem observe_finishChildCallOutcome_revert
    (parent : EvmYul.SharedState .Yul) (parentVars : EvmYul.Yul.VarStore)
    (outOffset outSize : EvmYul.UInt256) (data : ByteArray) :
    observeNativeCallOutcome
      (EvmYul.Yul.finishChildCallOutcome (.Ok parent parentVars) parentVars
        outOffset outSize
        (.error (.Revert data) :
          Except EvmYul.Yul.Exception (EvmYul.Yul.State × Unit))) =
      some { succeeded := false, returndata := data.data.toList } := by
  rfl

/-- A failed source receipt and a native reverted child expose the same bytes. -/
theorem failedExternalCallOutcome_matches_native_revert
    (outcome : SourceSemantics.ExternalCallOutcome)
    (world : Verity.ContractState)
    (parent : EvmYul.SharedState .Yul) (parentVars : EvmYul.Yul.VarStore)
    (outOffset outSize : EvmYul.UInt256)
    (hFailed : outcome.succeeded = false) :
    (SourceSemantics.returndataAfterCall outcome world).rawReturndata =
        some outcome.revertData ∧
      observeNativeCallOutcome
        (EvmYul.Yul.finishChildCallOutcome (.Ok parent parentVars) parentVars
          outOffset outSize
          (.error (.Revert ⟨outcome.revertData.toArray⟩) :
            Except EvmYul.Yul.Exception (EvmYul.Yul.State × Unit))) =
        some { succeeded := false, returndata := outcome.revertData } := by
  constructor
  · simp [SourceSemantics.returndataAfterCall, hFailed]
  · simpa using observe_finishChildCallOutcome_revert parent parentVars
      outOffset outSize ⟨outcome.revertData.toArray⟩

/-- A successful receipt matches a native child's ABI-word return buffer. -/
theorem successfulExternalCallOutcome_matches_native_return
    (outcome : SourceSemantics.ExternalCallOutcome)
    (world : Verity.ContractState)
    (parent child : EvmYul.SharedState .Yul)
    (parentVars childVars : EvmYul.Yul.VarStore)
    (outOffset outSize : EvmYul.UInt256) (value : α)
    (hSucceeded : outcome.succeeded = true)
    (hReturn : child.H_return.data.toList = externalCallReturnBytes outcome) :
    (SourceSemantics.returndataAfterCall outcome world).returndata =
        outcome.returnValues.map SourceSemantics.wordNormalize ∧
      (SourceSemantics.returndataAfterCall outcome world).rawReturndata = none ∧
      observeNativeCallOutcome
        (EvmYul.Yul.finishChildCallOutcome (.Ok parent parentVars) parentVars
          outOffset outSize (.ok (.Ok child childVars, value))) =
        some { succeeded := true, returndata := externalCallReturnBytes outcome } := by
  exact ⟨rfl, by simp [SourceSemantics.returndataAfterCall, hSucceeded],
    (observe_finishChildCallOutcome_success parent child parentVars childVars
      outOffset outSize value).trans (by simp [hReturn])⟩

end Compiler.Proofs.YulGeneration.Backends
