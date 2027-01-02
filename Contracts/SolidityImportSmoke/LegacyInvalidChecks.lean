import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Verity.Core.Model.DenoteFunctionCalls

/-! Kernel proofs and smoke checks for the closed `INVALID` (`0xfe`) halt transport
and its Solidity 0.7.6 `assert(cond)` witness. -/
namespace Contracts.SolidityImportSmoke.LegacyInvalidChecks
open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteFunctionCalls
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_import legacyAssert from "Contracts/SolidityImportSmoke" entry "LegacyAssertInvalid.sol"
  using { solc := "0.7.6+commit.7338295f", evmVersion := "istanbul",
          viaIR := false, optimizerRuns := none, bytecodeHash := "ipfs" }
  contract LegacyAssertInvalid
  function assertGe(uint256, uint256)
  function helperAssert(uint256, uint256)
  function helperWriteAssert(uint256)
  function requireThenAssert(uint256, uint256)
  function assertThenRequire(uint256, uint256)
  function viewAssert(uint256)
  function modifierAssert(uint256)
  function modifierHelperAssert(uint256)
  function sideEffectAssert(uint256)
  function shortCircuitOrAssert(bool, uint256)
  function shortCircuitAndAssert(bool, uint256)

#guard legacyAssert.report.functions.map (fun f => (f.function, f.denoteCovered)) ==
  [("assertGe", true), ("helperAssert", true), ("helperWriteAssert", true),
   ("requireThenAssert", true), ("assertThenRequire", true), ("viewAssert", true),
   ("modifierAssert", true), ("modifierHelperAssert", true), ("sideEffectAssert", true),
   ("shortCircuitOrAssert", true), ("shortCircuitAndAssert", true)]

/-- The canonical closed `INVALID` module passes its metadata identity check. -/
theorem solidityInvalid_beq_self :
    (Compiler.ECM.SolidityInvalid.module == Compiler.ECM.SolidityInvalid.module) = true := rfl

/-- `SolidityInvalid.module` halts with `.invalid`, distinct from `.revertWithData []`. -/
theorem solidityInvalid_exec_eq (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) :
    execStmt oracle fields state (.ecm Compiler.ECM.SolidityInvalid.module []) = .invalid := by
  simp only [execStmt, Compiler.ECM.SolidityInvalid.module]
  rfl

/-- Malformed arguments fail closed as payload-free `.revert`. -/
theorem solidityInvalid_rejects_args (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (arg : Expr) (args : List Expr) :
    execStmt oracle fields state (.ecm Compiler.ECM.SolidityInvalid.module (arg :: args)) =
      .revert := by
  simp [execStmt, Compiler.ECM.SolidityInvalid.module]

/-- No statement after `INVALID` executes. -/
theorem solidityInvalid_no_continuation (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (tail : List Stmt) :
    execStmtList oracle fields state (.ecm Compiler.ECM.SolidityInvalid.module [] :: tail) =
      .invalid := by
  simp only [execStmtList, solidityInvalid_exec_eq]

/-- `execStmtWithCalls` also halts with `.invalid` without journaling an external call. -/
theorem solidityInvalid_execWithCalls_eq (env : CallEnv) (fields : List Field)
    (state : DenoteState) :
    execStmtWithCalls env fields state (.ecm Compiler.ECM.SolidityInvalid.module []) = .invalid := by
  simp only [execStmtWithCalls, execStmt, Compiler.ECM.SolidityInvalid.module]
  rfl

/-- Code generation emits the EVM `invalid()` instruction itself. -/
theorem solidityInvalid_compile_eq :
    Compiler.ECM.SolidityInvalid.compile [] = .ok [.exprStmt (.call "invalid" [])] := rfl

private def runLegacy (name : String) (args : List Nat) (slot0 : Nat := 0) :
    Option (Bool × Bool × Option (List UInt8) × List Nat) := do
  let fn ← legacyAssert.model.functions.find? (·.name == name)
  let world := Verity.defaultState.writePhysicalSlot 0 (Verity.Core.Uint256.ofNat slot0)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args }
  let r := denoteFunction Differential.oracle legacyAssert.model fn tx world
  return (r.success, r.invalid, r.revertData, r.returnWords)

private def runLegacyWithFloor (name : String) (args : List Nat) (slot0 : Nat := 0) :
    Option (Bool × Bool × Option (List UInt8) × List Nat × Nat) := do
  let fn ← legacyAssert.model.functions.find? (·.name == name)
  let world := Verity.defaultState.writePhysicalSlot 0 (Verity.Core.Uint256.ofNat slot0)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args }
  let r := denoteFunction Differential.oracle legacyAssert.model fn tx world
  return (r.success, r.invalid, r.revertData, r.returnWords, r.finalStorage 0)

private def callEnv : CallEnv :=
  { oracle := Differential.oracle, adversary := echoAdversary, resolve := fun _ => none }

private def isEmptyFailure : Compiler.CompilationModel.DenoteExternalCalls.ExternalCallResult → Bool
  | .failure [] => true
  | _ => false

private def runLegacyWithCalls (name : String) (args : List Nat) (slot0 : Nat := 0) :
    Option (Bool × Bool × Nat × Bool × Nat) := do
  let fn ← legacyAssert.model.functions.find? (·.name == name)
  let world := Verity.defaultState.writePhysicalSlot 0 (Verity.Core.Uint256.ofNat slot0)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args }
  let r := denoteFunctionWithCalls callEnv legacyAssert.model fn tx world
  let exec := executeFunctionWithCalls callEnv legacyAssert.model fn tx world
  return (r.success, r.invalid, r.finalStorage 0, isEmptyFailure exec.result, exec.world.calls.length)

private def runSyntheticInvalidAfterWrite (slot0 : Nat) :
    Bool × Bool × Nat × Bool × Bool × Nat :=
  let fn : FunctionSpec :=
    { name := "syntheticInvalid", params := [], returnType := none, returns := [],
      body := [.ite (.literal 0) [] [.ecm Compiler.ECM.SolidityInvalid.module []],
               .setStorage "floor" (.literal 77), .stop] }
  let world := Verity.defaultState.writePhysicalSlot 0 (Verity.Core.Uint256.ofNat slot0)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args := [] }
  let r := denoteFunctionWithCalls callEnv legacyAssert.model fn tx world
  let exec := executeFunctionWithCalls callEnv legacyAssert.model fn tx world
  (r.success, r.invalid, r.finalStorage 0, isEmptyFailure exec.result, exec.invalid,
    exec.world.calls.length)

-- Passing, `INVALID` (`0xfe`), `Error("zero")` (`0xfd`), and empty `REVERT` (`0xfd`) stay distinct.
#guard runLegacy "assertGe" [5, 3] == some (true, false, none, [2])
#guard runLegacy "assertGe" [2, 3] == some (false, true, none, [])
#guard runLegacy "helperAssert" [2, 3] == some (false, true, none, [])
#guard runLegacy "requireThenAssert" [0, 0] ==
  some (false, false, some (Denote.errorStringBytes "zero"), [])
#guard runLegacy "requireThenAssert" [2, 5] == some (false, true, none, [])
#guard runLegacy "assertThenRequire" [1, 2] == some (false, true, none, [])
#guard runLegacy "assertThenRequire" [2, 0] == some (false, false, some [], [])
#guard runLegacy "viewAssert" [9] 10 == some (false, true, none, [])
#guard runLegacy "viewAssert" [12] 10 == some (true, false, none, [2])
-- Pre-body and post-body modifier `assert` halt with `INVALID` and roll back state writes.
#guard runLegacyWithFloor "modifierAssert" [0] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "modifierAssert" [5] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "modifierAssert" [12] 10 == some (true, false, none, [12], 12)
-- Helper storage write + failing `assert`, modifier-called helper, side-effecting and short-circuit conditions.
#guard runLegacyWithFloor "helperWriteAssert" [5] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "helperWriteAssert" [14] 10 == some (true, false, none, [14], 14)
#guard runLegacyWithFloor "modifierHelperAssert" [4] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "modifierHelperAssert" [15] 10 == some (true, false, none, [15], 15)
#guard runLegacyWithFloor "sideEffectAssert" [3] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "sideEffectAssert" [16] 10 == some (true, false, none, [16], 16)
#guard runLegacyWithFloor "shortCircuitOrAssert" [1, 3] 10 == some (true, false, none, [10], 10)
#guard runLegacyWithFloor "shortCircuitOrAssert" [0, 3] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "shortCircuitOrAssert" [0, 17] 10 == some (true, false, none, [17], 17)
#guard runLegacyWithFloor "shortCircuitAndAssert" [0, 18] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "shortCircuitAndAssert" [1, 3] 10 == some (false, true, none, [], 10)
#guard runLegacyWithFloor "shortCircuitAndAssert" [1, 18] 10 == some (true, false, none, [18], 18)
-- `denoteFunctionWithCalls` / `executeFunctionWithCalls` halt on `INVALID` without journaling a call or keeping writes.
#guard runLegacyWithCalls "assertGe" [2, 3] 10 == some (false, true, 10, true, 0)
#guard runLegacyWithCalls "assertGe" [5, 3] 10 == some (true, false, 10, false, 0)
#guard runLegacyWithCalls "modifierAssert" [5] 10 == some (false, true, 10, true, 0)
#guard runLegacyWithCalls "helperWriteAssert" [5] 10 == some (false, true, 10, true, 0)
#guard runSyntheticInvalidAfterWrite 10 == (false, true, 10, true, true, 0)

end Contracts.SolidityImportSmoke.LegacyInvalidChecks
