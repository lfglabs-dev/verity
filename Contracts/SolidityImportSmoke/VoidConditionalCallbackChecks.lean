import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

namespace SolidityImportSmoke.VoidConditionalCallbackChecks
open Compiler.CompilationModel Denote SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "VoidConditionalCallback.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract VoidConditionalCallbackFixture

#guard !imported.report.hasUnsupported

private def oracle : DenoteOracle := Differential.oracle

private def writeCall (name : String) (args : List Nat) (world : Verity.ContractState) :
    Option (Bool × List UInt8 × Verity.ContractState) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let tx : DenoteTransaction :=
    { sender := 5, thisAddress := 3, msgValue := 0, functionSelector := 0, args }
  let w := withTransactionContext world tx
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody oracle (effectiveFields imported.model) w bindings fn.body
      imported.model.errors with
  | .ok r => some (r.success, r.data, r.world)
  | .error _ => none

private def readCall (name : String) (args : List Nat) (world : Verity.ContractState) :
    Option (List Nat) := do
  let fn ← imported.model.functions.find? (·.name == name)
  let bindings ← bindExternalParams 0 fn.bindingParams args
  runFunction oracle imported.model name world bindings

-- The condition is evaluated exactly once; the true branch runs and the false branch does not.
#guard (do
  let (ok, _, w1) ← writeCall "ternaryCall" [] Verity.defaultState
  guard ok
  guard (readCall "counter" [] w1 == some [3] &&
    readCall "condCalls" [] w1 == some [1])
  return true) == some true

-- The false branch runs exactly when the condition is false, still evaluating it once.
#guard (do
  let (_, _, w0) ← writeCall "setCounter" [5] Verity.defaultState
  let (ok, _, w1) ← writeCall "ternaryCall" [] w0
  guard ok
  guard (readCall "counter" [] w1 == some [15] &&
    readCall "condCalls" [] w1 == some [1])
  return true) == some true

-- A branch containing a loop runs only when selected and commits its state changes.
#guard (do
  let (ok, _, w1) ← writeCall "chooseLoop" [1, 4] Verity.defaultState
  guard ok
  guard (readCall "counter" [] w1 == some [6])
  return true) == some true

-- A branch containing a revert bubbles its error bytes and commits nothing.
#guard (do
  let (_, _, w0) ← writeCall "setCounter" [11] Verity.defaultState
  let (ok, data, w1) ← writeCall "chooseLoop" [0, 4] w0
  guard (!ok && data.length == 4)
  guard (readCall "counter" [] w1 == some [11])
  return true) == some true

-- Function-valued callback argument: selecting the true branch applies addOne to 0..n-1 and never
-- applies addTwo, and vice versa.
#guard (do
  let (ok, _, w1) ← writeCall "chooseCallback" [1, 3] Verity.defaultState
  guard ok
  guard (readCall "counter" [] w1 == some [6])
  return true) == some true
#guard (do
  let (ok, _, w1) ← writeCall "chooseCallback" [0, 3] Verity.defaultState
  guard ok
  guard (readCall "counter" [] w1 == some [9])
  return true) == some true

end SolidityImportSmoke.VoidConditionalCallbackChecks
