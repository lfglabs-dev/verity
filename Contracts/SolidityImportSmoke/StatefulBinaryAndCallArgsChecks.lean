import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
Smoke, coverage theorem (`denoteCovered = true`), state-count invariance (`OneSlot` / `TwoSlots`),
Denote execution order (`via-IR` left-to-right vs `legacy` right-to-left), and short-circuit checks
for stateful internal helper calls in arithmetic `BinaryOperation` operands and multi-argument
internal helper calls (#3050).
-/
namespace SolidityImportSmoke.StatefulBinaryAndCallArgsChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import mathIr from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgs.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CounterMathExample
  deployment_not_modelled
  function configure(uint256, uint256, int256)
  function scaleDown(uint256)
  function scaleUp(uint256)
  function guardedScaleDown(uint256, bool, uint256)
  function guardedScaleUp(uint256, bool, uint256, uint256)
  function mulIndexBeforeStep()
  function mulStepBeforeIndex()
  function arithMix(uint256)
  function uncheckedDiffBoth(bool, bool)
  function signedScaleAdd(int256)
  function callOrderProbe(uint256, uint256, bool, bool)
  function shortCircuitProbe(bool, bool, bool, bool)
  function readState()

solidity_import mathLegacy from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgs.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CounterMathExample
  deployment_not_modelled
  function configure(uint256, uint256, int256)
  function scaleDown(uint256)
  function scaleUp(uint256)
  function guardedScaleDown(uint256, bool, uint256)
  function guardedScaleUp(uint256, bool, uint256, uint256)
  function mulIndexBeforeStep()
  function mulStepBeforeIndex()
  function arithMix(uint256)
  function uncheckedDiffBoth(bool, bool)
  function signedScaleAdd(int256)
  function callOrderProbe(uint256, uint256, bool, bool)
  function shortCircuitProbe(bool, bool, bool, bool)
  function readState()

solidity_import oneSlotIr from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgsOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StatefulBinaryAndCallArgsOneSlot
  deployment_not_modelled
  function scaleDown(uint256)
  function scaleUp(uint256)
  function pairOrder(uint256)

solidity_import twoSlotsIr from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgsTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StatefulBinaryAndCallArgsTwoSlots
  deployment_not_modelled
  function scaleDown(uint256)
  function scaleUp(uint256)
  function pairOrder(uint256)

solidity_import oneSlotLegacy from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgsOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StatefulBinaryAndCallArgsOneSlot
  deployment_not_modelled
  function scaleDown(uint256)
  function scaleUp(uint256)
  function pairOrder(uint256)

solidity_import twoSlotsLegacy from "Contracts/SolidityImportSmoke"
  entry "StatefulBinaryAndCallArgsTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StatefulBinaryAndCallArgsTwoSlots
  deployment_not_modelled
  function scaleDown(uint256)
  function scaleUp(uint256)
  function pairOrder(uint256)

-- Kernel coverage theorems and `denoteCovered = true` hold on both pipelines and slot counts.
example := mathIr.covered
example := mathLegacy.covered
example := oneSlotIr.covered
example := twoSlotsIr.covered
example := oneSlotLegacy.covered
example := twoSlotsLegacy.covered

#guard mathIr.report.functions.all (·.denoteCovered)
#guard mathLegacy.report.functions.all (·.denoteCovered)
#guard oneSlotIr.report.functions.all (·.denoteCovered)
#guard twoSlotsIr.report.functions.all (·.denoteCovered)
#guard oneSlotLegacy.report.functions.all (·.denoteCovered)
#guard twoSlotsLegacy.report.functions.all (·.denoteCovered)

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111
private def maxWord : Nat := 2 ^ 256 - 1

private def noByteCalls : Denote.ByteCallEnvironment :=
  { gas := some 30000000, adversary := none }

private def runAt (model : CompilationModel) (ts : Nat) (name : String) (args : List Nat)
    (world : Verity.ContractState) : Option (Bool × List UInt8 × Verity.ContractState) :=
  match model.functions.find? (·.name == name) with
  | none => none
  | some fn =>
      let tx : Denote.DenoteTransaction :=
        { sender := user, txOrigin := user, thisAddress := self, blockTimestamp := ts,
          functionSelector := 0, args }
      let initial := Transactions.beginTransaction (Denote.withTransactionContext world tx)
      match Denote.bindExternalParams 0 fn.bindingParams args with
      | none => some (false, [], world)
      | some bindings =>
          match Transactions.executeBody Differential.oracle (Denote.effectiveFields model)
              initial bindings fn.body model.errors noByteCalls with
          | .ok r => some (r.success, r.data, r.world)
          | .error _ => none

private def runAfterConfigure (model : CompilationModel) (initIndex initLast ts : Nat)
    (name : String) (args : List Nat) : Option (Bool × List UInt8) :=
  match runAt model ts "configure" [initIndex, initLast, 0] Verity.defaultState with
  | some (true, _, w1) => (runAt model ts name args w1).map fun (ok, d, _) => (ok, d)
  | _ => none

private def panicOverflow : List UInt8 := [0x4e, 0x48, 0x7b, 0x71] ++ Denote.wordBytes 0x11
private def stepHalted (seen : Nat) : List UInt8 := [0x10, 0x77, 0xde, 0xe9] ++ Denote.wordBytes seen
private def zeroDivisor : List UInt8 := [0x20, 0xe3, 0xa9, 0xa6]
private def leftStepFailed : List UInt8 := [0xf1, 0x75, 0x12, 0x48]
private def rightStepFailed : List UInt8 := [0x70, 0x8e, 0xfc, 0x70]

-- 1. `CounterMathExample.scaleDown` and `scaleUp` under via-IR and legacy (`index` 10000 -> 10020):
--    `scaleDown(3) = 30000 / 10020 = 2`, `scaleUp(3) = ceilDiv(30060, 10000) = 4`.
#guard runAfterConfigure mathIr.model 10000 80 100 "scaleDown" [3] ==
  some (true, Denote.wordBytes 2)
#guard runAfterConfigure mathLegacy.model 10000 80 100 "scaleDown" [3] ==
  some (true, Denote.wordBytes 2)
#guard runAfterConfigure mathIr.model 10000 80 100 "scaleUp" [3] ==
  some (true, Denote.wordBytes 4)
#guard runAfterConfigure mathLegacy.model 10000 80 100 "scaleUp" [3] ==
  some (true, Denote.wordBytes 4)

-- 2. Overflow vs helper-revert ordering in `(a * FACTOR) / _guardedStep(true, 5)`:
--    via-IR evaluates `a * FACTOR` first (`Panic(0x11)`); legacy runs `_guardedStep` first (`StepHalted(7)`).
#guard runAfterConfigure mathIr.model 7 100 100 "guardedScaleDown" [maxWord, 1, 5] ==
  some (false, panicOverflow)
#guard runAfterConfigure mathLegacy.model 7 100 100 "guardedScaleDown" [maxWord, 1, 5] ==
  some (false, stepHalted 7)

-- 3. Mutable state read vs helper mutation (`index = 3`, `stepCounter()` updates `index` to `13`):
--    `index * stepCounter()` -> via-IR `3 * 13 = 39`, legacy `13 * 13 = 169`.
--    `stepCounter() * index` -> via-IR `13 * 13 = 169`, legacy `13 * 3 = 39`.
#guard runAfterConfigure mathIr.model 3 90 100 "mulIndexBeforeStep" [] ==
  some (true, Denote.wordBytes 39)
#guard runAfterConfigure mathLegacy.model 3 90 100 "mulIndexBeforeStep" [] ==
  some (true, Denote.wordBytes 169)
#guard runAfterConfigure mathIr.model 3 90 100 "mulStepBeforeIndex" [] ==
  some (true, Denote.wordBytes 169)
#guard runAfterConfigure mathLegacy.model 3 90 100 "mulStepBeforeIndex" [] ==
  some (true, Denote.wordBytes 39)

-- 4. Multi-argument helper calls (`_ceilDiv(b * _guardedStep(...), _denomCheck(d))` & `callOrderProbe`):
--    Positional arguments evaluate left-to-right on both pipelines.
#guard runAfterConfigure mathIr.model 3 100 100 "guardedScaleUp" [maxWord, 0, 5, 0] ==
  some (false, panicOverflow)
#guard runAfterConfigure mathLegacy.model 3 100 100 "guardedScaleUp" [maxWord, 0, 5, 0] ==
  some (false, panicOverflow)
#guard runAfterConfigure mathIr.model 3 100 100 "guardedScaleUp" [2, 0, 5, 0] ==
  some (false, zeroDivisor)
#guard runAfterConfigure mathLegacy.model 3 100 100 "guardedScaleUp" [2, 0, 5, 0] ==
  some (false, zeroDivisor)
#guard runAfterConfigure mathIr.model 3 100 100 "callOrderProbe" [0, 0, 1, 1] ==
  some (false, leftStepFailed)
#guard runAfterConfigure mathLegacy.model 3 100 100 "callOrderProbe" [0, 0, 1, 1] ==
  some (false, leftStepFailed)
#guard runAfterConfigure mathIr.model 3 100 100 "callOrderProbe" [1, 0, 0, 0] ==
  some (true, Denote.wordBytes 3000013)
#guard runAfterConfigure mathLegacy.model 3 100 100 "callOrderProbe" [1, 0, 0, 0] ==
  some (true, Denote.wordBytes 3000013)
#guard runAfterConfigure mathIr.model 3 100 100 "callOrderProbe" [2, 0, 0, 0] ==
  some (true, Denote.wordBytes 13000013)
#guard runAfterConfigure mathLegacy.model 3 100 100 "callOrderProbe" [2, 0, 0, 0] ==
  some (true, Denote.wordBytes 13000013)
#guard runAfterConfigure mathIr.model 3 100 100 "callOrderProbe" [3, 4, 0, 0] ==
  some (true, Denote.wordBytes 9000013)
#guard runAfterConfigure mathLegacy.model 3 100 100 "callOrderProbe" [3, 4, 0, 0] ==
  some (true, Denote.wordBytes 9000013)

-- 5. Short-circuit `&&` and `||` skip reverting/stateful RHS when LHS determines the result.
#guard runAfterConfigure mathIr.model 3 100 100 "shortCircuitProbe" [0, 0, 1, 1] ==
  some (true, Denote.wordBytes 0)
#guard runAfterConfigure mathLegacy.model 3 100 100 "shortCircuitProbe" [0, 0, 1, 1] ==
  some (true, Denote.wordBytes 0)
#guard runAfterConfigure mathIr.model 3 100 100 "shortCircuitProbe" [1, 1, 1, 0] ==
  some (true, Denote.wordBytes 1)
#guard runAfterConfigure mathLegacy.model 3 100 100 "shortCircuitProbe" [1, 1, 1, 0] ==
  some (true, Denote.wordBytes 1)
#guard runAfterConfigure mathIr.model 3 100 100 "shortCircuitProbe" [0, 1, 1, 1] ==
  some (false, rightStepFailed)
#guard runAfterConfigure mathLegacy.model 3 100 100 "shortCircuitProbe" [0, 1, 1, 1] ==
  some (false, rightStepFailed)

end SolidityImportSmoke.StatefulBinaryAndCallArgsChecks
