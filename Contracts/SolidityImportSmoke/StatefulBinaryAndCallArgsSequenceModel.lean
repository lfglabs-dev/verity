import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StatefulBinaryAndCallArgsSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "StatefulBinaryAndCallArgs.sol"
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

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.StatefulBinaryAndCallArgsSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StatefulBinaryAndCallArgsSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StatefulBinaryAndCallArgsSequenceModel.model
        SolidityImportSmoke.StatefulBinaryAndCallArgsSequenceModel.oracle args
