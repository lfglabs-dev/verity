import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.IntervalSearchSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "IntervalSearchSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract IntervalSearchFixture
  function guardedMidSearch(uint8,uint8,uint8,uint8,uint8)
  function rangeSearch8(uint8,uint8,uint8,uint8)
  function uncheckedBitwiseSearch(uint8,uint8,uint8)
  function helperAndWideSearch(uint256,uint256,uint256,uint256)
  function mixedLowMidSearch(uint8,uint8,uint8)
  function innerExitCondSearch(uint8,uint8,uint8)
  function wrappingTargetWalk(uint256,uint256,uint256)
  function readState()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.IntervalSearchSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let selectors ← IO.ofExcept ((← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))).getArr? >>= (·.toList.mapM (·.getNat?)))
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.IntervalSearchSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled)); return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.IntervalSearchSequenceModel.model SolidityImportSmoke.IntervalSearchSequenceModel.oracle args
