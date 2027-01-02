import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulBufferCursorSumModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulBufferCursorSum.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulBufferCursorSum
  function constantFirst(uint256)
  function constantLast(uint256)
  function memoryFirst(uint256)
  function memoryLast(uint256)
  function rightSum(uint256)
  function several(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulBufferCursorSumModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulBufferCursorSumModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulBufferCursorSumModel.model
      SolidityImportSmoke.YulBufferCursorSumModel.oracle args
