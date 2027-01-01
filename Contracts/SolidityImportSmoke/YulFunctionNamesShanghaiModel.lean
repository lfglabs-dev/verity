import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulFunctionNamesShanghaiModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulFunctionNamesShanghai.sol"
  using { evmVersion := "shanghai", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulFunctionNamesShanghai
  function transientNames(uint256)
  function tstoreWithResult(uint256)
  function copyNames(uint256)
  function besideMemoryRead(uint256)
  function blobNames(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulFunctionNamesShanghaiModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulFunctionNamesShanghaiModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulFunctionNamesShanghaiModel.model
      SolidityImportSmoke.YulFunctionNamesShanghaiModel.oracle args
