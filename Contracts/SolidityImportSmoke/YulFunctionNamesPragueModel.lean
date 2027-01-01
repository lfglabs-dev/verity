import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulFunctionNamesPragueModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulFunctionNamesPrague.sol"
  using { evmVersion := "prague", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulFunctionNamesPrague
  function asValue(uint256)
  function nested(uint256)
  function perBlock(uint256)
  function nextToSimilarNames(uint256)
  function writesStorage(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulFunctionNamesPragueModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulFunctionNamesPragueModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulFunctionNamesPragueModel.model
      SolidityImportSmoke.YulFunctionNamesPragueModel.oracle args
