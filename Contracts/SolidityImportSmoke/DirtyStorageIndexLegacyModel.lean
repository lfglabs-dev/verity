import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.DirtyStorageIndexLegacyModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "DirtyStorageIndexLegacy.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract DirtyStorageIndexLegacy
  function read(uint256)
  function written(uint256)
  function popped(uint256)
  function passed(uint256)
  function wider(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.DirtyStorageIndexLegacyModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.DirtyStorageIndexLegacyModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.DirtyStorageIndexLegacyModel.model
      SolidityImportSmoke.DirtyStorageIndexLegacyModel.oracle args
