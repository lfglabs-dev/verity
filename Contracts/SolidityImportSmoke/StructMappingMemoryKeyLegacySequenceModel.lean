import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructMappingMemoryKeyLegacySequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructMappingMemoryKeySequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture function change(uint256) function fail() function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructMappingMemoryKeyLegacySequenceModel

def main : List String → IO UInt32
  | ["compile", selFile, out] => do
      let raw ← IO.FS.readFile selFile
      let sels ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let c ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.StructMappingMemoryKeyLegacySequenceModel.model sels .osaka)
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled c)); return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.StructMappingMemoryKeyLegacySequenceModel.model
      SolidityImportSmoke.StructMappingMemoryKeyLegacySequenceModel.oracle args
