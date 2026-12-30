import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulBytesCursorLoadKeccakModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulBytesCursorLoadKeccak.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulBytesCursorLoadKeccak
  function extractWordsAndHash(bytes, bytes32, uint256, address)
  function commutedAndChained(bytes, uint256, uint256)
  function cursorSurvivesReassign(bytes, bytes, uint256)
  function dirtyAddressFromKeccak(bytes, bytes32, address)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulBytesCursorLoadKeccakModel

def main : List String → IO UInt32
  | ["compile", selFile, out] => do
      let raw ← IO.FS.readFile selFile
      let sels ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let c ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.YulBytesCursorLoadKeccakModel.model sels .osaka)
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled c)); return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulBytesCursorLoadKeccakModel.model SolidityImportSmoke.YulBytesCursorLoadKeccakModel.oracle args
