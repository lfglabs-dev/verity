import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
namespace SolidityImportSmoke.YulBytePointerReassignModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulBytePointerReassign.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulBytePointerReassign
  function extractAndCall(address, bytes32, bytes, uint256)
  function rootAndHelper(bytes, uint256)
  function branchLoopChain(bytes, bytes, uint256, bool, uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
#guard imported.model.functions.length == 3
end SolidityImportSmoke.YulBytePointerReassignModel
def main : List String → IO UInt32
  | ["compile", selFile, out] => do
      let raw ← IO.FS.readFile selFile
      let sels ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let c ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.YulBytePointerReassignModel.model sels .osaka)
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled c)); return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run SolidityImportSmoke.YulBytePointerReassignModel.model
      SolidityImportSmoke.YulBytePointerReassignModel.oracle args (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
