import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulByteBufferLoadModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulByteBufferLoad.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulByteBufferLoad
  function decodeLoop(bytes, bytes, uint256)
  function readWindow(bytes, bytes, uint256)
  function readCommuted(bytes, uint256)
  function readHeadAndByte(bytes, bytes, uint256)
  function readDerived(uint256, uint256, uint256, uint8)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulByteBufferLoadModel

def main : List String → IO UInt32
  | ["compile", selFile, out] => do
      let raw ← IO.FS.readFile selFile
      let sels ← IO.ofExcept do (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let c ← IO.ofExcept (Compiler.CompilationModel.compile SolidityImportSmoke.YulByteBufferLoadModel.model sels .osaka)
      IO.FS.writeFile out (Compiler.Yul.render (Compiler.emitYulSpilled c)); return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulByteBufferLoadModel.model SolidityImportSmoke.YulByteBufferLoadModel.oracle args
