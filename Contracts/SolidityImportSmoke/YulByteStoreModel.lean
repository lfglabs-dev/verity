import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulByteStoreModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulByteStore.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulByteStore
  function scratchLoad(uint256)
  function scratchHash(uint256)
  function scratchReturn(uint256)
  function scratchRevert(uint256)
  function freeMemoryHash(uint256)
  function arenaWords(uint256)
  function bufferEnds(uint256)
  function decimalText(uint256)
  function decimalOffset(uint256)
  function decimalNeighbours(uint256)
  function decimalNext(uint256)
  function decimalList(uint256)
  function decimalSeries(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulByteStoreModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulByteStoreModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulByteStoreModel.model SolidityImportSmoke.YulByteStoreModel.oracle args
