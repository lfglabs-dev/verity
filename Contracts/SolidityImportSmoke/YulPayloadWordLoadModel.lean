import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulPayloadWordLoadModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulPayloadWordLoad.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulPayloadWordLoad
  function encodedBehind(uint256)
  function arrayBehind(uint256)
  function structBehind(uint256)
  function storageCopy(uint256)
  function fromHelper(uint256)
  function packed(uint256)
  function eventBehind(uint256)
  function callData(uint256)
  function fromShortString(uint256)
  function dynamicEncodings(uint256)
  function knownLengths(uint256)
  function selectorAfterEvent(uint256)
  function selectorConsumers(uint256)
  function paddedAfterEvent(uint256)
  function packedAfterEvent(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulPayloadWordLoadModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulPayloadWordLoadModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulPayloadWordLoadModel.model
      SolidityImportSmoke.YulPayloadWordLoadModel.oracle args
