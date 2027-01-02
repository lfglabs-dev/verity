import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulConstantBindingModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulConstantBinding.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract YulConstantBinding
  function callerParameter(uint256)
  function callerLocal(uint256)
  function callerResult(uint256)
  function siblings(uint256)
  function nested(uint256)
  function types(uint256)
  function inherited(uint256)
  function aliases(uint256)
  function aliasBesideLocal(uint256)
  function yulFunction(uint256)
  function branches(uint256)
  function loop(uint256)
  function plainBindings(uint256)
  function storageSlots(uint256)
  function slotUnderParameter(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulConstantBindingModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulConstantBindingModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.YulConstantBindingModel.model SolidityImportSmoke.YulConstantBindingModel.oracle args
