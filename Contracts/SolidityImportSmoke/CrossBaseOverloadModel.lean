import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.CrossBaseOverloadModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "CrossBaseOverload.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract CrossBaseOverload
  function byArity(uint256)
  function fromBases(uint256)
  function qualified(uint256)
  function unrelatedBases(uint256)
  function byScalar(uint256)
  function byText(uint256)
  function byLocation(uint256)
  function byTuple(uint256)
  function outside(uint256)
  function read(uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CrossBaseOverloadModel

def main : List String → IO UInt32
  | ["compile", selectorFile, output] => do
      let raw ← IO.FS.readFile selectorFile
      let selectors ← IO.ofExcept do
        (← (← Lean.Json.parse raw).getArr?).toList.mapM (·.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CrossBaseOverloadModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | args => Compiler.CompilationModel.SolidityImport.SequenceRunner.run
      SolidityImportSmoke.CrossBaseOverloadModel.model
      SolidityImportSmoke.CrossBaseOverloadModel.oracle args
