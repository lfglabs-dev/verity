import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StorageTextStructLocalSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StorageTextStructLocalSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StorageTextStructLocalFixture
  function afterWrite(uint256,bytes)
  function aliased(uint256)
  function change(uint256)
  function changedBytes(uint256,bytes)
  function changedScalar(uint256)
  function dropped(uint256)
  function dynamicMember(uint256)
  function echo(Meta)
  function either(bool,uint256,uint256)
  function eitherMemory(bool,uint256,bytes)
  function emitKeeper(uint256)
  function emitMeta(uint256)
  function encoded(uint256)
  function fail()
  function firstLong(uint256,uint256)
  function found(uint256)
  function kept(uint256)
  function lengths(uint256)
  function list(uint256,uint256)
  function listNamespaced(uint256,uint256)
  function measured(uint256,uint256)
  function measuredEither(bool,uint256,uint256)
  function members(uint256)
  function moved(uint256,uint256,bytes)
  function named(uint256)
  function paired(uint256)
  function read()
  function reassigned(uint256,uint256)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StorageTextStructLocalSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StorageTextStructLocalSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StorageTextStructLocalSequenceModel.model SolidityImportSmoke.StorageTextStructLocalSequenceModel.oracle args
