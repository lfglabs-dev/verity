import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StorageTextStructReturnSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StorageTextStructReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StorageTextStructReturnFixture
  function afterEvent(uint256,bytes)
  function change(uint256)
  function choose(uint256)
  function dividedKey(uint256,uint256)
  function fail()
  function getById(uint256)
  function getByPair(address,uint256)
  function getDeepN(uint256,uint256,uint256)
  function getKeeperAt(uint256)
  function getKeeperN(address)
  function getMeta()
  function getMetaN()
  function getPairN(uint256,address)
  function getRecord()
  function getRecordN(uint256)
  function poke(uint256,uint256)
  function read()
  function setKeepers(address,uint256,bytes)
  function setMetas(address,uint256,string,string)
  function setRecord(uint256,string,bytes,uint256)
  function viaPointer(uint256)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StorageTextStructReturnSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StorageTextStructReturnSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StorageTextStructReturnSequenceModel.model SolidityImportSmoke.StorageTextStructReturnSequenceModel.oracle args
