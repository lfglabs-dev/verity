import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.ComputedKeyMemberWriteSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteFixture
  function writeCheckpoint(address,uint32,uint32,uint96)
  function overwriteVotes(address,uint32,uint96)
  function assignDualOrder(address,uint32,uint256)
  function addAssignDualOrder(address,uint32,uint256)
  function subAssignDualOrder(address,uint32,uint256)
  function twoKeysDualOrder(uint256,uint32,uint96)
  function deleteVotes(address,uint32)
  function postIncVotes(address,uint32)
  function uncheckedSubWrite(address,uint32,uint96)
  function setBoxAdd(uint256,uint8)
  function addBoxSub(uint256,uint128)
  function incBoxAdd(uint256)
  function deleteBoxSub(uint256)
  function mintScaled(address,uint256)
  function readCheckpoint(address,uint32)
  function readBox(uint256)
  function readUserState(address)
  function readWord(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.ComputedKeyMemberWriteSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.ComputedKeyMemberWriteSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.ComputedKeyMemberWriteSequenceModel.model
        SolidityImportSmoke.ComputedKeyMemberWriteSequenceModel.oracle args
