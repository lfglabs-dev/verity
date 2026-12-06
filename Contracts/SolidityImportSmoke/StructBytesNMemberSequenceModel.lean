import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructBytesNMemberSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructBytesNMemberSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract StructBytesNMemberFixture
  function seedWord(uint256,uint256)
  function readWord(uint256)
  function setKey(bytes32,bytes32)
  function key()
  function setOwnerFlag(address,bool)
  function deleteKeyHi()
  function orKeyLo(bytes32)
  function keyHiEquals(bytes16)
  function requireKeyHi(bytes16)
  function setRaw(bytes32,uint64)
  function setRawWide(bytes31)
  function xorRawTag(bytes4)
  function shiftRawHalf(uint8)
  function andRawMarker(bytes1)
  function deleteRawWide()
  function raw()
  function setTop(bytes32,address)
  function setTopHalf(bytes16)
  function deleteTopHalf()
  function deleteTop()
  function topView()
  function setEntry(uint256,bytes32,uint64)
  function setEntryTag(uint256,bytes4)
  function deleteEntry(uint256)
  function deleteEntryWide(uint256)
  function entryView(uint256)
  function entryHalfEquals(uint256,bytes16)
  function setNested(uint256,bytes16,bytes4)
  function nestedView(uint256)
  function deleteNested(uint256)
  function setPlain(uint64,bool)
  function setPlainEntry(uint256,uint64,bool)
  function deletePlain()
  function deletePlainEntry(uint256)
  function plainView(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructBytesNMemberSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructBytesNMemberSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructBytesNMemberSequenceModel.model
        SolidityImportSmoke.StructBytesNMemberSequenceModel.oracle args
