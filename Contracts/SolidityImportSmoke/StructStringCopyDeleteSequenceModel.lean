import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructStringCopyDeleteSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract StructStringCopyDeleteFixture
  function seedWord(uint256,uint256)
  function readWord(uint256)
  function seedStringAt(uint256,string)
  function seedBytesAt(uint256,bytes)
  function seedEntry(uint256,address,uint8,bool,string,bytes,uint64,uint256)
  function copyEntry(uint256,uint256)
  function copyEntryViaAlias(uint256,uint256)
  function moveEntry(uint256,uint256)
  function deleteEntry(uint256)
  function copyNested(uint256,uint256,uint256,uint256)
  function deleteNested(uint256,uint256)
  function copyDynamicOnly(uint256,uint256)
  function deleteDynamicOnly(uint256)
  function setCursor(uint256)
  function copyLhsPostInc()
  function seedTopFromEntry(uint256)
  function copyTop()
  function selfCopyTop()
  function deleteTop()
  function copyTopBToEntry(uint256)
  function nestedToRaw(uint256,uint256,uint256)
  function rawToNested(uint256,uint256,uint256)
  function seedRaw(uint256,address,uint8,bool,string,bytes,uint64,uint256)
  function copyRaw(uint256,uint256)
  function deleteRaw(uint256)
  function corruptAndDelete(uint256)
  function inspectEntry(uint256)
  function inspectEntryTails(uint256)
  function inspectRaw(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructStringCopyDeleteSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructStringCopyDeleteSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructStringCopyDeleteSequenceModel.model
        SolidityImportSmoke.StructStringCopyDeleteSequenceModel.oracle args
