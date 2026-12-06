import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructArrayReturnSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructArrayReturnSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract StructArrayReturnFixture
  function seedWord(uint256,uint256)
  function readWord(uint256)
  function setEntry(uint256,string,bytes,uint64)
  function setNote(uint256,string)
  function setFlat(uint256,uint256,bool)
  function setInbox(uint256,string)
  function setPinned(string)
  function firstNotes(uint256)
  function firstNotesUnnamed(uint256)
  function sparseEntries(uint256,uint256)
  function latest(uint256,bool)
  function empty()
  function outOfBounds(uint256,uint256)
  function fromPointer(uint256)
  function fromInbox(address,uint256)
  function pinnedTwice()
  function aliasWrite(uint256,uint256)
  function lengthOf(uint256)
  function firstFlats(uint256)
  function firstFlatsUnnamed(uint256)
  function flatLiterals(uint256,uint256)
  function whileResetBreakShift(uint256,uint256,uint256)
  function whileResetBreakNested(uint256,uint256,uint256,bool)
  function whileResetBreakSentinel(uint256,uint256,uint256,uint256)
  function setMessageLink(uint256,address,uint256,string)
  function getLastMessages(uint256,uint256)
  function walkLinks(uint256,uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructArrayReturnSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructArrayReturnSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructArrayReturnSequenceModel.model
        SolidityImportSmoke.StructArrayReturnSequenceModel.oracle args
