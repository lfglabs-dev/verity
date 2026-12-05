import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructStringMemberWriteSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract StructStringMemberWriteFixture
  function seedWord(uint256,uint256)
  function readWord(uint256)
  function setMember(uint256,string)
  function setMemberMemory(uint256,string)
  function setData(uint256,bytes)
  function setEmpty(uint256)
  function setShortLiteral(uint256)
  function setLongLiteral(uint256)
  function setFromStorage(uint256,uint256)
  function setFromTop(uint256)
  function deleteText(uint256)
  function setLiteral(uint256,string,bytes)
  function setPositional(uint256,string)
  function setPositionalMemory(uint256,string)
  function selfLiteral(uint256)
  function crossLiteral(uint256,uint256)
  function panicOrder(uint256,uint256)
  function statefulPositional(string)
  function copyEntry(uint256,uint256)
  function deleteEntry(uint256)
  function setNested(uint256,string)
  function setTop(string,bytes)
  function setTopMember(string)
  function text(uint256)
  function data(uint256)
  function textLength(uint256)
  function memoryText(uint256)
  function nestedText(uint256)
  function topText()
  function inspect(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructStringMemberWriteSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructStringMemberWriteSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructStringMemberWriteSequenceModel.model
        SolidityImportSmoke.StructStringMemberWriteSequenceModel.oracle args
