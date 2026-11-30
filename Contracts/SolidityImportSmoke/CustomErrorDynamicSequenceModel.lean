import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint
import Compiler.SolidityImport.Differential

namespace SolidityImportSmoke.CustomErrorDynamicSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "CustomErrorDynamicSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CustomErrorDynamicFixture
  function setMessage(string)
  function rejectCalldata(string)
  function rejectBytes(bytes)
  function rejectMemory(string)
  function store(string,bytes)
  function rejectStorage(uint256)
  function rejectCorrupt()
  function rejectLiteral(uint256)
  function rejectConcat(string)
  function rejectPacked(uint256,address)
  function rejectMixed(uint256,string)
  function rejectOrder(uint256,uint256)
  function rejectTwo(string,bytes)
  function rejectNarrow(uint8,bytes,bool)
  function requireMessage(bool,string)
  function requireStorage(bool,uint256)
  function viaHelper(string)
  function viaModifier(uint256)
  function read()
def model : CompilationModel := imported.model
-- Long storage strings live at keccak(slot): the actual Keccak oracle of differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CustomErrorDynamicSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CustomErrorDynamicSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.CustomErrorDynamicSequenceModel.model SolidityImportSmoke.CustomErrorDynamicSequenceModel.oracle args
