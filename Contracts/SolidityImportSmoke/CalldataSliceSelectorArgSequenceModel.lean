import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.StaticOracleMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgFixture
  function setPolicy(address)
  function bump(uint256)
  function ping()
  function window(uint256,uint256)
  function direct(uint256)
  function param(bytes,uint256)
  function writeBefore(uint256,uint256,uint256)
  function writeAfter(uint256,uint256,uint256)
  function revertBefore(uint256,uint256,uint256)
  function revertAfter(uint256,uint256,uint256)
  function weighWindow(uint256,uint256)
  function weighParam(bytes,uint256,uint256)
  function weighWrite(uint256,uint256,uint256)
  function weighWriteFirst(uint256,uint256,uint256)
  function weighReject(uint256,uint256,uint256)
  function weighRejectFirst(uint256,uint256,uint256)
  function encodedMark(uint256,uint256,uint256)
  function encodedMarkAfter(uint256,uint256,uint256)
  function encodedMarkParam(bytes,uint256,uint256)
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model
        SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.StaticOracleMocks.configure)
