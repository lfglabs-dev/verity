import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.CalldataSliceConcatSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "CalldataSliceConcatSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceConcatFixture
  function store(bytes)
  function corrupt(uint256)
  function setOptions(uint32,uint16,bytes)
  function read()
  function last(bytes,bytes)
  function first(bytes,bytes)
  function alone(bytes,uint256)
  function several(bytes,bytes,uint256,uint256)
  function computed(bytes,uint256,uint256)
  function nested(bytes,uint256,uint256)
  function messageTail(uint256,bytes)
  function messageParts(uint256,uint256)
  function elements(bytes[],uint256)
  function throughHelper(bytes,uint256)
  function panicThenSlice(bytes,uint256,uint256)
  function sliceThenPanic(bytes,uint256,uint256)
  function storageThenSlice(bytes,uint256)
  function sliceThenStorage(bytes,uint256,uint256)
  function allocateThenSlice(bytes,uint256,uint256)
  function sliceThenAllocate(bytes,uint256,uint256)
  function effects(bytes)
  function padded(bytes,uint256,uint256)
  function encodedBeside(bytes,uint256,uint256)
  function keptApart(bytes,bytes,uint256)
  function sameAsPacked(bytes,bytes,uint256)
  function named(bytes,uint256)
  function chosen(bytes,uint256)
  function appended(bytes,uint256)
  function combine(uint32,uint16,bytes)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CalldataSliceConcatSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CalldataSliceConcatSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.CalldataSliceConcatSequenceModel.model SolidityImportSmoke.CalldataSliceConcatSequenceModel.oracle args
