import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.CallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructArrayBytesArgSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgFixture
  function setSink(address)
  function encodeEntries(Batch)
  function encodeAround(Batch)
  function encodePair(Batch, Batch)
  function encodeNested(Envelope)
  function digestEntries(Batch)
  function countEntries(Batch)
  function countNested(Envelope)
  function submit(Batch)
  function submitAround(Batch)
  function trySubmit(Batch)
  function submitNested(Envelope)
  function submitVia(Batch)
  function decodeEncode(bytes)
  function decodeAround(bytes)
  function decodeCount(bytes)
  function decodeSubmit(bytes)
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructArrayBytesArgSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructArrayBytesArgSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructArrayBytesArgSequenceModel.model
        SolidityImportSmoke.StructArrayBytesArgSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.CallResponderMocks.configure)
