import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulHeaderWordLoadSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadFixture
  function store(bytes)
  function setOptions(uint32,uint16,bytes)
  function read(uint16)
  function words(bytes)
  function pastTheEnd(uint256,bytes,bytes)
  function oneByte(bytes)
  function guardedFirst(bytes,bytes)
  function fromCalldata(bytes,uint256)
  function fromStorage()
  function fromEncodings(uint8,uint256,bytes)
  function encodedMiddle(uint256)
  function compared(bytes)
  function returned(bytes)
  function required(bytes)
  function emitted(bytes)
  function stored(bytes)
  function untouched(bytes,uint256,bytes)
  function secondBlock(bytes)
  function negated(bytes)
  function shifted(bytes)
  function shiftedRight(bytes)
  function combined(bytes)
  function narrowed(bytes)
  function widened(bytes)
  function wrapped(bytes)
  function added(bytes)
  function encoded(bytes)
  function flag(bytes)
  function leftAligned(bytes)
  function account(bytes)
  function asserted(bytes)
  function counted(bytes)
  function combine(uint32,uint16,bytes)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.YulHeaderWordLoadSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulHeaderWordLoadSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.YulHeaderWordLoadSequenceModel.model SolidityImportSmoke.YulHeaderWordLoadSequenceModel.oracle args
