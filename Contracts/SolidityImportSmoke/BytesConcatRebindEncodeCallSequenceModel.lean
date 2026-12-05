import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.BytesConcatRebindEncodeCallSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "BytesConcatRebindEncodeCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture
  function change(uint256)
  function fail()
  function read()
  function concatWord(uint256)
  function concatWords(uint256,bytes32)
  function rebindNewBytes(uint256)
  function rebindNewBytesTwice(uint256)
  function encodeStructBesideLiteral(uint256)
  function encodeStructBesideCalldata(uint256,uint256,bytes)
  function encodeStructAfterString(uint8,address,uint256)
  function concatHead(uint256,bytes32)
  function concatByteAt(uint256,uint256)
def model : CompilationModel := imported.model
-- Memory hashes use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.BytesConcatRebindEncodeCallSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.BytesConcatRebindEncodeCallSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.BytesConcatRebindEncodeCallSequenceModel.model SolidityImportSmoke.BytesConcatRebindEncodeCallSequenceModel.oracle args
