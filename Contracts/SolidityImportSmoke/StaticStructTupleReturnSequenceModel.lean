import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StaticStructTupleReturnSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StaticStructTupleReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StaticStructTupleReturnFixture
  function change(uint256)
  function fail()
  function read()
  function forwards(uint256)
  function forwardsUnnamed(uint256)
  function forwardsEither(uint256)
  function assigns(uint256)
  function untouched()
  function untouchedUnnamed()
  function partlyNamed(uint256)
  function readsBeforeWrites(uint256)
  function besideScalars(uint256)
  function unnamed(uint256)
  function earlyBranch(uint256)
  function earlyLoop(uint256)
  function modified(uint256)
  function modifiedForward(uint256)
  function tupleAssigned(uint256)
  function tupleElided(uint256)
  function tupleLiteral(uint256)
  function tupleRebinds(uint256)
  function tupleLocals(uint256)
  function throughHelper(uint256)
  function returnedTwice(uint256)
  function swapped(uint256)
  function fromParameters(Limit,uint256)
  function fromStorage(uint256)
  function clears(uint256)
  function decodes(bytes)
  function decodesUnnamed(bytes)
  function besideArray(uint256)
  function besideBytes(uint256)
  function besideArrayUnnamed(uint256)
  function besideArrayDecodes(bytes)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StaticStructTupleReturnSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StaticStructTupleReturnSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StaticStructTupleReturnSequenceModel.model SolidityImportSmoke.StaticStructTupleReturnSequenceModel.oracle args
