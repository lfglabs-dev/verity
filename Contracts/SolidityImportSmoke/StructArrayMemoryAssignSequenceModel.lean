import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructArrayMemoryAssignSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructArrayMemoryAssignSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayMemoryAssignFixture
  function change(uint256)
  function fail()
  function read()
  function initialized(«Pair[]»,uint256)
  function named(«Pair[]»,uint256)
  function returned(«Pair[]»)
  function member(Bundle)
  function initializedEntries(«Entry[]»)
  function returnedEntries(«Entry[]»)
  function namedEntries(«Entry[]»)
  function twice(«Pair[]»,uint256)
  function rebound(«Pair[]»,«Pair[]»)
  function ordered(uint256,«Entry[]»,uint256)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructArrayMemoryAssignSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructArrayMemoryAssignSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructArrayMemoryAssignSequenceModel.model SolidityImportSmoke.StructArrayMemoryAssignSequenceModel.oracle args
