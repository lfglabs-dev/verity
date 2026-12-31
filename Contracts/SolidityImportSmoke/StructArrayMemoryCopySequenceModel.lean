import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.StructArrayMemoryCopySequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "StructArrayMemoryCopySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayMemoryCopyFixture
  function change(uint256)
  function fail()
  function read()
  function digest(uint32)
  function cellsDigest(«Cell[]»)
  function entriesDigest(«Entry[]»)
  function cellsKept(«Cell[]»)
  function entriesKept(«Entry[]»)
  function nodesKept(«Node[]»)
  function copiesAreDistinct(«Pair[]»,uint256)
  function entriesBetween(uint256,«Entry[]»,uint256)
  function bothBetween(«Pair[]»,uint256,«Entry[]»,uint256)
  function receiver(«Entry[]»,uint256)
  function memberPairs(Bundle)
  function memberEntries(Bundle)
  function memberBetween(uint256,Bundle,uint256)
  function store(«Entry[]»)
  function rebind(«Pair[]»)
def model : CompilationModel := imported.model
-- Mapping slots use the actual Keccak oracle shared with differential execution.
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.StructArrayMemoryCopySequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.StructArrayMemoryCopySequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.StructArrayMemoryCopySequenceModel.model SolidityImportSmoke.StructArrayMemoryCopySequenceModel.oracle args
