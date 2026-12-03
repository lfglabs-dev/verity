import Compiler.SolidityImport.Import
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulMemoryArenaCampaignModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "YulMemoryArena.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchArenaFixture
  function probePointerInvariants(uint256)
  function dirtyArenaReuseProbe(uint256, uint256)
  function evenAlignAndTagProbe(uint256, uint256, bool)
  function unalignedOverlapProbe(uint256, uint256, uint256)
  function executeArenaBatch(uint256, uint256, uint256, uint256)
  function calldataSizeAndZeroBlockProbe(uint256)
  function arenaLoopBreakProbe(uint256, uint256)
  function committedDigest()
  function committedCount()
  function storedRecords(uint256)

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.YulMemoryArenaCampaignModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.YulMemoryArenaCampaignModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.YulMemoryArenaCampaignModel.model
        SolidityImportSmoke.YulMemoryArenaCampaignModel.oracle args
