import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.GeneralWhileHelperContinueSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "GeneralWhileHelperContinueSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract GeneralWhileHelperContinueFixture
  function seedChain(«address[]»)
  function setRawLink(address,address)
  function walkChainBounded(uint256,address)
  function sentinelStep(uint256,uint256,bool)
  function relationalHeightWalk(uint256,uint256,uint256)
  function popWordsPreAndPost(«uint256[]»,uint256,uint256,uint256)
  function helperAndRootJumps(uint256,uint256,uint256,uint256)
  function stateMachineBidirAndCursorFor(uint256,uint256,uint256,uint256,uint256,uint256)
  function shortCircuitAndEqStepEdges(uint256,bool,uint256,uint256)
  function readState()

def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.GeneralWhileHelperContinueSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.GeneralWhileHelperContinueSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.GeneralWhileHelperContinueSequenceModel.model
        SolidityImportSmoke.GeneralWhileHelperContinueSequenceModel.oracle args
