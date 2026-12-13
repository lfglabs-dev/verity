import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.SelectorResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.RootLoopJumpSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "RootLoopJumpSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RootLoopJumpFixture
  function setVault(address)
  function setCap(uint256)
  function credit(address,uint256)
  function push(uint256)
  function breakAt(uint256,uint256)
  function continueAt(uint256,uint256)
  function sumUntil(uint256[])
  function nested(uint256,uint256,uint256)
  function findAfter(uint256,uint256,uint256)
  function firstSquareAbove(uint256,uint256,uint256)
  function bodyStepBreak(uint256,uint256)
  function fromStart(uint256,uint256,uint256)
  function strideAt(uint256,uint256,uint256)
  function countdown(uint256,uint256,uint256)
  function scanItems(uint256)
  function migrate(address[])
  function read(address)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.RootLoopJumpSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.RootLoopJumpSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.RootLoopJumpSequenceModel.model
        SolidityImportSmoke.RootLoopJumpSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.SelectorResponderMocks.configure)
