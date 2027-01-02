import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.DelegateResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.PostDelegatecallEventSequenceModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract PostDelegatecallEventFixture
  function delegateOnly(address,bytes,bool) function highLevelDelegate(address,bytes,bool)
  function branchExec(address,uint256,bytes,bool,bool) function callWriteThenDelegate(address,bytes) function emitAndRevert()
  function serial() function scratchA() function lastCaller() function lastValue()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.PostDelegatecallEventSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept (do (← parsed.getArr?).toList.mapM fun j => j.getNat?)
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.PostDelegatecallEventSequenceModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.PostDelegatecallEventSequenceModel.model
        SolidityImportSmoke.PostDelegatecallEventSequenceModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.DelegateResponderMocks.configure)
