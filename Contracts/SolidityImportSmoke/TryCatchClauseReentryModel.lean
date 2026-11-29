import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.ReentrantCallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
A/B/C driver for `TryCatchClauseReentry.sol` (`check_reentrant_callback.py`): external `try`
with typed catch clauses whose callee re-enters the caller and commits, reverts with
`Error(string)`, panics, or commits before the callee reverts with no data.
-/
namespace SolidityImportSmoke.TryCatchClauseReentryModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "TryCatchClauseReentry.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TryCatchClauseReentry
  function probe(address,uint256)
  function probeError(address,uint256)
  function enter()
  function enterThenFail()
  function enterThenPanic()
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.TryCatchClauseReentryModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.TryCatchClauseReentryModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.TryCatchClauseReentryModel.model
        SolidityImportSmoke.TryCatchClauseReentryModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.ReentrantCallResponderMocks.configure
          SolidityImportSmoke.TryCatchClauseReentryModel.model
          SolidityImportSmoke.TryCatchClauseReentryModel.oracle)
