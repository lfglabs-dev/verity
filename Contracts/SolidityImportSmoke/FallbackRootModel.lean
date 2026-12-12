import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for the raw three-route dispatch campaign (`FallbackRoot.sol`): the
transaction's own bytes select an ordinary function or the payable fallback. -/
namespace SolidityImportSmoke.FallbackRootModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "FallbackRoot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackRoot
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.FallbackRootModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.FallbackRootModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.FallbackRootModel.model
        SolidityImportSmoke.FallbackRootModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.FallbackRootModel.imported.report.certifiedDispatch)
