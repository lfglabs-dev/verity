import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for the genuine fallback-only control (`FallbackOnly.sol`): one payable
fallback and no ordinary entrypoint, so every payload is the fallback's. -/
namespace SolidityImportSmoke.FallbackOnlyModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "FallbackOnly.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FallbackOnly
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.FallbackOnlyModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.FallbackOnlyModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.FallbackOnlyModel.model
        SolidityImportSmoke.FallbackOnlyModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.FallbackOnlyModel.imported.report.certifiedDispatch)
