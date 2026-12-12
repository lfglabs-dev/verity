import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for the inherited-fallback control (`InheritedFallback.sol`): the fallback is
declared on the base contract and inherited unchanged, beside an ordinary function on the derived
one. -/
namespace SolidityImportSmoke.InheritedFallbackModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "InheritedFallback.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InheritedFallback
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.InheritedFallbackModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.InheritedFallbackModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.InheritedFallbackModel.model
        SolidityImportSmoke.InheritedFallbackModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.InheritedFallbackModel.imported.report.certifiedDispatch)
