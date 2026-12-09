import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for the no-fallback control (`NoFallback.sol`): a complete contract with an
ordinary function and no fallback must reject short and unknown payloads with exactly `0x`. -/
namespace SolidityImportSmoke.NoFallbackModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "NoFallback.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NoFallback
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.NoFallbackModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.NoFallbackModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.NoFallbackModel.model
        SolidityImportSmoke.NoFallbackModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.NoFallbackModel.imported.report.certifiedDispatch)
