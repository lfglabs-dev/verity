import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for a virtual non-payable fallback overridden by the derived contract (`NonpayableFallbackInherited.sol`), whole-contract import so raw mode runs against the
certified dispatch surface (`check_nonpayable_fallback.py`). -/
namespace SolidityImportSmoke.NonpayableFallbackOverrideModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "NonpayableFallbackInherited.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonpayableFallbackOverride
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.NonpayableFallbackOverrideModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.NonpayableFallbackOverrideModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.NonpayableFallbackOverrideModel.model
        SolidityImportSmoke.NonpayableFallbackOverrideModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.NonpayableFallbackOverrideModel.imported.report.certifiedDispatch)
