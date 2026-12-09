import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-! Differential driver for the raw three-route dispatch campaign (`RawDispatch.sol`): an ordinary
selector with a complete word, an ordinary selector with an incomplete head, a second ordinary
function, and a payable fallback reading `calldataload(1)`. -/
namespace SolidityImportSmoke.RawDispatchModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "RawDispatch.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract RawDispatch
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.RawDispatchModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.RawDispatchModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.RawDispatchModel.model
        SolidityImportSmoke.RawDispatchModel.oracle args
        (certifiedDispatch := SolidityImportSmoke.RawDispatchModel.imported.report.certifiedDispatch)
