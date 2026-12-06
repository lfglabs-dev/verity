import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
Multi-return helpers whose `bytes calldata` results inline assembly sets (#3106), imported
strictly under the reporter's profile (solc 0.8.28, legacy, cancun, no optimizer). The campaign
`check_calldata_view_helper_results.py` replays it against solc's bytecode and the compiled model
under solc 0.8.28 / 0.8.34, legacy / via-IR.
-/
namespace SolidityImportSmoke.CalldataViewHelperResultsSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "CalldataViewHelperResultsSequence.sol"
  using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false, optimizerRuns := none, bytecodeHash := "none" }
  contract CalldataViewHelperResultsFixture
  function lengths(bytes,uint256,uint256)
  function mixed(bytes,uint256)
  function scaled(bytes,uint256)
  function shifted(bytes,uint256)
  function bounded(bytes,uint256,uint256)
  function rootWords(bytes)
  function loads(bytes,uint256,uint256)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.CalldataViewHelperResultsSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.CalldataViewHelperResultsSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.CalldataViewHelperResultsSequenceModel.model
        SolidityImportSmoke.CalldataViewHelperResultsSequenceModel.oracle args
