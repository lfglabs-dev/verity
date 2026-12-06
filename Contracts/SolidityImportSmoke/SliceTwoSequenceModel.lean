import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
The exact `SliceTwo` contract of #3106 (only the pragma is widened to `>=0.8.28`, so solc 0.8.34
compiles it too): a private helper splitting `abi.encode(bytes, bytes)` into two `bytes calldata`
views with `calldataload` at computed offsets, imported strictly under the reporter's profile
(solc 0.8.28, legacy, cancun, no optimizer). The campaign `check_slice_two_calldata_views.py`
replays it against solc's bytecode and the compiled model under solc 0.8.28 / 0.8.34, legacy /
via-IR.
-/
namespace SolidityImportSmoke.SliceTwoSequenceModel
open Compiler.CompilationModel

solidity_import imported from "Contracts/SolidityImportSmoke" entry "SliceTwoSequence.sol"
  using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false, optimizerRuns := none, bytecodeHash := "none" }
  contract SliceTwo
  function lengths(bytes)
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.SliceTwoSequenceModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.SliceTwoSequenceModel.model selectors .cancun)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.SliceTwoSequenceModel.model
        SolidityImportSmoke.SliceTwoSequenceModel.oracle args
