import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.SolidityImport.ReentrantCallResponderMocks
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
A/B/C driver for `TransientGuardForwardedTuple` in `TransientReentrantGuard.sol`
(`check_reentrant_callback.py`, via-IR here and legacy through the harness): a `bool`
transient `nonReentrant` lock around a forwarded `(bool, bytes memory)` tuple whose helper
ends with a value-free external `CALL`, so only the modifier tail runs after the call.
-/
namespace SolidityImportSmoke.TransientGuardForwardedTupleModel
open Compiler.CompilationModel
solidity_import imported from "Contracts/SolidityImportSmoke" entry "TransientReentrantGuard.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TransientGuardForwardedTuple
  function guardedPair(address,uint256)
  function guardedPingPair(address,uint256)
  function observeDuringCallback()
  function read()
def model : CompilationModel := imported.model
def oracle : Denote.DenoteOracle := SolidityImport.Differential.oracle
end SolidityImportSmoke.TransientGuardForwardedTupleModel

def main (args : List String) : IO UInt32 := do
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile
        SolidityImportSmoke.TransientGuardForwardedTupleModel.model selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run
        SolidityImportSmoke.TransientGuardForwardedTupleModel.model
        SolidityImportSmoke.TransientGuardForwardedTupleModel.oracle args
        (configure := Compiler.CompilationModel.SolidityImport.ReentrantCallResponderMocks.configure
          SolidityImportSmoke.TransientGuardForwardedTupleModel.model
          SolidityImportSmoke.TransientGuardForwardedTupleModel.oracle)
