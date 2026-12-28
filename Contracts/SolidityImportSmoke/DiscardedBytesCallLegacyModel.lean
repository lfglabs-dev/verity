import Contracts.SolidityImportSmoke.DiscardedBytesCallMocks
import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

/-!
A/B/C legacy driver for `DiscardedBytesCallSequence.sol`: typed `payable` /
`nonpayable` interface calls with scalar arguments and an `abi.encodeCall` bytes
payload, whose single `bytes memory` result is discarded as a whole expression
statement.
-/
namespace SolidityImportSmoke.DiscardedBytesCallLegacyModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote

solidity_import imported from "Contracts/SolidityImportSmoke" entry "DiscardedBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DiscardedBytesCallFixture
  function runPayable(address,address,address,uint256)
  function runNonpayable(address,address,address,uint256)
  function runShortPayload(address,address)
  function runAfterVoidCall(address,address,address)

def model : CompilationModel := imported.model
def oracle : DenoteOracle := SolidityImport.Differential.oracle

end SolidityImportSmoke.DiscardedBytesCallLegacyModel

def main (args : List String) : IO UInt32 := do
  let m := SolidityImportSmoke.DiscardedBytesCallLegacyModel.model
  let o := SolidityImportSmoke.DiscardedBytesCallLegacyModel.oracle
  match args with
  | ["compile", selectorsFile, output] =>
      let parsed ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile selectorsFile))
      let selectors ← IO.ofExcept do
        (← parsed.getArr?).toList.mapM fun j => j.getNat?
      let compiled ← IO.ofExcept (Compiler.CompilationModel.compile m selectors .osaka)
      IO.FS.writeFile output (Compiler.Yul.render (Compiler.emitYulSpilled compiled))
      return 0
  | _ =>
      Compiler.CompilationModel.SolidityImport.SequenceRunner.run m o args
        (configure := SolidityImportSmoke.DiscardedBytesCallMocks.configure m o)
