import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.SequenceRunner

namespace SolidityImportSmoke.TerminalInputWindowChecks
open Compiler.CompilationModel Denote SolidityImport

solidity_import imported from "Contracts/SolidityImportSmoke" entry "TerminalInputWindow.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TerminalInputWindow

private def echoBytes (bytes : List UInt8) : Option (List UInt8) := do
  let cert ← imported.report.certifiedDispatch
  let table ← (SequenceRunner.certifiedSourceDispatch imported.model cert).toOption
  let tx : DenoteTransaction :=
    { sender := 42, thisAddress := 123, blockTimestamp := 100, functionSelector := 0, args := [] }
  let result ← (denoteRaw Differential.oracle imported.model table bytes tx Verity.defaultState).toOption
  guard result.success
  result.returnData

#guard echoBytes [] == some []
#guard echoBytes [0xaa, 0, 0xbb, 0, 0xcc] == some [0xaa, 0, 0xbb, 0, 0xcc]

/-- In non-wrapping byte offsets, a full padding MSTORE writes beyond the rounded
call input, even when every input byte is initialized. `tail` is the payload start. -/
theorem fullPadStoreExtendsPastInput (tail n : Nat) :
    tail + n ≤ tail + (n + 31) / 32 * 32 ∧
    tail + (n + 31) / 32 * 32 < tail + n + 32 := by
  omega

-- A word-shaped frame has no physical payload, even when its argument list happens to be empty.
#guard (executeRawCalldataCopy Differential.oracle [] { world := Verity.defaultState, bindings := [] }
  Compiler.ECM.RawCalldataCopy.module [.literal 0]).isOk == false

-- Exercise the word-shaped runner on the actual imported body, not just the copy primitive.
#guard match imported.model.functions.find? (·.name == "fallback") with
  | some fn => match Transactions.executeTracedBody Differential.oracle [] Verity.defaultState [] fn.body with
    | .error msg => msg == "whole calldata copy requires a raw frame"
    | .ok _ => false
  | none => false

#guard match imported.model.functions.find? (·.name == "window") with
  | some fn => fn.body.any fun
    | .ecm mod [.caller, .literal 1, .literal 100, .literal 36, .literal 0, .literal 0] =>
      match mod.byteTransport with | some (.yulMemoryValueCall _) => true | _ => false
    | _ => false
  | _ => false

end SolidityImportSmoke.TerminalInputWindowChecks
