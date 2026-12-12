import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.PayableRootSequenceModel

namespace SolidityImportSmoke.PayableRootChecks
open Compiler.CompilationModel

-- solc's `stateMutability` sets `isPayable`: the payable roots and `receive()` are payable,
-- the nonpayable and view roots are not (the A/C campaign is `check_payable_root.py`).
#guard SolidityImportSmoke.PayableRootSequenceModel.model.functions.map
    (fun f => (f.name, f.isPayable)) ==
  [("deposit", true), ("tip", true), ("relay", true), ("setGate", false), ("poke", false),
   ("creditOf", false), ("totalReceived", false), ("receive", true)]

-- `receive()` is the receive entrypoint, not a selector-dispatched function: the model takes
-- one selector per other root, the payable roots skip the callvalue check and the others keep it.
#guard match Compiler.CompilationModel.compile SolidityImportSmoke.PayableRootSequenceModel.model
    (List.range 7) .osaka with
  | .ok c => c.receiveEntrypoint.map (·.payable) == some true && c.fallbackEntrypoint.isNone &&
      c.functions.map (·.payable) == [true, true, true, false, false, false, false]
  | .error _ => false

-- A contract without `receive()`: the root names no function.
/--
error: no function PayableRootNoReceive.receive(); candidates: []
-/
#guard_msgs in
solidity_import noReceive from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootNoReceive
  function receive()

-- A payable root of a contract without `receive()` is imported payable.
solidity_import noReceivePayable from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootNoReceive
  function bump()

#guard noReceivePayable.model.functions.map (fun f => (f.name, f.isPayable)) == [("bump", true)]

end SolidityImportSmoke.PayableRootChecks
