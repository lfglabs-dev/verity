import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.PayableRootSequenceModel

namespace SolidityImportSmoke.PayableRootChecks
open Compiler.CompilationModel

-- solc's `stateMutability` sets `isPayable`: the payable roots and `receive()` are payable, the
-- nonpayable and the view roots are not (the A/B/C campaign is `check_payable_root.py`).
#guard SolidityImportSmoke.PayableRootSequenceModel.model.functions.map
    (fun f => (f.name, f.isPayable)) ==
  [("deposit", true), ("tip", true), ("paid", true), ("relay", true), ("setGate", false),
   ("poke", false), ("creditOf", false), ("totalReceived", false), ("held", false),
   ("receive", true)]

-- `receive()` is the receive entrypoint, not a selector-dispatched function: the compiled model
-- takes one selector per other root, the payable roots skip the callvalue check and the others
-- keep it.
#guard match Compiler.CompilationModel.compile SolidityImportSmoke.PayableRootSequenceModel.model
    (List.range 9) .osaka with
  | .ok c => c.receiveEntrypoint.map (·.payable) == some true && c.fallbackEntrypoint.isNone &&
      c.functions.map (·.payable) ==
        [true, true, true, true, false, false, false, false, false]
  | .error _ => false

-- A contract without `receive()`: the root names no function.
/--
error: no function PayableRootNoReceive.receive(); candidates: []
-/
#guard_msgs (whitespace := lax) in
solidity_import noReceive from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootNoReceive
  function receive()

-- A contract without `fallback`: the root names no function.
/--
error: no function PayableRootNoReceive.fallback(); candidates: []
-/
#guard_msgs (whitespace := lax) in
solidity_import noFallback from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootNoReceive
  function fallback()

-- A contract with a parameterless payable `fallback()` imports both its payable root and its
-- payable fallback entrypoint (`isPayable == true`), compiling with `fallbackEntrypoint`.
solidity_import withFallbackBoth from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootWithFallback
  function bump()
  function fallback()

#guard withFallbackBoth.model.functions.map (fun f => (f.name, f.isPayable)) ==
  [("bump", true), ("fallback", true)]

#guard match Compiler.CompilationModel.compile withFallbackBoth.model [0x927c69d6] .osaka with
  | .ok c => c.fallbackEntrypoint.map (·.payable) == some true && c.receiveEntrypoint.isNone &&
      c.functions.map (·.payable) == [true]
  | .error _ => false

-- A payable root of a contract without `receive()` is imported payable, and so is one of a
-- contract that has `fallback()` (the root is not the fallback).
solidity_import noReceivePayable from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootNoReceive
  function bump()

#guard noReceivePayable.model.functions.map (fun f => (f.name, f.isPayable)) == [("bump", true)]

solidity_import withFallbackPayable from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootWithFallback
  function bump()

#guard withFallbackPayable.model.functions.map (fun f => (f.name, f.isPayable)) ==
  [("bump", true)]

-- A contract with no state variables: its payable roots were rejected ("payable entry points
-- require value-transfer semantics"); they import payable like any other.
solidity_import statelessPayable from "Contracts/SolidityImportSmoke" entry "PayableRootSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract PayableRootStateless
  function accept()
  function echo()

#guard statelessPayable.model.functions.map (fun f => (f.name, f.isPayable)) ==
  [("accept", true), ("echo", true)]

end SolidityImportSmoke.PayableRootChecks
