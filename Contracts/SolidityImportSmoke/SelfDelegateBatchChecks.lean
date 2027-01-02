import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.SolidityImport.ModelResponders

namespace SolidityImportSmoke.SelfDelegateBatchChecks

open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.CompilationModel.SolidityImport.ModelResponders

solidity_profile batchOsaka where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import imported from "Contracts/SolidityImportSmoke"
  entry "SelfDelegateBatchSequence.sol"
  using batchOsaka
  contract SelfDelegateBatchFixture
  function setEngine(address)
  function deposit(address,uint256)
  function borrow(«SelfDelegateBatchFixture.BorrowSpec»)
  function failEmpty()
  function failString()
  function executeBatch(«bytes[]»)
  function dispatchRaw(bytes)
  function readAccount(address)

#guard imported.report.functions.length == 8
#guard imported.report.functions.all (·.denoteCovered)

-- `executeBatch` carries `reentrancyAdversarial`, `allowPostInteractionWrites`, and
-- `solidity_post_call_state_access` (never `reentrancyTrusted`).
#guard
  match imported.model.functions.find? (·.name == "executeBatch") with
  | some fn =>
      fn.reentrancyAdversarial && fn.allowPostInteractionWrites && !fn.reentrancyTrusted &&
        fn.localObligations.any (·.name == "solidity_post_call_state_access")
  | none => false

/-! Direct Denote unit checks for in-place self-`delegatecall`:
* Preserves `msg.sender`, `msg.value`, `thisAddress`, and `immutables` across subcalls.
* Fails closed (`.error`) when recursion fuel is exhausted or when `< 4`-byte / unknown-selector
  payload hits a contract with fallback/receive.
* Reverts with empty data `[]` on `< 4`-byte / unknown-selector payload when no fallback/receive
  exists. -/

private def selfAddr : Nat := 0x1000
private def outerSender : Nat := 0x2000
private def outerValue : Nat := 42
private def immutableTagVal : Nat := 0x123456

private def unitModel : CompilationModel :=
  { name := "SelfDelegateUnit"
    fields := []
    immutables := [{ name := "TAG", ty := .uint256, init := .literal 0 }]
    constructor := none
    functions := [
      { name := "probe"
        params := []
        returnType := none
        returns := [.uint256, .uint256, .uint256]
        isPayable := true
        body := [.returnValues [.caller, .msgValue, .immutable "TAG"]] },
      { name := "probeNonPayable"
        params := []
        returnType := none
        returns := [.uint256]
        isPayable := false
        body := [.return (.immutable "TAG")] },
      { name := "callSelf"
        params := [{ name := "sel", ty := .uint256 }]
        returnType := none
        returns := [.uint256]
        body := [
          .mstore (.literal 0) (.shl (.literal 224) (.param "sel")),
          .ecm (Compiler.ECM.YulMemoryDelegateCall.module "ok")
            [.contractAddress, .literal 0, .literal 4, .literal 0, .literal 0],
          .return (.localVar "ok")
        ] }
    ] }

private def probeSel : Nat := 0x11223344
private def probeNonPayableSel : Nat := 0x22334455
private def callSelfSel : Nat := 0x55667788

private def unitDispatch : List (Nat × FunctionSpec) :=
  match unitModel.functions with
  | [probeFn, probeNonPayableFn, callSelfFn] =>
      [(probeSel, probeFn), (probeNonPayableSel, probeNonPayableFn), (callSelfSel, callSelfFn)]
  | _ => []

private def unitImmutables : String → Verity.Core.Uint256
  | "TAG" => Verity.Core.Uint256.ofNat immutableTagVal
  | _ => 0

private def unitWorld : Verity.ContractState :=
  { Verity.defaultState with
    thisAddress := Verity.Core.Address.ofNat selfAddr
    sender := Verity.Core.Address.ofNat outerSender
    msgValue := Verity.Core.Uint256.ofNat outerValue }

-- `buildSelfDelegateHandler` preserves `msg.sender`, `msg.value`, and `immutables` on a payable target.
#guard
  let h := buildSelfDelegateHandler Differential.oracle unitModel unitDispatch false
    unitImmutables {} 2
  match h [0x11, 0x22, 0x33, 0x44] unitWorld with
  | .ok (true, _, ret, _) =>
      ret == wordBytes outerSender ++ wordBytes outerValue ++ wordBytes immutableTagVal
  | _ => false

-- Non-payable target reverts with empty data `[]` when `msg.value > 0`, and succeeds when `msg.value == 0`.
#guard
  let h := buildSelfDelegateHandler Differential.oracle unitModel unitDispatch false
    unitImmutables {} 2
  let zeroValWorld := { unitWorld with msgValue := Verity.Core.Uint256.ofNat 0 }
  match h [0x22, 0x33, 0x44, 0x55] unitWorld, h [0x22, 0x33, 0x44, 0x55] zeroValWorld with
  | .ok (false, _, [], _), .ok (true, _, ret, _) => ret == wordBytes immutableTagVal
  | _, _ => false

-- Exhausted recursion fuel fails closed with `.error` (never silent `success = false`).
#guard
  let h0 := buildSelfDelegateHandler Differential.oracle unitModel unitDispatch false
    unitImmutables {} 0
  match h0 [0x11, 0x22, 0x33, 0x44] unitWorld with
  | .error _ => true
  | .ok _ => false

-- `< 4`-byte and unknown-selector payloads revert with `[]` when no fallback/receive exists.
#guard
  let h := buildSelfDelegateHandler Differential.oracle unitModel unitDispatch false
    unitImmutables {} 2
  match h [0x11, 0x22] unitWorld, h [0xde, 0xad, 0xbe, 0xef] unitWorld with
  | .ok (false, _, [], _), .ok (false, _, [], _) => true
  | _, _ => false

-- `< 4`-byte and unknown-selector payloads fail closed with `.error` when fallback/receive exists.
#guard
  let h := buildSelfDelegateHandler Differential.oracle unitModel unitDispatch true
    unitImmutables {} 2
  match h [0x11, 0x22] unitWorld, h [0xde, 0xad, 0xbe, 0xef] unitWorld with
  | .error _, .error _ => true
  | _, _ => false

/-! Transport-barrier classifier unit checks for `onlySelfDelegatePostCheckWindows`. -/

private def selfDelegateStmt : Stmt :=
  .ecm (Compiler.ECM.YulMemoryDelegateCall.module "ok")
    [.contractAddress, .literal 0, .literal 0, .literal 0, .literal 0]

private def foreignDelegateStmt : Stmt :=
  .ecm (Compiler.ECM.YulMemoryDelegateCall.module "ok")
    [.param "target", .literal 0, .literal 0, .literal 0, .literal 0]

private def closedStaticCheck : Stmt :=
  .ecm (Compiler.ECM.SolidityStaticCall.boolModule "solv" 0x12345678 1)
    [.param "engine", .param "account"]

private def closedCallCheck : Stmt :=
  .ecm (Compiler.ECM.SolidityLowLevelCall.optionalBoolModule "ok2" 0x12345678 1)
    [.param "engine", .param "account"]

private def transientReset : Stmt := .tstore (.literal 0) (.literal 0)
private def persistentWrite : Stmt := .setStorage "counter" (.literal 1)

-- Positive: self-delegatecall loop followed by transient reset + closed staticcall/call checks.
#guard onlySelfDelegatePostCheckWindows
  [.tstore (.literal 0) (.literal 1),
   .forEach "i" (.literal 2) [selfDelegateStmt],
   transientReset,
   .setStorage "_inBatch" (.literal 0),
   closedStaticCheck,
   closedCallCheck] ["_inBatch"]

-- Negative: `setStorage` to a non-transient field after self-delegatecall stays rejected.
#guard !onlySelfDelegatePostCheckWindows
  [selfDelegateStmt, .setStorage "_inBatch" (.literal 0)] []

-- Negative: arbitrary-target delegatecall is NOT admitted.
#guard !onlySelfDelegatePostCheckWindows [foreignDelegateStmt, transientReset]
-- Negative: a self-delegatecall in the same body does not admit a foreign one beside it.
#guard !onlySelfDelegatePostCheckWindows [selfDelegateStmt, foreignDelegateStmt, transientReset]

-- Negative: persistent `SSTORE` after self-delegatecall stays rejected.
#guard !onlySelfDelegatePostCheckWindows [selfDelegateStmt, persistentWrite]
#guard !onlySelfDelegatePostCheckWindows
  [.forEach "i" (.literal 2) [selfDelegateStmt], persistentWrite]

-- Negative: logs are excluded from `onlySelfDelegatePostCheckWindows` (storage-free `emit` uses `onlyClosedPostDelegateLogWindows`).
#guard !onlySelfDelegatePostCheckWindows [selfDelegateStmt, .emit "Done" [.literal 1]]
#guard !onlySelfDelegatePostCheckWindows [selfDelegateStmt, .rawLog [] (.literal 0) (.literal 0)]

-- Negative: non-closed interaction after self-delegatecall stays rejected.
#guard !onlySelfDelegatePostCheckWindows [selfDelegateStmt, .internalCall "helper" [], transientReset]

-- Fail-closed control: linear slot 0 (< 2^128) via parameterized TransientSlot wrapper
-- in a closure that accesses transient state variable `_inBatch` stays rejected.
/--
error: SelfDelegateBatchSequence.sol:13:22: YulFunctionCall: [solidity-import:unsupported] inline assembly in a closure that accesses transient state variable _inBatch is unsupported
closure: SelfDelegateBatchFixture.badLinearSlotRejected
tload(slot)
-/
#guard_msgs in
solidity_import badLinearSlotForm from "Contracts/SolidityImportSmoke"
  entry "SelfDelegateBatchSequence.sol"
  using batchOsaka
  contract SelfDelegateBatchFixture
  function badLinearSlotRejected()

end SolidityImportSmoke.SelfDelegateBatchChecks
