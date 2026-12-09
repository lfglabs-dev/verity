import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Checks for the terminal-forwarding primitives (`TerminalForward.sol`): the frame's
`callvalue()` and a `delegatecall(gas(), target, ...)` over a memory payload.

The import is inlined here rather than imported from `TerminalForwardModel`, so the mutation
campaign can rebuild this file against a mutated importer: a `Model` module would be a stale
olean under mutation. -/
namespace SolidityImportSmoke.TerminalForwardChecks

open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport

solidity_import imported from "Contracts/SolidityImportSmoke" entry "TerminalForward.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract TerminalForward
  function valueOf()
  function forward(address,uint256)
  function stored()

private def model : CompilationModel := imported.model

-- `callvalue()` is the frame's own value: reading it opens no interaction and leaves no
-- obligation behind.
#guard match model.functions.find? (·.name == "valueOf") with
  | some fn =>
      !fn.reentrancyTrusted && !fn.reentrancyAdversarial && !fn.allowPostInteractionWrites &&
        fn.localObligations.isEmpty
  | none => false

-- A `delegatecall(gas(), target, ...)` over a memory payload is an arbitrary-target interaction:
-- the function carries the trailing-call reentrancy obligation and is trusted only because no
-- storage write or log follows it.
#guard match model.functions.find? (·.name == "forward") with
  | some fn =>
      fn.reentrancyTrusted && !fn.allowPostInteractionWrites &&
        fn.localObligations.any (·.name == "solidity_trailing_low_level_call_reentrancy")
  | none => false

-- The self-only CEI and `multicall`-loop exceptions must see a delegate to any other account as
-- an arbitrary interaction, not as `address(this).delegatecall`.
#guard !isClosedSelfDelegateCallTo (Compiler.ECM.YulMemoryDelegateCall.module "r")
  [.localVar "t", .literal 0, .literal 0, .literal 0, .literal 0]
#guard isClosedSelfDelegateCallTo (Compiler.ECM.YulMemoryDelegateCall.module "r")
  [.contractAddress, .literal 0, .literal 0, .literal 0, .literal 0]
#guard !isClosedSelfDelegateCallTo (Compiler.ECM.YulMemoryCall.module true "r")
  [.contractAddress, .literal 0, .literal 0, .literal 0, .literal 0]

private def rootNames : List String := model.functions.map (·.name)
#guard ["valueOf", "forward", "stored"].all rootNames.contains

/-! ## Denote execution at an explicit call value -/

private def self : Nat := 0xc0ffee
private def user : Nat := 0x1111

private def noByteCalls : Denote.ByteCallEnvironment :=
  { gas := some 30000000, adversary := none }

/-- Answer a `.delegatecall` exactly as the test expects and record nothing: any deviation in
kind, target, caller, value or calldata makes the child revert, so the caller's success bit is the
conjunction of every property under test. -/
private def observeDelegate (target value caller : Nat) (calldata : List UInt8)
    (request : ByteExternalCall.Request) (world : Verity.ContractState) :
    ByteExternalCall.Response Verity.ContractState Verity.StorageKey :=
  if request.kind == .delegatecall && request.target == target % 2^160 &&
      request.value == value && request.caller == caller && request.calldata == calldata then
    .success world [1] []
  else .revert [] []

private def observingEnvironment (target value caller : Nat) (calldata : List UInt8) :
    Denote.ByteCallEnvironment :=
  { gas := some 30000000
    adversary := some
      { respond := observeDelegate target value caller calldata
        valid := by
          intro request before
          unfold observeDelegate
          split <;> simp [ByteExternalCall.Response.valid] } }

/-- Run a root with an explicit `msgValue` and byte-call environment. -/
private def runAt (name : String) (args : List Nat) (msgValue : Nat := 0)
    (env : Denote.ByteCallEnvironment := noByteCalls) : Option (Bool × List UInt8) :=
  match model.functions.find? (·.name == name) with
  | none => none
  | some fn =>
      let tx : Denote.DenoteTransaction :=
        { sender := user, msgValue, thisAddress := self, blockTimestamp := 100,
          functionSelector := 0x12345678, args }
      let initial := Transactions.beginTransaction (Denote.withTransactionContext Verity.defaultState tx)
      match Denote.bindExternalParams 0 fn.bindingParams args with
      | none => some (false, [])
      | some bindings =>
          match Transactions.executeBody SolidityImport.Differential.oracle
              (Denote.effectiveFields model) initial bindings fn.body model.errors env with
          | .ok r => some (r.success, r.data)
          | .error _ => none

-- A nonzero call value is read as that value, not as zero and not as a constant.
#guard runAt "valueOf" [] 5 == some (true, Denote.wordBytes 5)
#guard runAt "valueOf" [] 0 == some (true, Denote.wordBytes 0)
#guard runAt "valueOf" [] (2 ^ 200) == some (true, Denote.wordBytes (2 ^ 200))

/-! ## The delegatecall transport

`forward(target, word)` delegates `abi.encode(word)` (32 bytes at the payload) to `target`. The
adversary answers only when kind, target (mod `2^160`), inherited caller, inherited value and the
exact calldata all match, so `1` is the conjunction and `0` a mismatch. -/

#guard runAt "forward" [0xabc, 7] 0 (observingEnvironment 0xabc 0 user (Denote.wordBytes 7)) ==
  some (true, Denote.wordBytes 1)

-- The same request answered by an adversary that expects a different target: the delegate fails.
#guard runAt "forward" [0xabc, 7] 0 (observingEnvironment 0xdef 0 user (Denote.wordBytes 7)) ==
  some (true, Denote.wordBytes 0)

-- The frame's value is inherited by the delegate, so a mismatch in `value` fails the request.
#guard runAt "forward" [0xabc, 7] 0 (observingEnvironment 0xabc 5 user (Denote.wordBytes 7)) ==
  some (true, Denote.wordBytes 0)

-- A different caller is a different request.
#guard runAt "forward" [0xabc, 7] 0
    (observingEnvironment 0xabc 0 (user + 1) (Denote.wordBytes 7)) ==
  some (true, Denote.wordBytes 0)

-- The calldata is exactly the payload, not a padded or prefixed copy.
#guard runAt "forward" [0xabc, 7] 0 (observingEnvironment 0xabc 0 user (Denote.wordBytes 8)) ==
  some (true, Denote.wordBytes 0)

end SolidityImportSmoke.TerminalForwardChecks
