import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Verity.Core.Model.DenoteRawDispatch

namespace SolidityImportSmoke.WholeCalldataAppendChecks
open Compiler.CompilationModel Denote SolidityImport ByteExternalCall
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_import imported from "Contracts/SolidityImportSmoke" entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function forwardAtOffset()
  function fallback()
  function declaredResult(bytes32, uint256)

-- The fallback root is selected explicitly by declaration kind and stays payable.
#guard match imported.model.functions.find? (·.name == "fallback") with
  | some fn => fn.isPayable && fn.params.isEmpty
  | none => false

#guard !imported.report.hasUnsupported

/-- Word bytes of four metadata words, left-aligned as stored by the trailing `mstore`s. -/
private def metaWords (w0 w1 w2 w3 : Nat) : List UInt8 :=
  wordBytes w0 ++ wordBytes w1 ++ wordBytes w2 ++ wordBytes w3

/-- Configured adversary for the proxy-style fallback: the beacon `staticcall` returns the
implementation word 17, and the `delegatecall` must receive exactly the whole input frame followed
by the first `trailingLength` bytes of the four metadata words, with the outer caller and value. -/
private def responderResponse (ok : Bool) (ret : List UInt8)
    (r : Request) (w : Verity.ContractState) :
    Response Verity.ContractState Verity.StorageKey :=
  if r.kind == .staticcall then
    .success w (wordBytes 17) []
  else if ok then
    .success w ret []
  else
    .revert ret []

private def responder (input suffix : List UInt8) (ok : Bool) (ret : List UInt8) :
    Adversary Verity.ContractState Verity.StorageKey where
  accepts r _ :=
    (r.kind == .staticcall && r.target == 7 &&
      r.calldata == [0x5c, 0x60, 0xda, 0x1b]) ||
    (r.kind == .delegatecall && r.target == 17 && r.caller == 5 && r.value == 7 &&
      r.calldata == input ++ suffix)
  respond := responderResponse ok ret
  valid r w := by
    by_cases hs : (r.kind == .staticcall) = true
    · simp [responderResponse, hs, Response.valid]
    · by_cases ho : ok = true <;> simp [responderResponse, hs, ho, Response.valid]

/-- The `declaredResult` callee: target 7 must receive exactly `calldata`. -/
private def declaredResponder (calldata : List UInt8) (ok : Bool) :
    Adversary Verity.ContractState Verity.StorageKey where
  accepts r _ := r.kind == .delegatecall && r.target == 7 && r.calldata == calldata
  respond _ w := if ok then .success w [0xaa] [] else .revert [0xaa] []
  valid r w := by by_cases ho : ok = true <;> simp [ho, Response.valid]

private def immutableValue (trailingLength : Nat) (w0 w1 w2 w3 : Nat)
    (name : String) : Verity.Core.Uint256 :=
  match name with
  | "beacon" => Verity.Core.Uint256.ofNat 7
  | "trailingLength" => Verity.Core.Uint256.ofNat trailingLength
  | "word0" => Verity.Core.Uint256.ofNat w0
  | "word1" => Verity.Core.Uint256.ofNat w1
  | "word2" => Verity.Core.Uint256.ofNat w2
  | "word3" => Verity.Core.Uint256.ofNat w3
  | _ => 0

private def observeFallback (input : List UInt8) (trailingLength : Nat)
    (w0 w1 w2 w3 : Nat) (ok : Bool) (ret : List UInt8) :
    Option (Bool × List UInt8) := do
  let fn ← imported.model.functions.find? (·.name == "fallback")
  let baseWorld : Verity.ContractState :=
    { Verity.defaultState with
        sender := 5
        thisAddress := 3
        msgValue := 7
        calldataSize := Verity.Core.Uint256.ofNat input.length }
  let metadata := metaWords w0 w1 w2 w3
  let st : DenoteState :=
    { world := Transactions.enterFrame baseWorld
      bindings := []
      rawCalldata := some input
      immutable := immutableValue trailingLength w0 w1 w2 w3
      errors := imported.model.errors
      selector := 0
      byteCallGas := some 1000000
      byteCallAdversary := some (responder input (metadata.take trailingLength) ok ret) }
  let result ← (Transactions.finishFrame (Transactions.beginTransaction baseWorld)
    (execStmtList Differential.oracle imported.model.fields st fn.body)).toOption
  return (result.success, result.data)

private def observeForwardAtOffset (input : List UInt8) : Option (Bool × List UInt8) := do
  let fn ← imported.model.functions.find? (·.name == "forwardAtOffset")
  let baseWorld : Verity.ContractState :=
    { Verity.defaultState with
        sender := 5
        thisAddress := 3
        msgValue := 7
        calldataSize := Verity.Core.Uint256.ofNat input.length }
  let suffix := wordBytes 0x1111 ++ (wordBytes 0x2222).take 8
  let st : DenoteState :=
    { world := Transactions.enterFrame baseWorld
      bindings := []
      rawCalldata := some input
      immutable := immutableValue 0 0 0 0 0
      errors := imported.model.errors
      selector := 0
      byteCallGas := some 1000000
      byteCallAdversary := some (responder input suffix true [0xaa]) }
  let result ← (Transactions.finishFrame (Transactions.beginTransaction baseWorld)
    (execStmtList Differential.oracle imported.model.fields st fn.body)).toOption
  return (result.success, result.data)

-- A nonzero destination offset 0x80: the copied frame and two metadata words are forwarded
-- starting at 0x80 with the changed size 0x80 + input.length + 40; success data is exact.
#guard observeForwardAtOffset [0x01, 0x02] == some (true, [0xaa])

-- Whole input frame plus a 60-byte prefix of the metadata suffix; the remaining 68 stored
-- metadata bytes (including the nonzero w1 suffix and w2/w3) are never forwarded.
#guard observeFallback [0xa1, 0, 0xb2] 60
    0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff00
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
    0x2222 0x3333 true [0xde, 0xad] ==
  some (true, [0xde, 0xad])

-- Exact failure data is forwarded byte-for-byte.
#guard observeFallback [0x01] 60 1 2 3 4 false [0xbe, 0xef, 0x00] ==
  some (false, [0xbe, 0xef, 0x00])

-- The source guard `if gt(trailingLength_, 128) { revert(0, 0) }`: all 128 initialized metadata
-- bytes are forwarded, one more reverts with empty data before delegating.
#guard observeFallback [0x01] 128 1 2 3 4 true [0xaa] == some (true, [0xaa])
#guard observeFallback [0x01] 129 1 2 3 4 true [0xaa] == some (false, [])

/-- `declaredResult(a, n)` with `a = 0x11..11`: `let r := delegatecall(...)` binds the result. -/
private def observeDeclaredResult (n : Nat) (ok : Bool) : Option (Bool × List UInt8) := do
  let fn ← imported.model.functions.find? (·.name == "declaredResult")
  let word := List.replicate 32 (0x11 : UInt8)
  let input := [0, 0, 0, 0] ++ word ++ wordBytes n
  let baseWorld : Verity.ContractState :=
    { Verity.defaultState with
        sender := 5
        thisAddress := 3
        msgValue := 7
        calldataSize := Verity.Core.Uint256.ofNat input.length }
  let bindings ← bindRaw 0 fn input
  let st : DenoteState :=
    { world := Transactions.enterFrame baseWorld
      bindings
      rawCalldata := some input
      errors := imported.model.errors
      selector := 0
      byteCallGas := some 1000000
      byteCallAdversary := some (declaredResponder (input ++ word.take n) ok) }
  let result ← (Transactions.finishFrame (Transactions.beginTransaction baseWorld)
    (execStmtList Differential.oracle imported.model.fields st fn.body)).toOption
  return (result.success, result.data)

#guard observeDeclaredResult 31 true == some (true, [0xaa])
#guard observeDeclaredResult 32 false == some (false, [0xaa])
#guard observeDeclaredResult 33 true == some (false, [])

-- The emitted transport bounds its complete footprint.
#guard Compiler.ECM.RawCalldataAppend.window? 0 3 4 ==
  some ⟨4, 131⟩
#guard (Compiler.ECM.RawCalldataAppend.window? (2 ^ 32 - 131) 3 4).isSome
#guard (Compiler.ECM.RawCalldataAppend.window? (2 ^ 32 - 130) 3 4).isNone
#guard (Compiler.ECM.RawCalldataAppend.window? (2 ^ 256 - 1) 3 1).isNone

-- A missing raw frame or a stale physical size is an instrumentation error, never stale memory.
private def noRawState : DenoteState := { world := Verity.defaultState, bindings := [] }
private def staleWorld : Verity.ContractState :=
  { Verity.defaultState with
      calldataSize := Verity.Core.Uint256.ofNat 2 }
private def staleState : DenoteState :=
  { world := staleWorld, bindings := [], rawCalldata := some [1] }
#guard (executeRawCalldataAppend Differential.oracle [] noRawState
    (Compiler.ECM.RawCalldataAppend.module 1) 1 [.literal 0, .literal 1]).isOk == false
#guard (executeRawCalldataAppend Differential.oracle [] staleState
    (Compiler.ECM.RawCalldataAppend.module 1) 1 [.literal 0, .literal 1]).isOk == false


-- Fail-closed near-misses of `declaredResult`: non-consecutive metadata stores, a statement after
-- the terminal switch, and a trimmed error path never become a whole-calldata append transport;
-- a length the source does not bound by the metadata words is refused where it is used.
/--
error: WholeCalldataAppend.sol:94:29: YulLiteral: [solidity-import:unsupported] Yul calldatacopy source offset must be calldatasize()
closure: WholeCalldataAppendFixture.missingStoreRejected
0
-/
#guard_msgs in
solidity_import missingStoreForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function missingStoreRejected(bytes32, bytes32, uint256)

/--
error: WholeCalldataAppend.sol:109:29: YulLiteral: [solidity-import:unsupported] Yul calldatacopy source offset must be calldatasize()
closure: WholeCalldataAppendFixture.continuationRejected
0
-/
#guard_msgs in
solidity_import continuationForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function continuationRejected(bytes32, uint256)

/--
error: WholeCalldataAppend.sol:124:29: YulLiteral: [solidity-import:unsupported] Yul calldatacopy source offset must be calldatasize()
closure: WholeCalldataAppendFixture.trimmedReturnRejected
0
-/
#guard_msgs in
solidity_import trimmedReturnForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function trimmedReturnRejected(bytes32, uint256)

/--
error: WholeCalldataAppend.sol:139:52: YulIdentifier: [solidity-import:unsupported] delegatecall metadata length must be a literal of at most 32 or guarded by `if gt(length, bound) { revert(0, 0) }` with such a bound right before the calldatacopy
closure: WholeCalldataAppendFixture.unguardedLengthRejected
n
-/
#guard_msgs in
solidity_import unguardedLengthForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function unguardedLengthRejected(bytes32, uint256)

/--
error: WholeCalldataAppend.sol:152:52: YulLiteral: [solidity-import:unsupported] delegatecall metadata length must be a literal of at most 32 or guarded by `if gt(length, bound) { revert(0, 0) }` with such a bound right before the calldatacopy
closure: WholeCalldataAppendFixture.overlongLiteralRejected
33
-/
#guard_msgs in
solidity_import overlongLiteralForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function overlongLiteralRejected(bytes32)

/--
error: WholeCalldataAppend.sol:166:52: YulIdentifier: [solidity-import:unsupported] delegatecall metadata length must be a literal of at most 32 or guarded by `if gt(length, bound) { revert(0, 0) }` with such a bound right before the calldatacopy
closure: WholeCalldataAppendFixture.looseGuardRejected
n
-/
#guard_msgs in
solidity_import looseGuardForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function looseGuardRejected(bytes32, uint256)

/--
error: WholeCalldataAppend.sol:180:52: YulIdentifier: [solidity-import:unsupported] delegatecall metadata length must be a literal of at most 32 or guarded by `if gt(length, bound) { revert(0, 0) }` with such a bound right before the calldatacopy
closure: WholeCalldataAppendFixture.otherGuardRejected
n
-/
#guard_msgs in
solidity_import otherGuardForm from "Contracts/SolidityImportSmoke"
  entry "WholeCalldataAppend.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WholeCalldataAppendFixture
  function otherGuardRejected(bytes32, uint256, uint256)

end SolidityImportSmoke.WholeCalldataAppendChecks
