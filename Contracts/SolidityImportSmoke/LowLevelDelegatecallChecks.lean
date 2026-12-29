import Compiler.SolidityImport.Import

/-!
Low-level `target.delegatecall(data)` (#3265): the declaration, assignment and status-only forms
lower to the closed `YulMemoryDelegateCall` transport on the call's own target, never to the
self-dispatch form, on both pipelines (`LowLevelDelegatecallSequence.sol`, A/B/C in
`check_low_level_delegatecall.py`). The near misses in `LowLevelDelegatecallRejections.sol` keep
located rejections.
-/

namespace SolidityImportSmoke.LowLevelDelegatecallChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "LowLevelDelegatecallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract LowLevelDelegatecallFixture
  function upgradeAndCall(address,bytes)
  function forward(address,bytes)
  function delegated(address,bytes)
  function probe(address,bytes)
  function status(address,bytes)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "LowLevelDelegatecallSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract LowLevelDelegatecallFixture
  function upgradeAndCall(address,bytes)
  function forward(address,bytes)
  function delegated(address,bytes)
  function probe(address,bytes)
  function status(address,bytes)

/-- The first argument of every closed delegatecall transport in `body`. -/
def delegateTargets (body : List Stmt) : List Expr :=
  Stmt.foldList (fun acc stmt _ => match stmt with
    | .ecm mod (target :: _) => if isClosedSelfDelegateCall mod then acc ++ [target] else acc
    | _ => acc) [] body

/-- The number of closed memory-`CALL` transports (`YulMemoryCall`, value-free) in `body`. -/
def memoryCallCount (body : List Stmt) : Nat :=
  Stmt.foldList (fun acc stmt _ => match stmt with
    | .ecm mod _ => if isClosedValueFreeLowLevelCall mod then acc + 1 else acc
    | _ => acc) 0 body

/-- Each named root delegates exactly once, to a target other than `address(this)`, and makes no
value-free `CALL` in its place. -/
def delegatesOnceExternally (model : CompilationModel) (name : String) : Bool :=
  match model.functions.find? (·.name == name) with
  | none => false
  | some fn =>
      let targets := delegateTargets fn.body
      targets.length == 1 && memoryCallCount fn.body == 0 &&
        targets.all fun | .contractAddress => false | _ => true

#guard ["upgradeAndCall", "forward", "delegated", "probe", "status"].all
  (delegatesOnceExternally viaIr.model)
#guard ["upgradeAndCall", "forward", "delegated", "probe", "status"].all
  (delegatesOnceExternally legacy.model)

solidity_profile rejectionsProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

-- Near misses: a `gas` option, the bare statement, a storage write after the transport, an
-- effectful receiver, and the forwarding revert over a reassigned length or another buffer.
/--
error: LowLevelDelegatecallRejections.sol:11:23: FunctionCallOptions: [solidity-import:unsupported] external contract calls are outside this slice
closure: LowLevelDelegatecallRejections.gasOption
target.delegatecall{gas: 1000}
-/
#guard_msgs in
solidity_import gasForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function gasOption(address,bytes)

/--
error: LowLevelDelegatecallRejections.sol:16:9: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: LowLevelDelegatecallRejections.statementForm
target.delegatecall
-/
#guard_msgs in
solidity_import statementForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function statementForm(address,bytes)

/--
error: LowLevelDelegatecallRejections.sol:20:5: FunctionDefinition: [solidity-import:unsupported] storage reads, storage writes and logs after an external CALL are supported only when every external interaction of the function is a closed transport: another interaction follows a CALL that may re-enter this contract
closure: LowLevelDelegatecallRejections.writeAfter
function writeAfter(address target, bytes calldata data) external {
        (bool ok, ) = target.delegatecall(data);
-/
#guard_msgs in
solidity_import writeAfterForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function writeAfter(address,bytes)

/--
error: LowLevelDelegatecallRejections.sol:32:23: FunctionCall: [solidity-import:unsupported] low-level call operands require explicit evaluation-order support
closure: LowLevelDelegatecallRejections.effectfulTarget
rotate()
-/
#guard_msgs in
solidity_import effectfulTargetForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function effectfulTarget(bytes)

/--
error: LowLevelDelegatecallRejections.sol:42:17: YulFunctionCall: [solidity-import:unsupported] Yul revert with revert data is supported only for a literal range below 0x40 that this Yul block wrote on every path
closure: LowLevelDelegatecallRejections.reassignedLength
revert(add(32, ret), size)
-/
#guard_msgs in
solidity_import reassignedLengthForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function reassignedLength(address,bytes)

/--
error: LowLevelDelegatecallRejections.sol:52:17: YulFunctionCall: [solidity-import:unsupported] Yul revert with revert data is supported only for a literal range below 0x40 that this Yul block wrote on every path
closure: LowLevelDelegatecallRejections.otherBuffer
revert(add(32, ret), size)
-/
#guard_msgs in
solidity_import otherBufferForm from "Contracts/SolidityImportSmoke"
  entry "LowLevelDelegatecallRejections.sol"
  using rejectionsProfile
  contract LowLevelDelegatecallRejections
  function otherBuffer(address,bytes,bytes)

end SolidityImportSmoke.LowLevelDelegatecallChecks
