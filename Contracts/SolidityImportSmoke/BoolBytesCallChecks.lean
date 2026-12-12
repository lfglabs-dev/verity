import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.BoolBytesCallSequenceModel

namespace SolidityImportSmoke.BoolBytesCallChecks
open Compiler.CompilationModel

-- Typed calls returning `(bool, bytes memory)` destructured into locals (with `{value: v}`,
-- named arguments in declared order and reordered, positional, elided components, `view`),
-- `verifyCallResult` on the returned buffer, `bytes memory` and `uint64[] calldata` event
-- arguments and a `bytes memory` root return are imported (the A/C campaign is
-- `check_bool_bytes_call.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.BoolBytesCallSequenceModel.model
  (List.range SolidityImportSmoke.BoolBytesCallSequenceModel.model.functions.length)
  .osaka).isOk

-- Every root is on the Denote route (`executableStmtListCovered`).
#guard SolidityImportSmoke.BoolBytesCallSequenceModel.imported.report.functions.length == 11 &&
  SolidityImportSmoke.BoolBytesCallSequenceModel.imported.report.functions.all (·.denoteCovered)

-- `executeAction` and `relayPositional` are payable roots; `relayReordered` is not.
#guard SolidityImportSmoke.BoolBytesCallSequenceModel.model.functions.filterMap
  (fun f => if f.isPayable then some f.name else none) == ["fund", "executeAction", "relayPositional"]

-- A `gas` call option keeps the rejection: the stipend semantics are not modelled.
/--
error: BoolBytesCallSequence.sol:246:40: FunctionCallOptions: [solidity-import:unsupported] external call options other than a single `value` are outside this slice
closure: BoolBytesCallUnsupported.gasOption
CallRelay(relayHop).relay{value: 1, gas: 50000}
-/
#guard_msgs in
solidity_import gasOption from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function gasOption(address,bytes)

-- A call value that calls a state-changing helper keeps the rejection.
/--
error: BoolBytesCallSequence.sol:252:73: FunctionCall: [solidity-import:unsupported] an external call value with calls or assignments requires explicit evaluation-order support
closure: BoolBytesCallUnsupported.statefulValue
_bump()
-/
#guard_msgs in
solidity_import statefulValue from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function statefulValue(address,bytes)

-- The returned buffer is bound once: reassigning it is rejected.
/--
error: BoolBytesCallSequence.sol:258:19: VariableDeclaration: [solidity-import:unsupported] reassigned call return data locals are outside this slice
closure: BoolBytesCallUnsupported.reassigned
bytes memory data
-/
#guard_msgs in
solidity_import reassigned from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function reassigned(address,bytes)

-- Assigning the result to existing locals keeps a rejection.
/--
error: BoolBytesCallSequence.sol:266:22: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: BoolBytesCallUnsupported.existingLocals
CallRelay(relayHop).relay
-/
#guard_msgs in
solidity_import existingLocals from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function existingLocals(address,bytes)

-- Out-of-order named arguments of a typed value call that cannot be reordered (one of them
-- calls a state-changing helper) are rejected instead of being encoded in source order.
/--
error: BoolBytesCallSequence.sol:270:9: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: BoolBytesCallUnsupported.effectfulReorder
IPayee(payee).pay{value: 3}({b: _bump(), a: x})
-/
#guard_msgs in
solidity_import effectfulReorder from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function effectfulReorder(address,uint256)

end SolidityImportSmoke.BoolBytesCallChecks
