import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.ValueCallOptionsSequenceModel

namespace SolidityImportSmoke.ValueCallOptionsChecks
open Compiler.CompilationModel

-- Typed calls `I(a).f{value: v}(args)` (positional and with named arguments), low-level
-- `a.call{value: v}(payload)` assigned to existing locals, and `bytesN(d)` / `keccak256(d)` event
-- arguments of a `bytes calldata` `d` are imported (the A/B/C campaign is
-- `check_value_call_options.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.ValueCallOptionsSequenceModel.model
  (List.range SolidityImportSmoke.ValueCallOptionsSequenceModel.model.functions.length)
  .osaka).isOk

-- A `gas` call option keeps the rejection: the stipend semantics are not modelled.
/--
error: ValueCallOptionsSequence.sol:170:9: FunctionCallOptions: [solidity-import:unsupported] external call options other than a single `value` are outside this slice
closure: ValueCallOptionsUnsupported.gasOption
IValueVault(vault).deposit{value: msg.value, gas: 50000}
-/
#guard_msgs in
solidity_import gasOption from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function gasOption(address)

-- A call value that calls a state-changing helper keeps the rejection: it would have to be
-- evaluated between the receiver and the arguments.
/--
error: ValueCallOptionsSequence.sol:174:43: FunctionCall: [solidity-import:unsupported] an external call value with calls or assignments requires explicit evaluation-order support
closure: ValueCallOptionsUnsupported.statefulValue
_bump()
-/
#guard_msgs in
solidity_import statefulValue from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function statefulValue(address)

-- The same holds for a low-level call with a `gas` option beside `value`.
/--
error: ValueCallOptionsSequence.sol:178:21: FunctionCallOptions: [solidity-import:unsupported] low-level call options other than a single `value` are outside this slice
closure: ValueCallOptionsUnsupported.lowLevelGas
target.call{value: 1, gas: 50000}
-/
#guard_msgs in
solidity_import lowLevelGas from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function lowLevelGas(address,bytes)

-- Named arguments out of declared order whose operands do not commute (an effectful one) are not
-- reordered, and encoding them as written would be wrong: solc encodes in parameter order.
/--
error: ValueCallOptionsSequence.sol:182:9: FunctionCall: [solidity-import:unsupported] named call arguments are outside this slice
closure: ValueCallOptionsUnsupported.effectfulReorder
IValueVault(vault).depositWith{value: 3}({note: _bump(), id: uint256(uint160(msg.sender)), tag: tag})
-/
#guard_msgs in
solidity_import effectfulReorder from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function effectfulReorder(address,uint256)

-- `bytes4` of a helper's result is not a read of a `bytes calldata` identifier: the helper may do
-- anything, so the event argument keeps the rejection.
/--
error: ValueCallOptionsSequence.sol:186:32: FunctionCall: [solidity-import:unsupported] event arguments currently require total scalar expressions
closure: ValueCallOptionsUnsupported.helperSelector
bytes4(_data(data))
-/
#guard_msgs in
solidity_import helperSelector from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function helperSelector(address,bytes)

-- `bytes4` of a memory copy keeps the rejection: other event arguments could write that memory.
/--
error: ValueCallOptionsSequence.sol:191:32: FunctionCall: [solidity-import:unsupported] event arguments currently require total scalar expressions
closure: ValueCallOptionsUnsupported.memorySelector
bytes4(copy)
-/
#guard_msgs in
solidity_import memorySelector from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function memorySelector(address,bytes)

-- A value call to a function with return values is not the statement form this admits.
/--
error: ValueCallOptionsSequence.sol:195:16: FunctionCallOptions: [solidity-import:unsupported] external contract calls are outside this slice
closure: ValueCallOptionsUnsupported.valuedResult
IValueQuote(vault).quote{value: 1}
-/
#guard_msgs in
solidity_import valuedResult from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function valuedResult(address)

end SolidityImportSmoke.ValueCallOptionsChecks
