import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.ValueCallOptionsSequenceModel

namespace SolidityImportSmoke.ValueCallOptionsChecks
open Compiler.CompilationModel

-- Typed calls `I(a).f{value: v}(args)`, low-level `a.call{value: v}(payload)` assigned to
-- existing locals, and `bytesN(d)` / `keccak256(d)` event arguments of a `bytes calldata` `d`
-- are imported (the A/C campaign is `check_value_call_options.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.ValueCallOptionsSequenceModel.model
  (List.range SolidityImportSmoke.ValueCallOptionsSequenceModel.model.functions.length)
  .osaka).isOk

-- A `gas` call option keeps the rejection: the stipend semantics are not modelled.
/--
error: ValueCallOptionsSequence.sol:179:9: FunctionCallOptions: [solidity-import:unsupported] external call options other than a single `value` are outside this slice
closure: ValueCallOptionsUnsupported.gasOption
IValueVault(vault).deposit{value: msg.value, gas: 50000}
-/
#guard_msgs in
solidity_import gasOption from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function gasOption(address)

-- A call value that calls a state-changing helper keeps the rejection.
/--
error: ValueCallOptionsSequence.sol:183:43: FunctionCall: [solidity-import:unsupported] an external call value with calls or assignments requires explicit evaluation-order support
closure: ValueCallOptionsUnsupported.statefulValue
_bump()
-/
#guard_msgs in
solidity_import statefulValue from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function statefulValue(address)

-- A low-level call with a `gas` option keeps the rejection.
/--
error: ValueCallOptionsSequence.sol:187:21: FunctionCallOptions: [solidity-import:unsupported] low-level call options other than a single `value` are outside this slice
closure: ValueCallOptionsUnsupported.lowLevelGas
target.call{value: 1, gas: 50000}
-/
#guard_msgs in
solidity_import lowLevelGas from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function lowLevelGas(address,bytes)

-- `bytesN` of a helper call result in an event keeps the rejection.
/--
error: ValueCallOptionsSequence.sol:191:32: FunctionCall: [solidity-import:unsupported] event arguments currently require total scalar expressions
closure: ValueCallOptionsUnsupported.helperSelector
bytes4(_data(data))
-/
#guard_msgs in
solidity_import helperSelector from "Contracts/SolidityImportSmoke" entry "ValueCallOptionsSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ValueCallOptionsUnsupported
  function helperSelector(address,bytes)

end SolidityImportSmoke.ValueCallOptionsChecks
