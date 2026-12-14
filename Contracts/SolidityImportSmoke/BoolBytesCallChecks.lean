import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.BoolBytesCallSequenceModel

namespace SolidityImportSmoke.BoolBytesCallChecks
open Compiler.CompilationModel

-- Typed external calls returning `(bool, bytes memory)`, destructured into locals, with and
-- without `{value: v}`, are imported (the A/B/C campaign is `check_bool_bytes_call.py`) and every
-- root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.BoolBytesCallSequenceModel.model
  (List.range SolidityImportSmoke.BoolBytesCallSequenceModel.model.functions.length)
  .osaka).isOk

-- A `gas` call option keeps the rejection: the stipend semantics are not modelled.
/--
error: BoolBytesCallSequence.sol:177:40: FunctionCallOptions: [solidity-import:unsupported] external call options other than a single `value` are outside this slice
closure: BoolBytesCallUnsupported.gasOption
IRelay(relay).relay{value: 1, gas: 50000}
-/
#guard_msgs in
solidity_import gasOption from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function gasOption(address,address,bytes)

-- A call value that calls a state-changing helper keeps the rejection.
/--
error: BoolBytesCallSequence.sol:186:67: FunctionCall: [solidity-import:unsupported] an external call value with calls or assignments requires explicit evaluation-order support
closure: BoolBytesCallUnsupported.statefulValue
_bump()
-/
#guard_msgs in
solidity_import statefulValue from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function statefulValue(address,address,bytes)

-- A `bytes` result that is assigned again keeps the rejection: the buffer is the call's return
-- data, not a variable.
/--
error: BoolBytesCallSequence.sol:192:19: VariableDeclaration: [solidity-import:unsupported] reassigned call return data locals are outside this slice
closure: BoolBytesCallUnsupported.reassigned
bytes memory data
-/
#guard_msgs in
solidity_import reassigned from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function reassigned(address,address,bytes)

-- A result assigned to locals declared earlier (not destructured in a declaration) keeps the
-- rejection.
/--
error: BoolBytesCallSequence.sol:203:22: MemberAccess: [solidity-import:unsupported] typed interface staticcall tuple return elements must be uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address
closure: BoolBytesCallUnsupported.existingLocals
IRelay(relay).relay
-/
#guard_msgs in
solidity_import existingLocals from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function existingLocals(address,address,bytes)

-- A result other than `(bool, bytes memory)` is not this shape.
/--
error: BoolBytesCallSequence.sol:207:45: MemberAccess: [solidity-import:unsupported] typed interface staticcall tuple return elements must be uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address
closure: BoolBytesCallUnsupported.wordFirst
IWordRelay(relay).relayWord
-/
#guard_msgs in
solidity_import wordFirst from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function wordFirst(address,address,bytes)

-- An operand that writes state keeps the rejection: the call's operands are encoded in an order
-- this does not model for effects.
/--
error: BoolBytesCallSequence.sol:213:60: FunctionCall: [solidity-import:unsupported] effectful operands in a typed external (bool, bytes memory) call are outside this slice
closure: BoolBytesCallUnsupported.effectfulOperand
address(uint160(_bump()))
-/
#guard_msgs in
solidity_import effectfulOperand from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function effectfulOperand(address,bytes)

-- Named arguments out of declared order whose operands may both fail are not reordered, and
-- encoding them as written would be wrong: solc encodes in parameter order.
/--
error: BoolBytesCallSequence.sol:225:13: FunctionCall: [solidity-import:unsupported] named arguments in typed external (scalar, bytes memory) call are outside this slice
closure: BoolBytesCallUnsupported.namedUnordered
IRelay(relay).relay({callData: callData, target: address(uint160(x + 1))})
-/
#guard_msgs in
solidity_import namedUnordered from "Contracts/SolidityImportSmoke" entry "BoolBytesCallSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolBytesCallUnsupported
  function namedUnordered(address,uint256,bytes)

end SolidityImportSmoke.BoolBytesCallChecks
