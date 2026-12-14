import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.BatchCalldataArraySequenceModel

namespace SolidityImportSmoke.BatchCalldataArrayChecks
open Compiler.CompilationModel

-- Root `bytes[] calldata` arrays used as values are imported (the A/B/C campaign is
-- `check_batch_calldata_array.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.BatchCalldataArraySequenceModel.model
  (List.range SolidityImportSmoke.BatchCalldataArraySequenceModel.model.functions.length)
  .osaka).isOk

-- A storage `string` beside a `bytes[] calldata` encoding argument stays rejected: solc reads it while
-- encoding, interleaved with the element checks, and that order is not modelled.
/--
error: BatchCalldataArraySequence.sol:182:47: Identifier: [solidity-import:unsupported] storage ABI encoding argument beside a calldata bytes[] argument is unsupported
closure: BatchCalldataArrayUnsupported.storageSibling
label
-/
#guard_msgs in
solidity_import storageSibling from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function storageSibling(bytes[])

-- A conjunction of length tests over memory arrays keeps the loop-condition rejection.
/--
error: BatchCalldataArraySequence.sol:187:29: BinaryOperation: [solidity-import:unsupported] a for loop condition must be counter < bound
closure: BatchCalldataArrayUnsupported.memoryBound
i < a.length && i < b.length
-/
#guard_msgs in
solidity_import memoryBound from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function memoryBound(uint256[],uint256[])

-- A disjunction of length tests runs to the longer array and reads past the shorter: not the minimum.
/--
error: BatchCalldataArraySequence.sol:194:29: BinaryOperation: [solidity-import:unsupported] a for loop condition must be counter < bound
closure: BatchCalldataArrayUnsupported.disjunction
i < a.length || i < b.length
-/
#guard_msgs in
solidity_import disjunction from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function disjunction(uint256[],uint256[])

-- A conjunction with a third operand keeps the loop-condition rejection.
/--
error: BatchCalldataArraySequence.sol:202:29: BinaryOperation: [solidity-import:unsupported] a for loop condition must be counter < bound
closure: BatchCalldataArrayUnsupported.threeTests
i < a.length && i < b.length && i < limit
-/
#guard_msgs in
solidity_import threeTests from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function threeTests(uint256[],uint256[],uint256)

-- A helper that reassigns its `bytes[] calldata` parameter: the assignment lowering rejects the target.
/--
error: BatchCalldataArraySequence.sol:209:9: Identifier: [solidity-import:unsupported] assignment target is not scalar storage
closure: BatchCalldataArrayUnsupported.reassigned -> BatchCalldataArrayUnsupported._swap
first
-/
#guard_msgs in
solidity_import reassigned from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function reassigned(bytes[],bytes[])

-- A `bytes[] calldata` copied to a memory array.
/--
error: BatchCalldataArraySequence.sol:219:9: VariableDeclaration: [solidity-import:unsupported] unsupported dynamic memory array local type bytes[]
closure: BatchCalldataArrayUnsupported.toMemory
bytes[] memory copy
-/
#guard_msgs in
solidity_import toMemory from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function toMemory(bytes[])

-- A `bytes[] calldata` returned as the root's own result.
/--
error: BatchCalldataArraySequence.sol:224:16: Identifier: [solidity-import:unsupported] storage or memory path used as a value
closure: BatchCalldataArrayUnsupported.passThrough
payloads
-/
#guard_msgs in
solidity_import passThrough from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function passThrough(bytes[])

-- An event data argument that writes state beside a `bytes[]` element keeps the effectful-argument rejection.
/--
error: BatchCalldataArraySequence.sol:235:24: FunctionCall: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: BatchCalldataArrayUnsupported.bumped
_bump()
-/
#guard_msgs in
solidity_import bumped from "Contracts/SolidityImportSmoke" entry "BatchCalldataArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BatchCalldataArrayUnsupported
  function bumped(bytes[],uint256)

end SolidityImportSmoke.BatchCalldataArrayChecks
