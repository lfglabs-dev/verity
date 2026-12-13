import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel

namespace SolidityImportSmoke.CalldataSliceSelectorArgChecks
open Compiler.CompilationModel

-- `bytesN(<calldata bytes slice>)` arguments of typed external calls are imported (the
-- A/B/C campaign is `check_calldata_slice_selector_arg.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model
  (List.range SolidityImportSmoke.CalldataSliceSelectorArgSequenceModel.model.functions.length)
  .osaka).isOk

-- Outside an ordered argument list (`abi.encodePacked`) the slice conversion keeps the
-- rejection: its range check is not placed relative to the sibling arguments there.
/--
error: CalldataSliceSelectorArgSequence.sol:159:40: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.packed
msg.data[start:]
-/
#guard_msgs in
solidity_import packed from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function packed(uint256)

-- An `abi.encode` whose other arguments cannot write state is not an ordered list either.
/--
error: CalldataSliceSelectorArgSequence.sol:163:34: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.encodedPlain
msg.data[start:end]
-/
#guard_msgs in
solidity_import encodedPlain from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function encodedPlain(uint256,uint256)

-- A slice of a helper call result keeps the rejection: the helper (and its modifiers) would
-- run inside the argument.
/--
error: CalldataSliceSelectorArgSequence.sol:167:78: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.helperBase
_msgData()[start:]
-/
#guard_msgs in
solidity_import helperBase from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function helperBase(address,uint256)

-- A slice of an indexed `bytes[]` element keeps the rejection: the base is neither `msg.data`,
-- a slice, nor a `bytes calldata` identifier.
/--
error: CalldataSliceSelectorArgSequence.sol:175:78: IndexRangeAccess: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.elementBase
items[index][0:4]
-/
#guard_msgs in
solidity_import elementBase from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function elementBase(address,bytes[],uint256)

-- A slice bound with an effect (a helper that writes storage) keeps the rejection.
/--
error: CalldataSliceSelectorArgSequence.sol:184:87: FunctionCall: [solidity-import:unsupported] effectful ABI encoding argument is unsupported
closure: CalldataSliceSelectorArgUnsupported.effectfulBound
_tick(v)
-/
#guard_msgs in
solidity_import effectfulBound from "Contracts/SolidityImportSmoke" entry "CalldataSliceSelectorArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CalldataSliceSelectorArgUnsupported
  function effectfulBound(address,uint256)

end SolidityImportSmoke.CalldataSliceSelectorArgChecks
