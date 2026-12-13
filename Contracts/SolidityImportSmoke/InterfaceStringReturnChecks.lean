import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.InterfaceStringReturnSequenceModel

namespace SolidityImportSmoke.InterfaceStringReturnChecks
open Compiler.CompilationModel

-- Typed external `view` calls returning `string` / `bytes` inside `string.concat`, `bytes.concat`
-- and `abi.encodePacked` are imported (the A/B/C campaign is `check_interface_string_return.py`)
-- and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.InterfaceStringReturnSequenceModel.model
  (List.range SolidityImportSmoke.InterfaceStringReturnSequenceModel.model.functions.length)
  .osaka).isOk

-- A `string` result bound to a local, outside an encoding builtin's argument list, keeps the
-- rejection.
/--
error: InterfaceStringReturnSequence.sol:101:27: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: InterfaceStringReturnUnsupported.localResult
IStringSource(source).name
-/
#guard_msgs in
solidity_import localResult from "Contracts/SolidityImportSmoke" entry "InterfaceStringReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceStringReturnUnsupported
  function localResult()

-- A callee that may write state is not a `staticcall`: only `view` and `pure` callees are admitted
-- as concat arguments.
/--
error: InterfaceStringReturnSequence.sol:108:42: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: InterfaceStringReturnUnsupported.stateChanging
IStringMutator(source).rename
-/
#guard_msgs in
solidity_import stateChanging from "Contracts/SolidityImportSmoke" entry "InterfaceStringReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceStringReturnUnsupported
  function stateChanging()

-- `abi.encode` is not one of the encoding builtins this admits.
/--
error: InterfaceStringReturnSequence.sol:113:33: MemberAccess: [solidity-import:unsupported] external contract calls are outside this slice
closure: InterfaceStringReturnUnsupported.encoded
IStringSource(source).blob
-/
#guard_msgs in
solidity_import encoded from "Contracts/SolidityImportSmoke" entry "InterfaceStringReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceStringReturnUnsupported
  function encoded(uint256)

-- A callee's `string` handed back as the root's own result keeps the rejection.
/--
error: InterfaceStringReturnSequence.sol:118:16: MemberAccess: [solidity-import:unsupported] typed interface staticcall must return exactly one uint256, uint8..uint248, int256, int8..int248, bytes1..bytes32, bool, enum or address
closure: InterfaceStringReturnUnsupported.forwarded
IStringSource(source).name
-/
#guard_msgs in
solidity_import forwarded from "Contracts/SolidityImportSmoke" entry "InterfaceStringReturnSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InterfaceStringReturnUnsupported
  function forwarded()

end SolidityImportSmoke.InterfaceStringReturnChecks
