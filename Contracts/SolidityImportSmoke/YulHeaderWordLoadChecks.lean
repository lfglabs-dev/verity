import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.YulHeaderWordLoadSequenceModel

namespace SolidityImportSmoke.YulHeaderWordLoadChecks
open Compiler.CompilationModel

-- A load over the length word and the payload is imported (the A/B/C campaign is
-- `check_yul_header_word_load.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.YulHeaderWordLoadSequenceModel.model
  (List.range SolidityImportSmoke.YulHeaderWordLoadSequenceModel.model.functions.length)
  .osaka).isOk

-- Another allocation follows the parameter.
/--
error: YulHeaderWordLoadRejections.sol:14:21: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload: byte-buffer read range is not proved within the payload
closure: YulHeaderWordLoadRejections.notLast -> YulHeaderWordLoadRejections._raw
mload(add(p, 2))
-/
#guard_msgs in
solidity_import notLast from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function notLast(bytes,bytes)

-- The function allocates memory.
/--
error: YulHeaderWordLoadRejections.sol:14:21: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload: byte-buffer read range is not proved within the payload
closure: YulHeaderWordLoadRejections.afterEncoding -> YulHeaderWordLoadRejections._raw
mload(add(p, 2))
-/
#guard_msgs in
solidity_import afterEncoding from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function afterEncoding(bytes)

-- A calldata copy of unknown length.
/--
error: YulHeaderWordLoadRejections.sol:14:21: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload: byte-buffer read range is not proved within the payload
closure: YulHeaderWordLoadRejections.copied -> YulHeaderWordLoadRejections._raw
mload(add(p, 2))
-/
#guard_msgs in
solidity_import copied from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function copied(bytes)

-- A payload known to be shorter than the bytes read.
/--
error: YulHeaderWordLoadRejections.sol:14:21: YulFunctionCall: [solidity-import:unsupported] unsupported Yul builtin mload: byte-buffer read range is not proved within the payload
closure: YulHeaderWordLoadRejections.oneByte -> YulHeaderWordLoadRejections._raw
mload(add(p, 2))
-/
#guard_msgs in
solidity_import oneByte from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function oneByte(bytes1)

-- A dirty enum.
/--
error: YulHeaderWordLoadRejections.sol:42:13: YulAssignment: [solidity-import:unsupported] Yul assignment to enum variable e is unsupported
closure: YulHeaderWordLoadRejections.anEnum
e := mload(add(p, 2))
-/
#guard_msgs in
solidity_import anEnum from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function anEnum(bytes)

-- A dirty `address` through the legacy pipeline.
/--
error: YulHeaderWordLoadRejections.sol:50:13: YulAssignment: [solidity-import:unsupported] Yul assignment to narrow local a is unsupported
closure: YulHeaderWordLoadRejections.anAddress
a := mload(add(p, 20))
-/
#guard_msgs in
solidity_import anAddress from "Contracts/SolidityImportSmoke" entry "YulHeaderWordLoadRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulHeaderWordLoadRejections
  function anAddress(bytes)

end SolidityImportSmoke.YulHeaderWordLoadChecks
