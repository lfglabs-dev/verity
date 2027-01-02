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

-- The model's side of the rule for bytes past the payload, on lowered statements alone: nothing
-- between the end of the parameter's decoding and the load may write memory above `0x3f`.
section LoweredRoot
open SolidityImport.Lowering

private def decoded : List Stmt :=
  [.mstore (.literal 64) (.localVar "end"),
   .mstore (.add (.add (.localVar "p") (.literal 32)) (.localVar "n")) (.literal 0)]
private def load : List Stmt :=
  [.letVar "size" (.localVar "n"), .letVar "w" (.mload (.localVar "p"))]
private def write : Stmt := .mstore (.mload (.literal 64)) (.literal 1)
private def quiet (between : List Stmt) : Bool :=
  loadBeforeAnyWrite (decoded ++ between) "p" "n" "size"

#guard quiet load
#guard quiet (.mstore (.literal 0) (.literal 1) :: .mstore (.literal 32) (.literal 1) :: load)
#guard quiet (.setStorage "x" (.literal 1) :: .require (.localVar "n") "m" :: load)
#guard quiet (load ++ [write])
-- A branch that ends the execution may write; one that continues, or holds the load, may not.
#guard quiet (.ite (.localVar "c") [write, .revertEmpty] [] :: load)
#guard quiet [.ite (.localVar "c") load [write]]
#guard !quiet (.ite (.localVar "c") [write] [] :: load)
#guard !quiet [.ite (.localVar "c") (write :: load ++ [.stop]) []]
-- An iteration before the load's may have run what follows it.
#guard quiet [.forEach "i" (.literal 2) load]
#guard !quiet [.forEach "i" (.literal 2) (load ++ [write])]
#guard !quiet [.forEach "i" (.literal 2) [.ite (.localVar "c") (write :: load ++ [.stop]) []]]
#guard !quiet [.forEachWhile "i" (.literal 2) (.localVar "c") (load ++ [write])]
#guard !quiet (.forEach "i" (.literal 2) [write] :: load)
-- Moving the free memory pointer, writing across `0x40`, and every other memory writer.
#guard !quiet (.mstore (.literal 64) (.literal 128) :: load)
#guard !quiet (.mstore (.literal 33) (.literal 1) :: load)
#guard !quiet (.mstore (.localVar "x") (.literal 1) :: load)
#guard !quiet (.calldatacopy (.literal 0) (.literal 0) (.literal 32) :: load)
#guard !quiet (.returndataCopy (.literal 0) (.literal 0) (.literal 32) :: load)
#guard !quiet (.emit "E" [] :: load)
#guard !quiet (.rawLog [] (.literal 0) (.literal 0) :: load)
#guard !quiet (.internalCall "f" [] :: load)
#guard !quiet (.letVar "y" (.internalCall "f" []) :: load)
#guard !quiet (.letVar "y" (.call (.literal 0) (.literal 0) (.literal 0) (.literal 0) (.literal 0)
  (.literal 0) (.literal 0)) :: load)
-- Neither the decoding nor the load is found.
#guard !loadBeforeAnyWrite (decoded ++ load) "q" "n" "size"
#guard !quiet []

end LoweredRoot

end SolidityImportSmoke.YulHeaderWordLoadChecks
