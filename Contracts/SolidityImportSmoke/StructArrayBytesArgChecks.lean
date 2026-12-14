import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.StructArrayBytesArgSequenceModel

namespace SolidityImportSmoke.StructArrayBytesArgChecks
open Compiler.CompilationModel

-- Arrays of structs with `bytes` members inside a calldata struct, as `abi.encode` and typed
-- call arguments, and the struct decoded from a memory buffer by `abi.decode`, are imported
-- (the A/B/C campaign is `check_struct_array_bytes_arg.py`), and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.StructArrayBytesArgSequenceModel.model
  (List.range SolidityImportSmoke.StructArrayBytesArgSequenceModel.model.functions.length)
  .osaka).isOk

-- A helper that takes the struct by memory copies the calldata struct with its array of structs: the
-- copy (a pointer per element, the element heads and every `bytes` payload) is not modelled.
/--
error: StructArrayBytesArgSequence.sol:147:20: VariableDeclaration: [solidity-import:unsupported] memory copies of structs with arrays of structs with bytes members are outside this slice
closure: StructArrayBytesArgUnsupported.viaMemory -> StructArrayBytesArgUnsupported._copy
Batch memory batch
-/
#guard_msgs in
solidity_import viaMemory from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function viaMemory(Batch)

-- A root memory struct parameter with such a member is the same eager copy, made at entry.
/--
error: StructArrayBytesArgSequence.sol:155:26: VariableDeclaration: [solidity-import:unsupported] memory struct parameters with arrays of structs with bytes members are outside this slice
closure: StructArrayBytesArgUnsupported.memoryParam
Batch memory batch
-/
#guard_msgs in
solidity_import memoryParam from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function memoryParam(Batch)

-- An element of the array, and a member of an element, are not read: only the whole array is
-- encoded, sent or measured (`batch.entries.length`).
/--
error: StructArrayBytesArgSequence.sol:160:16: IndexAccess: [solidity-import:unsupported] indexing an array of structs with bytes members inside a struct is outside this slice
closure: StructArrayBytesArgUnsupported.element
batch.entries[0]
-/
#guard_msgs in
solidity_import element from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function element(Batch)

/--
error: StructArrayBytesArgSequence.sol:164:16: IndexAccess: [solidity-import:unsupported] indexing an array of structs with bytes members inside a struct is outside this slice
closure: StructArrayBytesArgUnsupported.elementData
batch.entries[0]
-/
#guard_msgs in
solidity_import elementData from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function elementData(Batch)

-- The struct itself as an `abi.encode` argument keeps its rejection: the array is encoded as a
-- member of an enclosing tuple only when it is the argument.
/--
error: StructArrayBytesArgSequence.sol:168:37: Identifier: [solidity-import:unsupported] arrays of dynamic structs are outside struct ABI encoding
closure: StructArrayBytesArgUnsupported.encodeWhole
batch
-/
#guard_msgs in
solidity_import encodeWhole from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function encodeWhole(Batch)

-- `abi.decode` reads a `bytes memory` buffer; a `bytes calldata` source stays rejected.
/--
error: StructArrayBytesArgSequence.sol:172:41: Identifier: [solidity-import:unsupported] abi.decode of a dynamic struct requires a bytes memory source
closure: StructArrayBytesArgUnsupported.decodeCalldata
payload
-/
#guard_msgs in
solidity_import decodeCalldata from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function decodeCalldata(bytes)

-- Returning the decoded struct encodes it whole, which keeps the rejection of an array of dynamic
-- structs inside a struct.
/--
error: StructArrayBytesArgSequence.sol:177:16: FunctionCall: [solidity-import:unsupported] arrays of dynamic structs are outside struct ABI encoding
closure: StructArrayBytesArgUnsupported.returnWhole
abi.decode(payload, (Batch))
-/
#guard_msgs in
solidity_import returnWhole from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function returnWhole(bytes)

-- A state-changing argument beside the array runs before the pipelines read and check the elements:
-- that order is not modelled.
/--
error: StructArrayBytesArgSequence.sol:181:42: FunctionCall: [solidity-import:unsupported] state-changing ABI encoding argument beside an array of structs with bytes members is unsupported
closure: StructArrayBytesArgUnsupported.beside
_bump()
-/
#guard_msgs in
solidity_import beside from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function beside(Batch)

-- A memory array of structs beside an argument that may write memory (here a helper that assigns
-- to the decoded struct) stays rejected: the encoding reads the elements after that write.
/--
error: StructArrayBytesArgSequence.sol:198:27: MemberAccess: [solidity-import:unsupported] memory array of structs with bytes members ABI encoding argument before a memory-writing sibling is unsupported
closure: StructArrayBytesArgUnsupported.memoryBeside
batch.entries
-/
#guard_msgs in
solidity_import memoryBeside from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function memoryBeside(bytes)

-- Elements with a `string` member are encoded like `bytes` ones but keep their own readers and
-- diagnostics: outside this slice.
/--
error: StructArrayBytesArgSequence.sol:214:5: ArrayTypeName: [solidity-import:unsupported] ABI schema: string fields in arrays of structs inside a struct are unsupported
closure: StructArrayBytesArgUnsupported.stringEntries
Named[]
-/
#guard_msgs in
solidity_import stringEntries from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function stringEntries(Roster)

end SolidityImportSmoke.StructArrayBytesArgChecks
