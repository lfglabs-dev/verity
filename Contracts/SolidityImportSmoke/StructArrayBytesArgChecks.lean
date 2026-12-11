import Compiler.SolidityImport.Import
import Contracts.SolidityImportSmoke.StructArrayBytesArgSequenceModel

namespace SolidityImportSmoke.StructArrayBytesArgChecks
open Compiler.CompilationModel

-- A calldata array of structs with a `bytes` member, member of a calldata struct, passed
-- whole as a typed external call argument is imported (the A/C campaign is
-- `check_struct_array_bytes_arg.py`) and every root compiles.
#guard (Compiler.CompilationModel.compile
  SolidityImportSmoke.StructArrayBytesArgSequenceModel.model
  (List.range SolidityImportSmoke.StructArrayBytesArgSequenceModel.model.functions.length)
  .osaka).isOk

-- A memory copy of a calldata struct holding such an array keeps the rejection.
/--
error: StructArrayBytesArgSequence.sol:142:20: VariableDeclaration: [solidity-import:unsupported] memory copies of structs with arrays of structs with bytes members are outside this slice
closure: StructArrayBytesArgUnsupported.viaMemory -> StructArrayBytesArgUnsupported._copy
Bundle memory bundle
-/
#guard_msgs in
solidity_import viaMemory from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function viaMemory(StructArrayBytesArgUnsupported.Bundle)

-- A `memory` root parameter of such a struct keeps the rejection.
/--
error: StructArrayBytesArgSequence.sol:150:26: VariableDeclaration: [solidity-import:unsupported] memory struct parameters with arrays of structs with bytes members are outside this slice
closure: StructArrayBytesArgUnsupported.memoryParam
Bundle memory bundle
-/
#guard_msgs in
solidity_import memoryParam from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function memoryParam(StructArrayBytesArgUnsupported.Bundle)

-- Indexing such an array keeps the rejection: only the whole array is an encoding argument.
/--
error: StructArrayBytesArgSequence.sol:155:16: IndexAccess: [solidity-import:unsupported] index requires a struct-array member
closure: StructArrayBytesArgUnsupported.element
bundle.grants[0]
-/
#guard_msgs in
solidity_import element from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function element(StructArrayBytesArgUnsupported.Bundle)

-- A root parameter `S[]` whose `S` has a `bytes` member keeps the rejection.
/--
error: StructArrayBytesArgSequence.sol:26:9: ElementaryTypeName: [solidity-import:unsupported] ABI schema: unsupported scalar bytes
closure: StructArrayBytesArgUnsupported.rootArray
bytes
-/
#guard_msgs in
solidity_import rootArray from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function rootArray(«IGrantRegistry.Grant[]»)

-- `abi.encode` of the whole struct keeps the rejection.
/--
error: StructArrayBytesArgSequence.sol:163:37: Identifier: [solidity-import:unsupported] arrays of structs with bytes members are outside whole-struct ABI encoding; pass the array member itself
closure: StructArrayBytesArgUnsupported.encodeWhole
bundle
-/
#guard_msgs in
solidity_import encodeWhole from "Contracts/SolidityImportSmoke" entry "StructArrayBytesArgSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StructArrayBytesArgUnsupported
  function encodeWhole(StructArrayBytesArgUnsupported.Bundle)

end SolidityImportSmoke.StructArrayBytesArgChecks
