import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke and fail-closed located rejection checks for whole-struct storage copy
and `delete` on structs with `string`/`bytes` members (#3028):
- Exact issue `#3028` reproduction on `solc 0.8.28+commit.7893614a` (`cancun`, `viaIR := false` & `true`)
- Packed scalar + multiple `string`/`bytes` members across 1-key mapping, 2-key mapping,
  top-level struct, dynamic-only struct, and ERC-7201 raw-slot struct on both `0.8.28` and `0.8.34`
- Located rejections for structs combining `string`/`bytes` with mappings, dynamic arrays,
  fixed arrays, opaque members, memory-literal assignment, and storage-to-memory copy.
-/
namespace SolidityImportSmoke.StructStringCopyDeleteChecks

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

solidity_profile solc0828ViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834ViaIR where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile solc0834Legacy where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import repro0828Legacy from "Contracts/SolidityImportSmoke" entry "StructStringCopyDelete.sol"
  using solc0828Legacy
  contract StructStringCopy
  function move(uint256,uint256)

solidity_import repro0828ViaIR from "Contracts/SolidityImportSmoke" entry "StructStringCopyDelete.sol"
  using solc0828ViaIR
  contract StructStringCopy
  function move(uint256,uint256)

solidity_import layouts0834ViaIR from "Contracts/SolidityImportSmoke" entry "StructStringCopyDelete.sol"
  using solc0834ViaIR
  contract StructStringCopyLayouts
  function copyMapping(uint256,uint256)
  function copyMappingViaAlias(uint256,uint256)
  function moveMapping(uint256,uint256)
  function deleteMapping(uint256)
  function copyNested(uint256,uint256,uint256,uint256)
  function deleteNested(uint256,uint256)
  function copyTop()
  function selfCopyTop()
  function deleteTop()
  function copyDynamicOnly(uint256,uint256)
  function deleteDynamicOnly(uint256)
  function copyRaw(uint256,uint256)
  function deleteRaw(uint256)
  function copyCrossLayout(uint256)

solidity_import layouts0834Legacy from "Contracts/SolidityImportSmoke" entry "StructStringCopyDelete.sol"
  using solc0834Legacy
  contract StructStringCopyLayouts
  function copyMapping(uint256,uint256)
  function moveMapping(uint256,uint256)
  function deleteMapping(uint256)
  function copyRaw(uint256,uint256)
  function deleteRaw(uint256)

/--
error: StructStringCopyDeleteRejections.sol:57:16: IndexAccess: [solidity-import:unsupported] cannot delete mapping struct with mapping members
closure: StructStringCopyRejections.deleteWithMapping
withMappings[k]
-/
#guard_msgs in
solidity_import rejDeleteMapping from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function deleteWithMapping(uint256)

/--
error: StructStringCopyDeleteRejections.sol:61:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringCopyRejections.copyWithDynArray
withDynArrays[to]
-/
#guard_msgs in
solidity_import rejCopyDynArray from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function copyWithDynArray(uint256,uint256)

/--
error: StructStringCopyDeleteRejections.sol:65:16: IndexAccess: [solidity-import:unsupported] cannot delete mapping struct with dynamic-array members
closure: StructStringCopyRejections.deleteWithDynArray
withDynArrays[k]
-/
#guard_msgs in
solidity_import rejDeleteDynArray from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function deleteWithDynArray(uint256)

/--
error: StructStringCopyDeleteRejections.sol:69:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringCopyRejections.copyWithOpaque
withOpaques[to]
-/
#guard_msgs in
solidity_import rejCopyOpaque from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function copyWithOpaque(uint256,uint256)

/--
error: StructStringCopyDeleteRejections.sol:73:16: IndexAccess: [solidity-import:unsupported] cannot delete mapping struct with opaque members
closure: StructStringCopyRejections.deleteWithOpaque
withOpaques[k]
-/
#guard_msgs in
solidity_import rejDeleteOpaque from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function deleteWithOpaque(uint256)

/--
error: StructStringCopyDeleteRejections.sol:77:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringCopyRejections.copyWithFixedArray
withFixedArrays[to]
-/
#guard_msgs in
solidity_import rejCopyFixed from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function copyWithFixedArray(uint256,uint256)

/--
error: StructStringCopyDeleteRejections.sol:81:16: IndexAccess: [solidity-import:unsupported] cannot delete mapping struct with fixed-array members
closure: StructStringCopyRejections.deleteWithFixedArray
withFixedArrays[k]
-/
#guard_msgs in
solidity_import rejDeleteFixed from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function deleteWithFixedArray(uint256)

/--
error: StructStringCopyDeleteRejections.sol:85:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringCopyRejections.assignMemoryLiteral
plains[k]
-/
#guard_msgs in
solidity_import rejAssignMemory from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function assignMemoryLiteral(uint256)

/--
error: StructStringCopyDeleteRejections.sol:89:26: IndexAccess: [solidity-import:unsupported] struct storage read requires a scalar-member struct layout
closure: StructStringCopyRejections.readToMemory
plains[k]
-/
#guard_msgs in
solidity_import rejReadMemory from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function readToMemory(uint256)

/--
error: StructStringCopyDeleteRejections.sol:95:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringCopyRejections.copyRawWithFixed
$.items[to]
-/
#guard_msgs in
solidity_import rejCopyRawFixed from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function copyRawWithFixed(uint256,uint256)

/--
error: StructStringCopyDeleteRejections.sol:100:16: IndexAccess: [solidity-import:unsupported] cannot delete struct with members outside this slice
closure: StructStringCopyRejections.deleteRawWithFixed
$.items[k]
-/
#guard_msgs in
solidity_import rejDeleteRawFixed from "Contracts/SolidityImportSmoke" entry "StructStringCopyDeleteRejections.sol"
  using solc0834ViaIR
  contract StructStringCopyRejections
  function deleteRawWithFixed(uint256)

end SolidityImportSmoke.StructStringCopyDeleteChecks
