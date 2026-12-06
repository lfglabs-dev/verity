import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke and fail-closed located rejection checks for `bytesN` (N < 32) members of storage structs
(#3105), packed in their lanes as solc packs them.
- Exact issue `#3105` reproduction (`PackedLayout`, 2/2 functions, ERC-7201 `.slot :=` pointer) on
  the Hardhat 3 default profile (`solc 0.8.28+commit.7893614a`, `cancun`, `viaIR := false`,
  `optimizerRuns := none`) and on `0.8.34` via-IR.
- `bytes1` / `bytes4` / `bytes16` / `bytes31` members of top-level, mapping and 2-key mapping
  structs on both pipelines.
- Located rejections for compound assignment on a mapping struct member, whole-struct copy between
  mapping entries and a mapping struct copied into memory.
-/
namespace SolidityImportSmoke.StructBytesNMemberChecks

solidity_profile hardhat0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := none
  bytecodeHash := "ipfs"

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

solidity_import repro0828Legacy from "Contracts/SolidityImportSmoke" entry "StructBytesNMember.sol"
  using hardhat0828Legacy
  contract PackedLayout
  function setKey(bytes32,bytes32)
  function key()

solidity_import repro0834ViaIR from "Contracts/SolidityImportSmoke" entry "StructBytesNMember.sol"
  using solc0834ViaIR
  contract PackedLayout
  function setKey(bytes32,bytes32)
  function key()

solidity_import layouts0834ViaIR from "Contracts/SolidityImportSmoke" entry "StructBytesNMember.sol"
  using solc0834ViaIR
  contract StructBytesNLayouts
  function setTop(bytes32)
  function setEntry(uint256,bytes32)
  function setNested(uint256,bytes16)
  function deleteTopHalf()
  function topHalf()
  function entryWide(uint256)
  function nestedHalf(uint256)

solidity_import layouts0828Legacy from "Contracts/SolidityImportSmoke" entry "StructBytesNMember.sol"
  using hardhat0828Legacy
  contract StructBytesNLayouts
  function setTop(bytes32)
  function setEntry(uint256,bytes32)
  function setNested(uint256,bytes16)
  function deleteTopHalf()
  function topHalf()
  function entryWide(uint256)
  function nestedHalf(uint256)

/--
error: StructBytesNMemberRejections.sol:16:9: MemberAccess: [solidity-import:unsupported] member assignment requires an unsigned scalar member
closure: StructBytesNMemberRejections.orHalf
entries[k].half
-/
#guard_msgs in
solidity_import rejCompound from "Contracts/SolidityImportSmoke" entry "StructBytesNMemberRejections.sol"
  using solc0834ViaIR
  contract StructBytesNMemberRejections
  function orHalf(uint256,bytes16)

/--
error: StructBytesNMemberRejections.sol:8:9: VariableDeclaration: [solidity-import:unsupported] unsupported flat struct storage member half
closure: StructBytesNMemberRejections.copyEntry
bytes16 half
-/
#guard_msgs in
solidity_import rejCopy from "Contracts/SolidityImportSmoke" entry "StructBytesNMemberRejections.sol"
  using solc0834ViaIR
  contract StructBytesNMemberRejections
  function copyEntry(uint256,uint256)

/--
error: StructBytesNMemberRejections.sol:8:9: VariableDeclaration: [solidity-import:unsupported] unsupported flat struct storage member half
closure: StructBytesNMemberRejections.entryMemory
bytes16 half
-/
#guard_msgs in
solidity_import rejMemory from "Contracts/SolidityImportSmoke" entry "StructBytesNMemberRejections.sol"
  using solc0834ViaIR
  contract StructBytesNMemberRejections
  function entryMemory(uint256)

end SolidityImportSmoke.StructBytesNMemberChecks
