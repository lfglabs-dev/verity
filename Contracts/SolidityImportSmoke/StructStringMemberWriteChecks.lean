import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke and fail-closed located rejection checks for `string`/`bytes` members of storage structs
(#3102): per-member writes and reads, and whole-struct assignment from a struct literal.
- Exact issue `#3102` reproduction (`StructStringWrite`, 4/4 functions) on the Hardhat 3 default
  profile (`solc 0.8.28+commit.7893614a`, `cancun`, `viaIR := false`, `optimizerRuns := none`) and on
  `0.8.34` via-IR.
- 2-key mapping and top-level structs with `string` and `bytes` members on both pipelines.
- Located rejections for a `string` member under a nested struct member, a literal beside a
  dynamic-array member, named literal arguments with a state write, a memory `string` reference
  beside a stateful argument, and assignment from a memory struct variable.
-/
namespace SolidityImportSmoke.StructStringMemberWriteChecks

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

solidity_import repro0828Legacy from "Contracts/SolidityImportSmoke" entry "StructStringMemberWrite.sol"
  using hardhat0828Legacy
  contract StructStringWrite
  function setLiteral(uint256,string)
  function setMember(uint256,string)
  function text(uint256)
  function account(uint256)

solidity_import repro0834ViaIR from "Contracts/SolidityImportSmoke" entry "StructStringMemberWrite.sol"
  using solc0834ViaIR
  contract StructStringWrite
  function setLiteral(uint256,string)
  function setMember(uint256,string)
  function text(uint256)
  function account(uint256)

solidity_import layouts0834ViaIR from "Contracts/SolidityImportSmoke" entry "StructStringMemberWrite.sol"
  using solc0834ViaIR
  contract StructStringMemberLayouts
  function setNestedLiteral(uint256,string,bytes)
  function setNestedNamed(uint256,string)
  function setTopMember(string)
  function copyTopToNested(uint256)
  function deleteTopLabel()
  function nestedLabel(uint256)
  function topLabelLength()

solidity_import layouts0834Legacy from "Contracts/SolidityImportSmoke" entry "StructStringMemberWrite.sol"
  using solc0834Legacy
  contract StructStringMemberLayouts
  function setNestedLiteral(uint256,string,bytes)
  function setNestedNamed(uint256,string)
  function setTopMember(string)
  function copyTopToNested(uint256)
  function deleteTopLabel()
  function nestedLabel(uint256)
  function topLabelLength()

/--
error: StructStringMemberWriteRejections.sol:33:9: MemberAccess: [solidity-import:unsupported] string/bytes member inner.label under a nested storage struct member is outside this slice
closure: StructStringMemberRejections.writeNestedLabel
outers[k].inner.label
-/
#guard_msgs in
solidity_import rejNestedLabel from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteRejections.sol"
  using solc0834ViaIR
  contract StructStringMemberRejections
  function writeNestedLabel(uint256,string)

/--
error: StructStringMemberWriteRejections.sol:37:9: IndexAccess: [solidity-import:unsupported] whole struct storage assignment requires a scalar-member struct layout
closure: StructStringMemberRejections.assignWithArray
withArrays[k]
-/
#guard_msgs in
solidity_import rejWithArray from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteRejections.sol"
  using solc0834ViaIR
  contract StructStringMemberRejections
  function assignWithArray(uint256,string)

/--
error: StructStringMemberWriteRejections.sol:41:22: FunctionCall: [solidity-import:unsupported] named struct constructor with stateful or assignment argument is outside this slice
closure: StructStringMemberRejections.namedStatefulArgument
Entry({text: text, account: _bump()})
-/
#guard_msgs in
solidity_import rejNamedStateful from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteRejections.sol"
  using solc0834ViaIR
  contract StructStringMemberRejections
  function namedStatefulArgument(uint256,string)

/--
error: StructStringMemberWriteRejections.sol:45:37: Identifier: [solidity-import:unsupported] struct constructor string/bytes memory reference beside a stateful argument is outside this slice
closure: StructStringMemberRejections.memoryReferenceBesideCall
text
-/
#guard_msgs in
solidity_import rejMemoryReference from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteRejections.sol"
  using solc0834Legacy
  contract StructStringMemberRejections
  function memoryReferenceBesideCall(uint256,string)

/--
error: StructStringMemberWriteRejections.sol:16:9: VariableDeclaration: [solidity-import:unsupported] unsupported flat struct member type string
closure: StructStringMemberRejections.assignFromMemoryStruct
string text
-/
#guard_msgs in
solidity_import rejMemoryStruct from "Contracts/SolidityImportSmoke" entry "StructStringMemberWriteRejections.sol"
  using solc0834ViaIR
  contract StructStringMemberRejections
  function assignFromMemoryStruct(uint256,string)

end SolidityImportSmoke.StructStringMemberWriteChecks
