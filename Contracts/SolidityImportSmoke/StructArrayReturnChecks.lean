import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke and fail-closed located rejection checks for root results of `S[] memory` struct arrays
(#3030): named and unnamed results, scalar-member structs and structs with `string`/`bytes` members.
- Exact issue `#3030` reproduction (`StructArrayReturn.first`, named result, `string` member) on the
  Hardhat 3 default profile (`solc 0.8.28+commit.7893614a`, `cancun`, `viaIR := false`,
  `optimizerRuns := none`), with its unnamed and scalar-member variants, and on `0.8.34` via-IR.
- Located rejections for a member read of such an element, `delete` of an element, a stateful
  storage source, a helper result, a struct-constructor source, and a signed scalar member beside
  a `string` member and in a flat struct.
-/
namespace SolidityImportSmoke.StructArrayReturnChecks

solidity_profile hardhat0828Legacy where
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

solidity_import structArrayReturn0828Legacy from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using hardhat0828Legacy
  contract StructArrayReturn
  function first(uint256)

solidity_import unnamedStructArrayReturn0828Legacy from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using hardhat0828Legacy
  contract UnnamedStructArrayReturn
  function first(uint256)

solidity_import scalarStructArrayReturn0828Legacy from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using hardhat0828Legacy
  contract ScalarStructArrayReturn
  function first(uint256)

solidity_import unnamedScalarStructArrayReturn0828Legacy from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using hardhat0828Legacy
  contract UnnamedScalarStructArrayReturn
  function first(uint256)

solidity_import structArrayReturn0828ViaIR from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using solc0828ViaIR
  contract StructArrayReturn
  function first(uint256)

solidity_import unnamedStructArrayReturn0828ViaIR from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using solc0828ViaIR
  contract UnnamedStructArrayReturn
  function first(uint256)

solidity_import scalarStructArrayReturn0828ViaIR from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using solc0828ViaIR
  contract ScalarStructArrayReturn
  function first(uint256)

solidity_import unnamedScalarStructArrayReturn0828ViaIR from "Contracts/SolidityImportSmoke" entry "StructArrayReturn.sol"
  using solc0828ViaIR
  contract UnnamedScalarStructArrayReturn
  function first(uint256)

/--
error: StructArrayReturnRejections.sol:38:16: IndexAccess: [solidity-import:unsupported] an element of a memory struct array whose struct has string or bytes members is outside this slice (only whole-element assignment from storage)
closure: StructArrayReturnRejections.readMember
r[0]
-/
#guard_msgs in
solidity_import rejReadMember from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function readMember(uint256)

/--
error: StructArrayReturnRejections.sol:44:16: IndexAccess: [solidity-import:unsupported] delete of an element of a memory struct array whose struct has string or bytes members is outside this slice
closure: StructArrayReturnRejections.deleteElement
r[0]
-/
#guard_msgs in
solidity_import rejDeleteElement from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function deleteElement(uint256)

/--
error: StructArrayReturnRejections.sol:49:16: IndexAccess: [solidity-import:unsupported] stateful or assignment storage struct source is unsupported
closure: StructArrayReturnRejections.statefulSource
notes[_bump()]
-/
#guard_msgs in
solidity_import rejStatefulSource from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function statefulSource()

/--
error: StructArrayReturnRejections.sol:53:13: FunctionCall: [solidity-import:unsupported] a memory struct array whose struct has string or bytes members must be new S[](length) or a local or named result of that array type
closure: StructArrayReturnRejections.helperResult
_make(n)
-/
#guard_msgs in
solidity_import rejHelperResult from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function helperResult(uint256)

/--
error: StructArrayReturnRejections.sol:58:16: FunctionCall: [solidity-import:unsupported] an element of a memory struct array whose struct has string or bytes members can only be assigned a storage struct of that type
closure: StructArrayReturnRejections.constructorSource
Note(address(uint160(k)), "x")
-/
#guard_msgs in
solidity_import rejConstructorSource from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function constructorSource(uint256)

/--
error: StructArrayReturnRejections.sol:61:61: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type struct StructArrayReturnRejections.Signed[]
closure: StructArrayReturnRejections.signedMember
Signed[] memory r
-/
#guard_msgs in
solidity_import rejSignedMember from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function signedMember(uint256)

/--
error: StructArrayReturnRejections.sol:66:65: VariableDeclaration: [solidity-import:unsupported] unsupported named root return type struct StructArrayReturnRejections.SignedFlat[]
closure: StructArrayReturnRejections.signedFlatMember
SignedFlat[] memory r
-/
#guard_msgs in
solidity_import rejSignedFlatMember from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function signedFlatMember(uint256)

solidity_import whileResetBreak0828Legacy from "Contracts/SolidityImportSmoke" entry "StructArrayReturnSequence.sol"
  using hardhat0828Legacy
  contract StructArrayReturnFixture
  function whileResetBreakShift(uint256,uint256,uint256)
  function whileResetBreakNested(uint256,uint256,uint256,bool)
  function getLastMessages(uint256,uint256)
  function walkLinks(uint256,uint256)

/--
error: StructArrayReturnRejections.sol:74:13: IfStatement: [solidity-import:unsupported] a while loop variable may only be updated in the final loop statement
closure: StructArrayReturnRejections.whileResetWithoutBreak
if (v == stopAt) {
                v = 0;
            }
-/
#guard_msgs in
solidity_import rejWhileResetWithoutBreak from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function whileResetWithoutBreak(uint256,uint256)

/--
error: StructArrayReturnRejections.sol:85:13: IfStatement: [solidity-import:unsupported] a while loop variable may only be updated in the final loop statement
closure: StructArrayReturnRejections.whileResetPartialBreak
if (v == stopAt) {
                v = 0;
                if (flag) {
                    break;
                }
-/
#guard_msgs in
solidity_import rejWhileResetPartialBreak from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function whileResetPartialBreak(uint256,uint256,bool)

/--
error: StructArrayReturnRejections.sol:110:13: Assignment: [solidity-import:unsupported] while loop update is not a recognized bounded bit-clearing or right-shift step
closure: StructArrayReturnRejections.whileUnboundedLinkedList
currentMessageId = message.previous
-/
#guard_msgs in
solidity_import rejWhileUnboundedLinkedList from "Contracts/SolidityImportSmoke" entry "StructArrayReturnRejections.sol"
  using solc0834ViaIR
  contract StructArrayReturnRejections
  function whileUnboundedLinkedList(uint256)

end SolidityImportSmoke.StructArrayReturnChecks
