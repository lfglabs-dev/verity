import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Smoke and fail-closed located rejection checks for `#2622` Slice B (`PolyAdd` —
`T[][] memory` internal helper returns and root parameters/returns):
- Exact issue `#2622` EDSL input (`PolyAdd.addVec(uint256[][], uint256[][])`) on
  both `solc 0.8.28` legacy and `solc 0.8.34` via-IR.
- Full `NestedMemoryArrayFixture` (jagged/empty/aliased rows, narrow scalar
  `uint8[][]` / `bool[][]` / `int16[][]` / `bytes4[][]`, named/unnamed/multi-return
  helper results and by-reference mutation visibility) on `0.8.28` legacy.
- Located `#guard_msgs` rejections for `uint256[][][]` (param, return, helper),
  `uint256[][] calldata` (param, return), `bytes[][]`, and `Item[][]`.
-/
namespace SolidityImportSmoke.NestedMemoryArrayChecks

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0834ViaIR where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import polyAdd0828Legacy from "Contracts/SolidityImportSmoke" entry "PolyAdd.sol"
  using solc0828Legacy
  contract PolyAdd
  function addVec(«uint256[][]»,«uint256[][]»)

solidity_import polyAdd0834ViaIR from "Contracts/SolidityImportSmoke" entry "PolyAdd.sol"
  using solc0834ViaIR
  contract PolyAdd
  function addVec(«uint256[][]»,«uint256[][]»)

solidity_import nestedFixture0828Legacy from "Contracts/SolidityImportSmoke" entry "NestedMemoryArraySequence.sol"
  using solc0828Legacy
  contract NestedMemoryArrayFixture
  function addVec(«uint256[][]»,«uint256[][]»)
  function echoU256(«uint256[][]»)
  function mutateFirst(«uint256[][]»)
  function helperNamedReturn(uint256)
  function helperUnnamedBranch(«uint256[][]»,«uint256[][]»,bool)
  function helperAliasCheck(«uint256[][]»)
  function helperMultiReturn(uint256,uint256)
  function aliasedRowsReturn(uint256,uint256)
  function defaultNamedReturn()
  function echoU8(«uint8[][]»)
  function echoBool(«bool[][]»)
  function echoInt16(«int16[][]»)
  function echoBytes4(«bytes4[][]»)
  function oobRead(«uint256[][]»,uint256,uint256)

/--
error: NestedMemoryArrayRejections.sol:9:28: VariableDeclaration: [solidity-import:unsupported] unsupported parameter type uint256[][][]
closure: NestedMemoryArrayRejections.threeDimParam
uint256[][][] memory a
-/
#guard_msgs in
solidity_import rejThreeDimParam from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function threeDimParam(«uint256[][][]»)

/--
error: NestedMemoryArrayRejections.sol:14:16: NewExpression: [solidity-import:unsupported] unsupported callee
closure: NestedMemoryArrayRejections.threeDimReturn
new uint256[][][]
-/
#guard_msgs in
solidity_import rejThreeDimReturn from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function threeDimReturn()

/--
error: NestedMemoryArrayRejections.sol:22:9: VariableDeclaration: [solidity-import:unsupported] unsupported dynamic memory array local type uint256[][][]
closure: NestedMemoryArrayRejections.threeDimHelperCall
uint256[][][] memory w
-/
#guard_msgs in
solidity_import rejThreeDimHelperCall from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function threeDimHelperCall()

/--
error: NestedMemoryArrayRejections.sol:26:34: VariableDeclaration: [solidity-import:unsupported] unsupported location calldata for uint256[][]
closure: NestedMemoryArrayRejections.calldataNestedParam
uint256[][] calldata a
-/
#guard_msgs in
solidity_import rejCalldataNestedParam from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function calldataNestedParam(«uint256[][]»)

/--
error: NestedMemoryArrayRejections.sol:30:35: VariableDeclaration: [solidity-import:unsupported] unsupported location calldata for uint256[][]
closure: NestedMemoryArrayRejections.calldataNestedReturn
uint256[][] calldata a
-/
#guard_msgs in
solidity_import rejCalldataNestedReturn from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function calldataNestedReturn(«uint256[][]»)

/--
error: NestedMemoryArrayRejections.sol:34:31: VariableDeclaration: [solidity-import:unsupported] unsupported parameter type bytes[][]
closure: NestedMemoryArrayRejections.bytesNestedParam
bytes[][] memory a
-/
#guard_msgs in
solidity_import rejBytesNestedParam from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function bytesNestedParam(«bytes[][]»)

/--
error: NestedMemoryArrayRejections.sol:38:32: ArrayTypeName: [solidity-import:unsupported] ABI schema: expected a flat struct array element
closure: NestedMemoryArrayRejections.structNestedParam
Item[]
-/
#guard_msgs in
solidity_import rejStructNestedParam from "Contracts/SolidityImportSmoke" entry "NestedMemoryArrayRejections.sol"
  using solc0834ViaIR
  contract NestedMemoryArrayRejections
  function structNestedParam(«Item[][]»)

end SolidityImportSmoke.NestedMemoryArrayChecks
