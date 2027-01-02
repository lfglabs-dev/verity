import Compiler.SolidityImport.Import

/-! Import checks for independent assignment-expression binary siblings (`AssignmentSiblingSequence.sol`). -/
namespace SolidityImportSmoke.AssignmentSiblingChecks

solidity_profile siblingIR where evmVersion := "osaka"; viaIR := true; optimizerRuns := some 466; bytecodeHash := "none"
solidity_profile siblingLegacy where evmVersion := "osaka"; viaIR := false; optimizerRuns := some 466; bytecodeHash := "none"

solidity_import postCallIR from "Contracts/SolidityImportSmoke"
  entry "AssignmentSiblingSequence.sol" using siblingIR contract PostCallFixture
  function run(uint256, uint256, bytes) function runTwice(uint256, uint256, uint256, bytes)
solidity_import postCallLegacy from "Contracts/SolidityImportSmoke"
  entry "AssignmentSiblingSequence.sol" using siblingLegacy contract PostCallFixture
  function run(uint256, uint256, bytes) function runTwice(uint256, uint256, uint256, bytes)

/-- error: AssignmentSiblingSequence.sol:133:87: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.selfLeft
(x = x + y) >= x -/
#guard_msgs in solidity_import rSelfL from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function selfLeft(uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:134:88: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.selfRight
x <= (x = x + y) -/
#guard_msgs in solidity_import rSelfR from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function selfRight(uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:135:90: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.nestedSelf
(z = (x = y)) + x -/
#guard_msgs in solidity_import rNested from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function nestedSelf(uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:136:90: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.branchSelf
(z = (y > 0 ? (x = y) : y)) + x -/
#guard_msgs in solidity_import rBranch from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function branchSelf(uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:137:91: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.bothAssign
(z = x + y) >= (x = x + 1) -/
#guard_msgs in solidity_import rBoth from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function bothAssign(uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:138:102: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.bothPanics
(z = x + y) >= (1 / d) -/
#guard_msgs in solidity_import rPanic from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function bothPanics(uint256, uint256, uint256)
/-- error: AssignmentSiblingSequence.sol:139:71: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.bothRevert
(z = _failA()) >= _failB() -/
#guard_msgs in solidity_import rRev from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function bothRevert()
/-- error: AssignmentSiblingSequence.sol:140:75: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.incSelf
(++x) >= x -/
#guard_msgs in solidity_import rInc from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function incSelf(uint256)
/-- error: AssignmentSiblingSequence.sol:141:83: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.assignIncSelf
(z = ++x) >= x -/
#guard_msgs in solidity_import rIncA from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function assignIncSelf(uint256)
/-- error: AssignmentSiblingSequence.sol:142:91: Assignment: [solidity-import:unsupported] compound assignment expressions are outside this slice
closure: RejectFixture.compoundExpr
z += 1 -/
#guard_msgs in solidity_import rCmpd from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function compoundExpr(uint256)
/-- error: AssignmentSiblingSequence.sol:143:92: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.cmpReadsTarget
((r = a - b) <= a) == (r >= 0) -/
#guard_msgs in solidity_import rCmpT from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function cmpReadsTarget(int256, int256)
/-- error: AssignmentSiblingSequence.sol:144:92: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.cmpWithStorage
((r = a - b) <= a) == (int256(stored) >= 0) -/
#guard_msgs in solidity_import rCmpS from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function cmpWithStorage(int256, int256)
/-- error: AssignmentSiblingSequence.sol:145:94: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.storageWriteLocal
(stored = x) + y -/
#guard_msgs in solidity_import rStW from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function storageWriteLocal(uint256)
/-- error: AssignmentSiblingSequence.sol:146:86: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.localWriteStorage
(z = x) + stored -/
#guard_msgs in solidity_import rStR from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function localWriteStorage(uint256)
/-- error: AssignmentSiblingSequence.sol:147:111: BinaryOperation: [solidity-import:unsupported] assignment operand with non-atomic sibling requires explicit evaluation-order support
closure: RejectFixture.nonAtomicUnchecked
(z = x + y) >= (x + 1) -/
#guard_msgs in solidity_import rNonA from "Contracts/SolidityImportSmoke" entry "AssignmentSiblingSequence.sol" using siblingIR contract RejectFixture function nonAtomicUnchecked(uint256, uint256)

end SolidityImportSmoke.AssignmentSiblingChecks
