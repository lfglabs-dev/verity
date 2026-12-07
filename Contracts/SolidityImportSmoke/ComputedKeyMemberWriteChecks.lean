import Compiler.SolidityImport.Import

namespace SolidityImportSmoke.ComputedKeyMemberWriteChecks

solidity_import viaIR0834 from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteSequence.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteFixture
  function writeCheckpoint(address,uint32,uint32,uint96)
  function overwriteVotes(address,uint32,uint96)
  function assignDualOrder(address,uint32,uint256)
  function addAssignDualOrder(address,uint32,uint256)
  function subAssignDualOrder(address,uint32,uint256)
  function twoKeysDualOrder(uint256,uint32,uint96)
  function deleteVotes(address,uint32)
  function postIncVotes(address,uint32)
  function uncheckedSubWrite(address,uint32,uint96)
  function setBoxAdd(uint256,uint8)
  function addBoxSub(uint256,uint128)
  function incBoxAdd(uint256)
  function deleteBoxSub(uint256)
  function mintScaled(address,uint256)

solidity_import legacy0828 from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteSequence.sol"
  using { solc := "0.8.28+commit.7893614a", evmVersion := "cancun", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteFixture
  function writeCheckpoint(address,uint32,uint32,uint96)
  function overwriteVotes(address,uint32,uint96)
  function assignDualOrder(address,uint32,uint256)
  function addAssignDualOrder(address,uint32,uint256)
  function subAssignDualOrder(address,uint32,uint256)
  function twoKeysDualOrder(uint256,uint32,uint96)
  function deleteVotes(address,uint32)
  function postIncVotes(address,uint32)
  function uncheckedSubWrite(address,uint32,uint96)
  function setBoxAdd(uint256,uint8)
  function addBoxSub(uint256,uint128)
  function incBoxAdd(uint256)
  function deleteBoxSub(uint256)
  function mintScaled(address,uint256)

/--
error: ComputedKeyMemberWriteRejections.sol:25:24: UnaryOperation: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: ComputedKeyMemberWriteRejections.incKeyWrite
++n
-/
#guard_msgs in
solidity_import rejIncKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function incKeyWrite(address,uint32,uint96)

/--
error: ComputedKeyMemberWriteRejections.sol:29:24: Assignment: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: ComputedKeyMemberWriteRejections.assignKeyWrite
n = 1
-/
#guard_msgs in
solidity_import rejAssignKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function assignKeyWrite(address,uint32,uint96)

/--
error: ComputedKeyMemberWriteRejections.sol:33:24: FunctionCall: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: ComputedKeyMemberWriteRejections.statefulKeyWrite
_bump32()
-/
#guard_msgs in
solidity_import rejStatefulKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function statefulKeyWrite(address,uint96)

/--
error: ComputedKeyMemberWriteRejections.sol:37:9: MemberAccess: [solidity-import:unsupported] member write key prelude is unsupported
closure: ComputedKeyMemberWriteRejections.computedKeyStatefulRhs
checkpoints[d][n - 1].votes
-/
#guard_msgs in
solidity_import rejStatefulRhs from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function computedKeyStatefulRhs(address,uint32)

/--
error: ComputedKeyMemberWriteRejections.sol:41:31: UnaryOperation: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: ComputedKeyMemberWriteRejections.incKeyPostInc
++n
-/
#guard_msgs in
solidity_import rejIncKeyPostInc from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function incKeyPostInc(address,uint32)

/--
error: ComputedKeyMemberWriteRejections.sol:45:9: MemberAccess: [solidity-import:unsupported] member write key prelude is unsupported
closure: ComputedKeyMemberWriteRejections.singleIncKeyWrite
singleMap[++n].votes
-/
#guard_msgs in
solidity_import rejSingleIncKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function singleIncKeyWrite(uint256,uint96)

/--
error: ComputedKeyMemberWriteRejections.sol:49:9: MemberAccess: [solidity-import:unsupported] member write key prelude is unsupported
closure: ComputedKeyMemberWriteRejections.singleStatefulKeyWrite
singleMap[_bump32()].votes
-/
#guard_msgs in
solidity_import rejSingleStatefulKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function singleStatefulKeyWrite(uint96)

/--
error: ComputedKeyMemberWriteRejections.sol:57:13: MemberAccess: [solidity-import:unsupported] member write key prelude is unsupported
closure: ComputedKeyMemberWriteRejections.tupleComputedKeyWrite
checkpoints[d][n - 1].votes
-/
#guard_msgs in
solidity_import rejTupleComputedKey from "Contracts/SolidityImportSmoke" entry "ComputedKeyMemberWriteRejections.sol"
  using { evmVersion := "cancun", viaIR := true, optimizerRuns := some 200, bytecodeHash := "none" }
  contract ComputedKeyMemberWriteRejections
  function tupleComputedKeyWrite(address,uint32,uint96)

end SolidityImportSmoke.ComputedKeyMemberWriteChecks
