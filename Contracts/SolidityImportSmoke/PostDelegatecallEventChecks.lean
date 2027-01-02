import Compiler.SolidityImport.Import
import Compiler.CompilationModel.TrustSurface

/-! Post-delegatecall storage-free events and late rollback (`onlyClosedPostDelegateLogWindows`). -/
namespace SolidityImportSmoke.PostDelegatecallEventChecks
open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_profile postDelegateProfile where
  evmVersion := "osaka"; viaIR := true; optimizerRuns := some 200; bytecodeHash := "none"

solidity_import viaIr from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol" using postDelegateProfile
  contract PostDelegatecallEventFixture
  function delegateOnly(address,bytes,bool) function highLevelDelegate(address,bytes,bool)
  function branchExec(address,uint256,bytes,bool,bool) function callWriteThenDelegate(address,bytes) function emitAndRevert()

solidity_import legacy from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 200, bytecodeHash := "none" }
  contract PostDelegatecallEventFixture
  function delegateOnly(address,bytes,bool) function highLevelDelegate(address,bytes,bool)
  function branchExec(address,uint256,bytes,bool,bool) function callWriteThenDelegate(address,bytes)

private def isAdversarialPostLog (model : CompilationModel) (name : String) : Bool :=
  match model.functions.find? (·.name == name) with
  | some fn => fn.reentrancyAdversarial && !fn.reentrancyTrusted &&
      fn.localObligations.any (fun o => o.name == "solidity_post_call_state_access" && (o.obligation.splitOn "delegatecall target may write any storage slot").length > 1)
  | none => false

#guard ["delegateOnly", "highLevelDelegate", "branchExec", "callWriteThenDelegate"].all (isAdversarialPostLog viaIr.model) &&
  ["delegateOnly", "highLevelDelegate", "branchExec", "callWriteThenDelegate"].all (isAdversarialPostLog legacy.model) &&
  (collectStaticOptOuts viaIr.model).any (·.optOut == "reentrancy_adversarial") &&
  (collectStaticOptOuts viaIr.model).all (·.optOut != "reentrancy_trusted") &&
  collectProxyUpgradeabilityMechanics viaIr.model == ["delegatecall"]

private def dcStmt : Stmt := .ecm (Compiler.ECM.YulMemoryDelegateCall.module "ok") [.param "target", .literal 0, .literal 0, .literal 0, .literal 0]
private def callStmt : Stmt := .ecm (Compiler.ECM.YulMemoryCall.module false "ok") [.param "target", .literal 0, .literal 0, .literal 0, .literal 0]
private def logEcm : Stmt := .ecm (Compiler.ECM.SolidityLog.module "OutcomeData" 2) [.literal 1, .param "target", .literal 128, .literal 64]

private def okEmit : Stmt := .emit "Outcome" [.localVar "ok"]
#guard onlyClosedPostDelegateLogWindows [dcStmt, okEmit] &&
  onlyClosedPostDelegateLogWindows [dcStmt, logEcm, .require (.param "late") "LATE"] &&
  onlyClosedPostDelegateLogWindows [.ite (.param "d") [dcStmt] [callStmt], okEmit] &&
  onlyClosedPostDelegateLogWindows [callStmt, dcStmt, okEmit] &&
  onlyClosedPostDelegateLogWindows [callStmt, .setStorage "serial" (.literal 1), dcStmt] &&
  onlyClosedPostDelegateLogWindows [.ecm (Compiler.ECM.YulMemoryDelegateCall.module "ok") [.contractAddress, .literal 0, .literal 0, .literal 0, .literal 0], okEmit]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, .setStorage "serial" (.literal 1)]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, .emit "Outcome" [.storage "serial"]]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, .require (.storage "serial") "LATE"]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, .emit "Outcome" [.selfBalance]]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, .tstore (.literal 0) (.literal 1)]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, callStmt, okEmit]
#guard !onlyClosedPostDelegateLogWindows [dcStmt, dcStmt, okEmit]
#guard !onlyClosedPostDelegateLogWindows [.forEach "i" (.literal 2) [dcStmt], okEmit]
#guard !onlyClosedPostDelegateLogWindows
  [.internalCall "helper" [], .setStorage "serial" (.literal 1), dcStmt, okEmit]

/--
error: PostDelegatecallEventSequence.sol:45:5: FunctionDefinition: [solidity-import:unsupported] storage reads, storage writes and logs after an external CALL are supported only when every external interaction of the function is a closed transport: another interaction follows a CALL that may re-enter this contract
closure: PostDelegatecallEventRejections.readInPostEmit
function readInPostEmit(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := delegatecall(
-/
#guard_msgs in
solidity_import readInPostEmitForm from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol" using postDelegateProfile
  contract PostDelegatecallEventRejections function readInPostEmit(address,bytes)

/--
error: PostDelegatecallEventSequence.sol:49:5: FunctionDefinition: [solidity-import:unsupported] storage reads, storage writes and logs after an external CALL are supported only when every external interaction of the function is a closed transport: another interaction follows a CALL that may re-enter this contract
closure: PostDelegatecallEventRejections.secondCallAfterDelegate
function secondCallAfterDelegate(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := dele
-/
#guard_msgs in
solidity_import secondCallAfterDelegateForm from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol" using postDelegateProfile
  contract PostDelegatecallEventRejections function secondCallAfterDelegate(address,bytes)

/--
error: PostDelegatecallEventSequence.sol:54:5: FunctionDefinition: [solidity-import:unsupported] storage reads, storage writes and logs after an external CALL are supported only when every external interaction of the function is a closed transport: another interaction follows a CALL that may re-enter this contract
closure: PostDelegatecallEventRejections.writeAfterPostEmit
function writeAfterPostEmit(address t, bytes memory inp) external returns (bool ok) {
        assembly { ok := delegatec
-/
#guard_msgs in
solidity_import writeAfterPostEmitForm from "Contracts/SolidityImportSmoke"
  entry "PostDelegatecallEventSequence.sol" using postDelegateProfile
  contract PostDelegatecallEventRejections function writeAfterPostEmit(address,bytes)
end SolidityImportSmoke.PostDelegatecallEventChecks
