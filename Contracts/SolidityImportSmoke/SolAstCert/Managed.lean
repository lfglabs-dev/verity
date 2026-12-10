import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: an OpenZeppelin 5 `AccessManaged` contract

`Managed.sol`: the `restricted` modifier (`_checkCanCall(_msgSender(), _msgData())`, the
ERC-7201 `AccessManagedStorage`, `AuthorityUtils.canCallWithDelay`'s `canCall` static call and the
delayed `consumeScheduledOp` call) guarding a packed `bool` setter and a whole-word `uint256`
writer. The Verity model is produced by the real `solidity_import` macro (`managedImp.model`); the
direct checker relates it to SolidCore's lowering
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Managed.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Managed

solidity_profile managedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import managedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Managed.sol"
    using managedBuild
  contract Managed
  function setFrozen(bool)
  function setQuota(uint256)
  function setCap(uint64)
  function setFlag(uint32, uint8, bool)
  function bumpQuota(uint256)
  function swapQuota(uint256)
  function stampBucket(uint32, uint104)
  function setBounds(uint16, uint16)
  function adjustLedger(uint32, uint256, uint256)
  function quota()
  function paused()
  function flagBits(uint32)
  function balanceVia(address)
  function syncQuotaFrom(address)

end Contracts.SolidityImportSmoke.SolAstCert.Managed
