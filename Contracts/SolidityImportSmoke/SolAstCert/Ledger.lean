import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: a ledger (state-changing code for the direct checker)

`Ledger.sol`: local variables, internal calls with and without return values, `msg.sender`,
comparisons and checked subtraction, custom-error reverts, storage writes through an ERC-7201
root (mapping entries, compound assignment, packed lanes) and an event. The Verity model is
the one the real `solidity_import` macro produces (`ledgerImp.model`); the direct checker
relates it to SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Ledger.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Ledger

solidity_profile ledgerBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import ledgerImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Ledger.sol"
    using ledgerBuild
  contract Ledger
  function balanceOf(address)
  function mine()
  function canSpend(address,uint256)
  function check(uint256)
  function send(address,uint256)
  function mint(uint256)
  function setEpoch(uint64)

end Contracts.SolidityImportSmoke.SolAstCert.Ledger
