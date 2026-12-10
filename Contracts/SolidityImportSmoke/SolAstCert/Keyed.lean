import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: `bytes32` keys, cast keys, tuple returns, env-word cleanups (direct checker)

`Keyed.sol`: `bytes32`-keyed set membership (`bytes32(uint256(uint160(who)))`), a narrowing-cast
mapping key (`uint32(id)`) with a two-value tuple return, and a state-changing zero-literal
parameter cleanup across an internal call. The Verity model is produced by the real
`solidity_import` macro (`keyedImp.model`); the direct checker relates it to SolidCore's lowering
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Keyed.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Keyed

solidity_profile keyedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import keyedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Keyed.sol"
    using keyedBuild
  contract Keyed
  function isEnabled(address)
  function pairOf(uint256,address)
  function clearNote(address)
  function hasTag(uint256,address)
  function clearTag(uint256,address)
  function version()

end Contracts.SolidityImportSmoke.SolAstCert.Keyed
