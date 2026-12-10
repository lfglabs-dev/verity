import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: fixed-size bytes returns, a falling-through named return (direct checker)

`Tagged.sol`: a `bytes4` selector chosen by a ternary, a `bytes32` constant behind a modifier, a
named `address` return that falls through after `require(.., E(id))`, and a public helper
called only for its check. The Verity model is the one the real `solidity_import` macro produces (`taggedImp.model`); the direct checker relates it to SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Tagged.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Tagged

solidity_profile taggedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import taggedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Tagged.sol"
    using taggedBuild
  contract Tagged
  function isConsuming()
  function tagSlot()
  function tokenOf(uint256)
  function decimalsOf(uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Tagged
