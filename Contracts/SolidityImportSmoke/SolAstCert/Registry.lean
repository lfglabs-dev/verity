import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: a registry (read paths for the direct checker)

`Registry.sol`: an accessor returning a storage pointer into a nested mapping of structs, a
member after a nested struct, a bool helper over a narrow configuration word, an immutable,
a `msg.sender` helper and a narrowing conversion. The Verity model is the one the real
`solidity_import` macro produces (`registryImp.model`); the direct checker relates it to
SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Registry.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Registry

solidity_profile registryBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import registryImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Registry.sol"
    using registryBuild
  contract Registry
  function balanceOf(uint256,address)
  function isActive(uint256,address)
  function myFlags(uint256)
  function isPaused()
  function owner()
  function low(uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Registry
