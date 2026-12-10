import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: struct members passed as storage arguments (direct checker)

`Rostered.sol`: a library function `contains(Set storage, uint32)` called on a set at word
offset 0 of a namespaced root and on sets at word offsets 1 and 6 of a mapping entry returned
by an accessor. The Verity model is the one the real `solidity_import` macro produces
(`rosteredImp.model`); the direct checker relates it to SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Rostered.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Rostered

solidity_profile rosteredBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import rosteredImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Rostered.sol"
    using rosteredBuild
  contract Rostered
  function isGlobal(uint32)
  function isMember(uint32,uint32)
  function isBanned(uint32,uint32)

end Contracts.SolidityImportSmoke.SolAstCert.Rostered
