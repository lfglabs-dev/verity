import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: guards, named and captured returns (direct checker)

`Guarded.sol`: a library cast guarded by a custom-error revert (the importer folds the guard and the
return into one `ite`), a named return that falls through, a modifier around a function with a
return value. The Verity model is the one the real `solidity_import` macro produces
(`guardedImp.model`); the direct checker relates it to SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Guarded.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Guarded

solidity_profile guardedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import guardedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Guarded.sol"
    using guardedBuild
  contract Guarded
  function narrow(uint256)
  function narrowPlus(uint256)
  function named(uint256)
  function captured(uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Guarded
