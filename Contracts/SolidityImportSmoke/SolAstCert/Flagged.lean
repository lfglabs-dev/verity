import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: enum constants, re-masked keys, a member after a fixed array (direct checker)

`Flagged.sol`: enum constants passed to a library helper, `uint32`-keyed mappings (the importer
re-masks the keys), a struct member after a fixed-size array, a named `address` return. The
Verity model is the one the real `solidity_import` macro produces (`flaggedImp.model`); the direct checker relates it to SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Flagged.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Flagged

solidity_profile flaggedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import flaggedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Flagged.sol"
    using flaggedBuild
  contract Flagged
  function hasFirst(uint32,uint32)
  function hasFourth(uint32,uint32)
  function ownerOf(uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Flagged
