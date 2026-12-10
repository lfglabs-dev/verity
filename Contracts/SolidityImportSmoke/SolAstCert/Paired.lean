import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: two-return callees, error-arg preludes, logical negation, unchecked calls

`Paired.sol`: two-value internal returns (`_getFlags`), custom error argument preludes (`require`
and `revert`), 1-bit `!= 0` elision with `!`, and void internal calls inside `unchecked`. The
Verity model is produced by the real `solidity_import` macro (`pairedImp.model`); the direct
checker relates it to SolidCore's lowering
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Paired.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Paired

solidity_profile pairedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import pairedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Paired.sol"
    using pairedBuild
  contract Paired
  function pairFlags(uint256)
  function checkBound(uint256)
  function guardActive(uint256)
  function uncheckedWrite(uint256,uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Paired
