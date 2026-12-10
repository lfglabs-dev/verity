import Compiler.SolidityImport.Import

set_option autoImplicit false

/-!
# Imported model: events and exits (direct checker)

`Notices.sol`: indexed and non-indexed event parameters, `bool` and narrow `uint` parameters, an event after a storage write that can revert, empty `revert()`, `require`
with a message, `revert` with a string, `assert`. The Verity model is the one the real
`solidity_import` macro produces (`noticesImp.model`); the direct checker relates it to
SolidCore's lowering of the same source
(`packages/verity-solidcore/VeritySolidCore/Direct/Examples/Notices.lean`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Notices

solidity_profile noticesBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import noticesImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Notices.sol"
    using noticesBuild
  contract Notices
  function move(address,uint256)
  function flag(uint64)
  function tag(uint8,uint256)
  function add(uint256)
  function nothing()
  function needs(uint256)
  function never()
  function sure(uint256)
  function approve(address,uint256)

end Contracts.SolidityImportSmoke.SolAstCert.Notices
