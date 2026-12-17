import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Positive import controls for `ReassignedStoragePtrSequence.sol` under solc 0.8.34 via-IR
and legacy, and located fail-closed controls for elided string/bytes tuple components and
reassigned storage pointer locals outside the slice.
-/
namespace SolidityImportSmoke.ReassignedStoragePtrChecks

solidity_profile viaIR0834 where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import viaIR0834Imported from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrSequence.sol"
  using viaIR0834
  contract SequenceFixture
  function change(uint256)
  function variants(uint256)
  function subAlias(uint256)
  function peek(uint256)
  function peekVault(uint256)

solidity_profile legacy0834 where
  solc := "0.8.34+commit.80d5c536"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import legacy0834Imported from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrSequence.sol"
  using legacy0834
  contract SequenceFixture
  function change(uint256)
  function variants(uint256)
  function subAlias(uint256)
  function peek(uint256)
  function peekVault(uint256)

/--
error: ReassignedStoragePtrRejections.sol:25:9: VariableDeclarationStatement: [solidity-import:unsupported] an elided string/bytes tuple component is outside this slice
closure: ReassignedStoragePtrRejections.elidedBytesDecl
(bool ok, ) = pair(x)
-/
#guard_msgs in
solidity_import rejElidedBytesDecl from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrRejections.sol"
  using viaIR0834
  contract ReassignedStoragePtrRejections
  function elidedBytesDecl(uint256)

/--
error: ReassignedStoragePtrRejections.sol:31:9: Assignment: [solidity-import:unsupported] an elided string/bytes tuple component is outside this slice
closure: ReassignedStoragePtrRejections.elidedBytesAssign
(ok, ) = pair(x)
-/
#guard_msgs in
solidity_import rejElidedBytesAssign from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrRejections.sol"
  using viaIR0834
  contract ReassignedStoragePtrRejections
  function elidedBytesAssign(uint256)

/--
error: ReassignedStoragePtrRejections.sol:37:13: IndexAccess: [solidity-import:unsupported] storage pointer reassignment requires the same storage root
closure: ReassignedStoragePtrRejections.mismatchedRoot
otherMap[b]
-/
#guard_msgs in
solidity_import rejMismatchedRoot from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrRejections.sol"
  using viaIR0834
  contract ReassignedStoragePtrRejections
  function mismatchedRoot(uint256,uint256)

/--
error: ReassignedStoragePtrRejections.sol:43:9: VariableDeclaration: [solidity-import:unsupported] reassigned storage pointer locals are outside this slice
closure: ReassignedStoragePtrRejections.stateVarRoot
Outer storage p
-/
#guard_msgs in
solidity_import rejStateVarRoot from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrRejections.sol"
  using viaIR0834
  contract ReassignedStoragePtrRejections
  function stateVarRoot(uint256)

/--
error: ReassignedStoragePtrRejections.sol:54:15: IndexAccess: [solidity-import:unsupported] storage pointer reassignment requires the same storage root
closure: ReassignedStoragePtrRejections.mismatchedMappingRoot
otherRows[b]
-/
#guard_msgs in
solidity_import rejMismatchedMappingRoot from "Contracts/SolidityImportSmoke"
  entry "ReassignedStoragePtrRejections.sol"
  using viaIR0834
  contract ReassignedStoragePtrRejections
  function mismatchedMappingRoot(uint256,uint256)

end SolidityImportSmoke.ReassignedStoragePtrChecks
