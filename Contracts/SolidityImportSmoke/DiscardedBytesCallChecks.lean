import Compiler.SolidityImport.Import

/-!
Smoke checks for typed `payable` / `nonpayable` interface calls whose single
`bytes memory` result is discarded as a whole expression statement, with scalar
arguments and an `abi.encodeCall` bytes payload. `DiscardedBytesCallSequence.sol`
uses unrelated names and reproduces the importer rejection at the call site.
-/
namespace SolidityImportSmoke.DiscardedBytesCallChecks
open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_profile viaIrProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacyProfile where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import importedViaIR from "Contracts/SolidityImportSmoke"
  entry "DiscardedBytesCallSequence.sol" using viaIrProfile
  contract DiscardedBytesCallFixture
  function runPayable(address,address,address,uint256)
  function runNonpayable(address,address,address,uint256)
  function runShortPayload(address,address)

solidity_import importedLegacy from "Contracts/SolidityImportSmoke"
  entry "DiscardedBytesCallSequence.sol" using legacyProfile
  contract DiscardedBytesCallFixture
  function runPayable(address,address,address,uint256)
  function runNonpayable(address,address,address,uint256)
  function runShortPayload(address,address)

example := importedViaIR.covered
example := importedLegacy.covered

#guard importedViaIR.report.functions.length == 3
#guard importedViaIR.report.functions.all (·.denoteCovered)
#guard importedViaIR.model.functions.length == 3
#guard importedLegacy.report.functions.length == 3
#guard importedLegacy.report.functions.all (·.denoteCovered)
#guard importedLegacy.model.functions.length == 3

end SolidityImportSmoke.DiscardedBytesCallChecks
