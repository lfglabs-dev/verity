import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.CompilationModel

/-! Regression checks for Yul `let n := mload(buf); revert(add(32, buf), n)` on a `bytes memory`
buffer (`YulRevertBufferAlias.sol`), under both legacy and via-IR pipelines. -/
namespace SolidityImportSmoke.YulRevertBufferAliasChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.SolidityImport

solidity_profile solc0828Legacy where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := false
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_profile solc0828ViaIR where
  solc := "0.8.28+commit.7893614a"
  evmVersion := "cancun"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import legacyImported from "Contracts/SolidityImportSmoke" entry "YulRevertBufferAlias.sol"
  using solc0828Legacy
  contract YulRevertBufferAlias

solidity_import viaIRImported from "Contracts/SolidityImportSmoke" entry "YulRevertBufferAlias.sol"
  using solc0828ViaIR
  contract YulRevertBufferAlias

#guard legacyImported.model.functions.any (·.name == "bubble")
#guard legacyImported.model.functions.all fun fn =>
  (Differential.compileRoot legacyImported.model fn).isOk
#guard viaIRImported.model.functions.all fun fn =>
  (Differential.compileRoot viaIRImported.model fn).isOk

end SolidityImportSmoke.YulRevertBufferAliasChecks
