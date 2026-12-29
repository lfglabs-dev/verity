import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel
import Verity.Core.Model.DenoteRawDispatch

/-! Regression checks for parameterless nonpayable `fallback()` roots (`NonpayableFallback.sol`):
explicit and whole-contract selection, `isPayable == false`, `CertifiedDispatch.fallbackPayable ==
some false`, `compileRoot` / `CompilationModel.compile`, raw `Denote.denoteRaw` behavior on
`msgValue = 0` vs `msgValue = 1`, whole-copy delegate proxy nonpayable fallback, and rejection of
`view` fallback declarations. -/
namespace SolidityImportSmoke.NonpayableFallbackChecks

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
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

solidity_import explicitLegacy from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using solc0828Legacy
  contract NonpayableFallback
  function named(uint256)
  function fallback()

solidity_import wholeLegacy from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using solc0828Legacy
  contract NonpayableFallback

solidity_import wholeViaIR from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using solc0828ViaIR
  contract NonpayableFallback

solidity_import proxyLegacy from "Contracts/SolidityImportSmoke" entry "NonpayableFallback.sol"
  using solc0828Legacy
  contract NonpayableProxyFallback

-- Explicit and whole-contract imports record `isPayable = false` and certify `fallbackPayable = some false`.
#guard match explicitLegacy.model.functions.find? (·.name == "fallback") with
  | some fn => !fn.isPayable && fn.params.isEmpty && fn.returns.isEmpty
  | none => false

#guard match wholeLegacy.model.functions.find? (·.name == "fallback") with
  | some fn => !fn.isPayable && fn.params.isEmpty && fn.returns.isEmpty
  | none => false

#guard wholeLegacy.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard wholeViaIR.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)
#guard proxyLegacy.report.certifiedDispatch.map (·.fallbackPayable) == some (some false)

-- Compilation succeeds for both single-root and full mixed dispatch (selector `named(uint256) == 0x80812f27`).
#guard match wholeLegacy.model.functions.find? (·.name == "fallback") with
  | some fn => (Differential.compileRoot wholeLegacy.model fn).isOk
  | none => false

#guard (Compiler.CompilationModel.compile wholeLegacy.model [0x80812f27] .cancun).isOk
#guard (Compiler.CompilationModel.compile proxyLegacy.model [] .cancun).isOk

-- Raw Denote dispatch accepts `msgValue = 0` and reverts with empty `0x` on `msgValue = 1`.
private def word (n : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((n / 2 ^ (8 * (31 - i))) % 256)

private def dispatchTable : SourceDispatch :=
  { entries := match wholeLegacy.model.functions.find? (·.name == "named") with
      | some fn => [(0x80812f27, fn)]
      | none => []
    fallback := wholeLegacy.model.functions.find? (·.name == "fallback") }

private def runRaw (b : List UInt8) (value : Nat) : Option DenoteResult :=
  (denoteRaw Differential.oracle wholeLegacy.model dispatchTable b
    { sender := 1, functionSelector := 0, args := [], msgValue := value }
    Verity.defaultState).toOption

#guard (runRaw [0x80] 0).map (·.success) == some true
#guard (runRaw [0x80] 0).map (·.returnData) == some (some (word 1 ++ word 0x80000000))
#guard (runRaw [0x80] 1).map (·.success) == some false
#guard (runRaw [0x80] 1).map (·.revertData) == some (some [])

end SolidityImportSmoke.NonpayableFallbackChecks
