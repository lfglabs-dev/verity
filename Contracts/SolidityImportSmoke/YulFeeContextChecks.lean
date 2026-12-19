import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Access
import Compiler.CompilationModel
import Compiler.Codegen
import Compiler.Yul.PrettyPrint

namespace SolidityImportSmoke.YulFeeContextChecks
open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport Verity.Core

solidity_import fees from "Contracts/SolidityImportSmoke" entry "YulFeeContext.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FeeContext
  function readFees()

solidity_import feesLegacy from "Contracts/SolidityImportSmoke" entry "YulFeeContext.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FeeContext
  function readFees()

/-- Check distinct nonzero and full 256-bit boundary fee inputs plus emitted Yul opcodes. -/
private def checkModel (label : String) (model : CompilationModel) : IO Unit := do
  let oracle : DenoteOracle := ⟨fun _ _ => 0, fun _ _ _ => 0⟩
  let samples : List (Nat × Nat) :=
    [(0, 0), (13, 17), (17, 13), (2 ^ 256 - 1, 1), (0, 2 ^ 256 - 1), (2 ^ 256 - 1, 2 ^ 256 - 1)]
  for (base, price) in samples do
    let world := { Verity.defaultState with
      baseFee := Uint256.ofNat base, gasPrice := Uint256.ofNat price }
    let result := runFunction oracle model "readFees" world []
    let combined := (3 * base + price) % (2 ^ 256)
    let expected := some [base, price, combined, base, price, base, price]
    unless result == expected do
      throw (IO.userError s!"{label}: fee mismatch for ({base}, {price}): {result}")
  let compiled ← IO.ofExcept (Compiler.CompilationModel.compile model [0x12345678] .osaka)
  let yul := Compiler.Yul.render (Compiler.emitYulSpilled compiled)
  unless (yul.splitOn "basefee()").length > 1 && (yul.splitOn "gasprice()").length > 1 do
    throw (IO.userError s!"{label}: compiled fee context lost a basefee()/gasprice() opcode")

/-- Execute the Yul fee context regression checks for both via-IR and legacy pipelines. -/
def check : IO Unit := do
  checkModel "via-ir" fees.model
  checkModel "legacy" feesLegacy.model
  IO.println "Yul fee context: via-IR and legacy 256-bit Denote and Yul opcode checks passed."

end SolidityImportSmoke.YulFeeContextChecks

/-- Entrypoint for the Yul fee context regression checks. -/
def main : IO Unit := SolidityImportSmoke.YulFeeContextChecks.check
