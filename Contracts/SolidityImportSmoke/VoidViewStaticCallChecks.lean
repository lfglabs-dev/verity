import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions
import Compiler.CompilationModel

/-! Regression checks for void `view`/`pure` typed interface calls (`VoidViewStaticCall.sol`):
lowering through `SolidityExtCodeSize` + `YulMemoryCall.module true` (`staticcall`) +
`revertReturndata`, in direct statements, internal helpers, and `try/catch`; compilation; and
`Denote` execution against a codeful succeeding target, a reverting target (forwarding revert
bytes), and a codeless EOA (reverting with empty `0x`). -/
namespace SolidityImportSmoke.VoidViewStaticCallChecks

open Compiler.CompilationModel Denote ByteExternalCall
open Compiler.CompilationModel.SolidityImport
open Compiler.CompilationModel.SolidityImport.Transactions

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

solidity_import legacyImported from "Contracts/SolidityImportSmoke" entry "VoidViewStaticCall.sol"
  using solc0828Legacy
  contract VoidViewStaticCall

solidity_import viaIRImported from "Contracts/SolidityImportSmoke" entry "VoidViewStaticCall.sol"
  using solc0828ViaIR
  contract VoidViewStaticCall

private def hasStaticYulCall (fn : FunctionSpec) : Bool :=
  fn.body.any fun s => match s with
    | .ecm mod _ => mod.name.startsWith "yulMemoryStaticCall"
    | _ => false

#guard legacyImported.model.functions.all fun fn =>
  (Differential.compileRoot legacyImported.model fn).isOk

#guard viaIRImported.model.functions.all fun fn =>
  (Differential.compileRoot viaIRImported.model fn).isOk

private def okTarget : Nat := 0xa001
private def revertTarget : Nat := 0xa002
private def eoaTarget : Nat := 0xa003

private def customRevertBytes : List UInt8 := [0xde, 0xad, 0xbe, 0xef]

private def env : ByteCallEnvironment :=
  { gas := some 1000000
    adversary := some
      { respond := fun req world =>
          if req.kind == .staticcall && req.target == okTarget then .success world [] []
          else if req.kind == .staticcall && req.target == revertTarget then .revert customRevertBytes []
          else .revert [0xff] []
        valid := by
          intro req world
          split
          · simp [Response.valid]
          · split <;> simp [Response.valid] } }

private def observe (model : CompilationModel) (target : Nat) (fnName : String) (args : List Nat) :
    Option (Bool × List UInt8) := do
  let fn ← model.functions.find? (·.name == fnName)
  let tx : DenoteTransaction := { sender := 0x5e, thisAddress := 0x100, functionSelector := 0, args }
  let world0 := (withTransactionContext Verity.defaultState tx).writePhysicalSlot 0
    (Verity.Core.Uint256.ofNat target)
  let world := (world0.writeAccount (Verity.Core.Address.ofNat okTarget) { code := [0x00] })
    |>.writeAccount (Verity.Core.Address.ofNat revertTarget) { code := [0x00] }
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody Differential.oracle (effectiveFields model) world bindings fn.body
      model.errors env with
  | .ok r => some (r.success, r.data)
  | .error _ => none

private def word1 : List UInt8 := List.replicate 31 0 ++ [1]
private def word2 : List UInt8 := List.replicate 31 0 ++ [2]
private def word0 : List UInt8 := List.replicate 32 0
private def word7 : List UInt8 := List.replicate 31 0 ++ [7]

-- Direct void `view`, `pure`, and helper-inlined calls succeed on a codeful target.
#guard observe legacyImported.model okTarget "directView" [42, 3] == some (true, word1)
#guard observe viaIRImported.model okTarget "directView" [42, 3] == some (true, word1)
#guard observe legacyImported.model okTarget "directPure" [7] == some (true, word7)
#guard observe legacyImported.model okTarget "viaHelper" [42, 3] == some (true, word2)

-- Reverting target forwards its revert payload; codeless EOA reverts with empty `0x`.
#guard observe legacyImported.model revertTarget "directView" [42, 3] == some (false, customRevertBytes)
#guard observe legacyImported.model eoaTarget "directView" [42, 3] == some (false, [])
#guard observe legacyImported.model revertTarget "viaHelper" [42, 3] == some (false, customRevertBytes)
#guard observe legacyImported.model eoaTarget "viaHelper" [42, 3] == some (false, [])

-- `try/catch` catches a callee revert, returns `1` on success, and reverts uncaught on a codeless EOA.
#guard observe legacyImported.model okTarget "tryView" [42, 3] == some (true, word1)
#guard observe legacyImported.model revertTarget "tryView" [42, 3] == some (true, word0)
#guard observe legacyImported.model eoaTarget "tryView" [42, 3] == some (false, [])

end SolidityImportSmoke.VoidViewStaticCallChecks
