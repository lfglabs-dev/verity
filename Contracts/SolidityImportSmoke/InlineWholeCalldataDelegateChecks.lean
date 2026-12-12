import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

namespace SolidityImportSmoke.InlineWholeCalldataDelegateChecks
open Compiler.CompilationModel Denote SolidityImport ByteExternalCall

solidity_import imported from "Contracts/SolidityImportSmoke" entry "InlineWholeCalldataDelegate.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InlineWholeCalldataDelegate

private def body := (imported.model.functions.find? (·.name == "fallback")).map (·.body)

-- The code target is neither the current account nor the original caller. Observe a
-- successful write to the current account's slot; keep the target's slot distinct.
private def responder (payload : List UInt8) (ok : Bool) (ret : List UInt8) :
    Adversary Verity.ContractState Verity.StorageKey where
  accepts r w := r.kind == .delegatecall && r.target == 17 && r.caller == 5 && r.value == 7 &&
    r.calldata == payload && w.thisAddress.val == 3 && w.sender.val == 5 && w.msgValue.val == 7 &&
    (w.storageWords (.slot 9)).val == 41 && (w.storageWords (.contractSlot 17 9)).val == 82
  respond r w := if ok = true ∧ r.kind = .delegatecall then
    .success (w.writePhysicalSlots [9] 99) ret [] else .revert ret []
  valid r w := by cases r with | mk kind _ _ _ _ _ => cases kind <;> cases ok <;> simp [Response.valid]

private def original : Verity.ContractState :=
  let w := { Verity.defaultState with sender := 5, thisAddress := 3, msgValue := 7 }
  w.withStorageWords fun k => if k == .slot 9 then 41 else if k == .contractSlot 17 9 then 82 else 0

private def observed (frame : Option (List UInt8)) (size : Nat) (expected : List UInt8)
    (ok : Bool) (ret : List UInt8) : Option (Bool × List UInt8 × Nat × Nat) := do
  let stmts ← body
  let w := { original with calldataSize := size, calldata := [0xdead] }
  let st : DenoteState :=
    { world := w, bindings := [], rawCalldata := frame,
      byteCallGas := some 90000, byteCallAdversary := some (responder expected ok ret) }
  let result ← (Transactions.finishFrame w (execStmtList Differential.oracle [] st stmts)).toOption
  return (result.success, result.data, (result.world.storageWords (.slot 9)).val,
    (result.world.storageWords (.contractSlot 17 9)).val)

#guard observed (some []) 0 [] true [0, 0x55] == some (true, [0, 0x55], 99, 82)
#guard observed (some [0xa1, 0, 0xb2]) 3 [0xa1, 0, 0xb2] false [0xde, 0, 0xad] ==
  some (false, [0xde, 0, 0xad], 41, 82)
#guard observed none 0 [] true [] == none
-- Accept exactly what a stale size would have sent if the raw-copy check had been skipped.
#guard observed (some [0xa1]) 2 [0xa1, 0] true [] == none

end SolidityImportSmoke.InlineWholeCalldataDelegateChecks
