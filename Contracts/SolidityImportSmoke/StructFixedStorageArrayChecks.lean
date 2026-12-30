import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

namespace SolidityImportSmoke.StructFixedStorageArrayChecks
open Compiler.CompilationModel Denote Verity.Core

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "StructFixedStorageArraySequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture
  function change(uint256)
  function rows(uint256)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "StructFixedStorageArraySequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SequenceFixture
  function change(uint256)
  function rows(uint256)

private def oracle : DenoteOracle := SolidityImport.Differential.oracle
private def readSlot (w : Verity.ContractState) (s : Nat) : Nat := (w.storageWords (.slot s)).val

private def step (m : CompilationModel) (w : Verity.ContractState) (name : String) (args : List Nat) :
    Option (Bool × List Nat × Verity.ContractState) := do
  let fn ← m.functions.find? (·.name == name)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args }
  let w0 := withTransactionContext w tx
  let some bindings := bindExternalParams tx.functionSelector fn.bindingParams args | pure (false, [], w0)
  match execStmtList oracle (effectiveFields m)
      { world := w0, bindings, selector := tx.functionSelector, errors := m.errors } fn.body with
  | .stop final => pure (true, final.observedReturnWords.getD [], final.world)
  | .revertWithData bytes => pure (false, bytes.map UInt8.toNat, w0)
  | _ => none

private def dirtyWorld : Verity.ContractState :=
  let r0 := (0xDEADBEEF <<< 128) ||| (0xAABBCCDD <<< 96) ||| (0x02 <<< 88) ||| (((2 ^ 56) - 7) <<< 32) ||| 0x11223344
  let c0 := (0x99 <<< 96) ||| (0x05 <<< 88) ||| (0x1234 <<< 32) ||| 0x77
  Verity.defaultState.withStorageWords fun
    | .slot 1 => Uint256.ofNat r0 | .slot 2 => Uint256.ofNat 0x5555 | .slot 7 => Uint256.ofNat c0
    | _ => Uint256.ofNat 0

private def isPanic32 (b : List Nat) : Bool :=
  b.length == 36 && b.take 4 == [0x4e, 0x48, 0x7b, 0x71] && b.getLast? == some 0x32

private def checkDirtyAndSlots (m : CompilationModel) (isViaIr : Bool) : Bool :=
  let hi : Nat := 0xDEADBEEF <<< 128
  let expected := [0x11223344, 2 ^ 256 - 7, 1, 0xAABBCCDD <<< 224, 0x5555]
  (step m dirtyWorld "rows" [0] |>.any fun r => r.1 && r.2.1 == expected) &&
  (step m dirtyWorld "rows" [3] |>.any fun r => !r.1 && r.2.1.isEmpty) &&
  (match step m dirtyWorld "change" [3] with
    | some (true, _, w) =>
        readSlot w 1 == (hi ||| (0xAABBCCDD <<< 96) ||| (0x02 <<< 88) ||| 0x11223344) &&
        readSlot w 2 == 0x5555 && readSlot w 7 == ((0x99 <<< 96) ||| (0x1234 <<< 32) ||| 0x77)
    | _ => false) &&
  (match step m dirtyWorld "change" [1] with
    | some (true, _, w) => (readSlot w 1 >>> 128) == 0xDEADBEEF && readSlot w 2 == 0x5555
    | _ => false) &&
  (match step m dirtyWorld "change" [6] with
    | some (true, _, w) => readSlot w 1 == (if isViaIr then 0 else hi) && readSlot w 2 == 0 && readSlot w 7 == 0
    | _ => false) &&
  (match step m Verity.defaultState "change" [20] with
    | some (true, _, w) => readSlot w 1 == 0 && readSlot w 5 != 0 && readSlot w 6 != 0 && readSlot w 9 != 0 && readSlot w 10 == 3
    | _ => false) &&
  (step m dirtyWorld "change" [7] |>.any fun r => !r.1 && isPanic32 r.2.1) &&
  (step m dirtyWorld "change" [37] |>.any fun r => !r.1 && isPanic32 r.2.1)

#guard checkDirtyAndSlots viaIr.model true
#guard checkDirtyAndSlots legacy.model false
end SolidityImportSmoke.StructFixedStorageArrayChecks
