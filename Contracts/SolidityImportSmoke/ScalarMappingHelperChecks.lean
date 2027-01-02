import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

namespace SolidityImportSmoke.ScalarMappingHelperChecks
open Compiler.CompilationModel Denote Verity.Core

solidity_import viaIr from "Contracts/SolidityImportSmoke" entry "ScalarMappingHelperSequence.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SignedKeyGetterFixture
  function update(bool,int16,uint256,bool)
  function first(int16)
  function second(int16)

solidity_import legacy from "Contracts/SolidityImportSmoke" entry "ScalarMappingHelperSequence.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SignedKeyGetterFixture
  function update(bool,int16,uint256,bool)
  function first(int16)
  function second(int16)

private def oracle : DenoteOracle := SolidityImport.Differential.oracle

private def step (m : CompilationModel) (w : Verity.ContractState) (name : String)
    (args : List Nat) : Option (Bool × Option Nat × Verity.ContractState) := do
  let fn ← m.functions.find? (·.name == name)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0x12345678, args }
  let w0 := withTransactionContext w tx
  match bindExternalParams tx.functionSelector fn.bindingParams args with
  | none => pure (false, none, w0)
  | some bindings =>
      let st : DenoteState :=
        { world := w0, bindings, selector := tx.functionSelector, errors := m.errors }
      match execStmtList oracle (effectiveFields m) st fn.body with
      | .stop final => pure (true, final.observedReturnWords.bind (·.head?), final.world)
      | .revertWithData _ => pure (false, none, w0)
      | _ => none

private def slotOf (base key : Nat) : Nat := oracle.mappingSlot base key
private def readSlot (w : Verity.ContractState) (s : Nat) : Nat := (w.storageWords (.slot s)).val

private def checkSignExtended (m : CompilationModel) : Bool :=
  let (neg1, min16, hiBit) := (2 ^ 256 - 1, 2 ^ 256 - 32768, 2 ^ 255)
  match step m Verity.defaultState "update" [0, neg1, hiBit, 0] with
  | some (true, some v1, w1) =>
      let ok1 := v1 == hiBit &&
        (step m w1 "first" [neg1] |>.any fun r => r.1 && r.2.1 == some hiBit) &&
        (step m w1 "second" [neg1] |>.any fun r => r.1 && r.2.1 == some 0) &&
        (step m w1 "update" [0, 0xffff, 1, 0] |>.any fun r => !r.1)
      match step m w1 "update" [1, min16, 0x55, 0] with
      | some (true, some v2, w2) =>
          let ok2 := v2 == 0x55 &&
            (step m w2 "second" [min16] |>.any fun r => r.1 && r.2.1 == some 0x55) &&
            (step m w2 "first" [min16] |>.any fun r => r.1 && r.2.1 == some 0) &&
            readSlot w2 (slotOf 1 neg1) == hiBit &&
            readSlot w2 (slotOf 1 0xffff) == 0 &&
            readSlot w2 (slotOf 2 min16) == 0x55
          let okRb := step m w2 "update" [0, neg1, 1, 1] |>.any fun r =>
            !r.1 && readSlot r.2.2 (slotOf 1 neg1) == hiBit
          ok1 && ok2 && okRb
      | _ => false
  | _ => false

#guard checkSignExtended viaIr.model
#guard checkSignExtended legacy.model

end SolidityImportSmoke.ScalarMappingHelperChecks
