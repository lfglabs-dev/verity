import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Word-valued Yul `switch` (`YulSwitchOneSlot.sol`, `YulSwitchTwoSlots.sol`,
`YulSwitchRejections.sol`).

Yul evaluates the selector once and runs exactly one arm: the first `case` whose word literal
equals the selector, else `default` when that arm exists. The importer binds the selector to one
fresh word and tests it with one exclusive chain of `ite` statements, so an arm that reassigns the
variable the selector read cannot change which arm runs, a missing `default` leaves the
destination untouched, and an arm's own `let` declarations stay inside it.

Expected values are solc 0.8.34 on Anvil (osaka, 466 optimizer runs): the two contracts differ
only by one unrelated state variable and one unused function, and the same bodies must import
under both the via-IR and the legacy pipeline.
-/
namespace SolidityImportSmoke.YulSwitchChecks
open Compiler.CompilationModel

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulSwitchOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulSwitchOneSlot
  function pick(uint256)
  function noDefault(uint256)
  function nested(uint256,uint256)
  function computed(uint256)
  function selectorReassigned(uint256)
  function outerLocal(uint256)
  function armLocal(uint256)
  function maxWord(uint256)
  function revertArm(uint256)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "YulSwitchTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulSwitchTwoSlots
  function pick(uint256)
  function noDefault(uint256)
  function nested(uint256,uint256)
  function computed(uint256)
  function selectorReassigned(uint256)
  function outerLocal(uint256)
  function armLocal(uint256)
  function maxWord(uint256)
  function revertArm(uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulSwitchOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulSwitchOneSlot
  function pick(uint256)
  function noDefault(uint256)
  function nested(uint256,uint256)
  function computed(uint256)
  function selectorReassigned(uint256)
  function outerLocal(uint256)
  function armLocal(uint256)
  function maxWord(uint256)
  function revertArm(uint256)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "YulSwitchTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulSwitchTwoSlots
  function pick(uint256)
  function noDefault(uint256)
  function nested(uint256,uint256)
  function computed(uint256)
  function selectorReassigned(uint256)
  function outerLocal(uint256)
  function armLocal(uint256)
  function maxWord(uint256)
  function revertArm(uint256)

private def body (model : CompilationModel) (name : String) : String :=
  match model.functions.find? (·.name == name) with
  | some f => (repr f.body).pretty 100000
  | none => ""

/-- The function imports and its body does not depend on the unrelated slot. -/
private def sameBody (one two : CompilationModel) (name : String) : Bool :=
  body one name != "" && body one name == body two name

private def run (model : CompilationModel) (name : String) (args : List Nat) :
    Option Denote.DenoteResult :=
  (model.functions.find? (·.name == name)).map fun f =>
    Denote.denoteFunction SolidityImport.Differential.oracle model f
      { sender := 1, functionSelector := 0, args } Verity.defaultState

private def returns (model : CompilationModel) (name : String) (args : List Nat) (n : Nat) : Bool :=
  match run model name args with
  | some r =>
      r.success && (r.returnWords == [n] || (r.returnWords.isEmpty && r.returnValue == some n))
  | none => false

private def reverts (model : CompilationModel) (name : String) (args : List Nat)
    (data : List UInt8) : Bool :=
  match run model name args with
  | some r => !r.success && r.revertData == some data
  | none => false

/-- Every imported model: both contracts, both pipelines. -/
private def everywhere (check : CompilationModel → Bool) : Bool :=
  [oneLegacy.model, twoLegacy.model, oneIr.model, twoIr.model].all check

private def sameEverywhere (name : String) : Bool :=
  sameBody oneLegacy.model twoLegacy.model name && sameBody oneIr.model twoIr.model name

private def pickOk (m : CompilationModel) : Bool :=
  returns m "pick" [0] 7 && returns m "pick" [1] 11 && returns m "pick" [2] 9 &&
  returns m "pick" [115792089237316195423570985008687907853269984665640564039457584007913129639935] 9

private def noDefaultOk (m : CompilationModel) : Bool :=
  returns m "noDefault" [0] 7 && returns m "noDefault" [1] 11 && returns m "noDefault" [2] 99

private def nestedOk (m : CompilationModel) : Bool :=
  returns m "nested" [0, 0] 1 && returns m "nested" [0, 1] 2 && returns m "nested" [0, 5] 3 &&
  returns m "nested" [3, 0] 4

private def computedOk (m : CompilationModel) : Bool :=
  returns m "computed" [0] 100 && returns m "computed" [1] 101 && returns m "computed" [7] 101

/-- `case 0` reassigns `s` to 5; the selector was bound before the arms ran, so `case 5` cannot
then match and the destination keeps its initial 99. -/
private def selectorReassignedOk (m : CompilationModel) : Bool :=
  returns m "selectorReassigned" [0] 99 && returns m "selectorReassigned" [5] 1 &&
  returns m "selectorReassigned" [9] 2

private def outerLocalOk (m : CompilationModel) : Bool :=
  returns m "outerLocal" [0] 3 && returns m "outerLocal" [1] 5 && returns m "outerLocal" [2] 6

private def armLocalOk (m : CompilationModel) : Bool :=
  returns m "armLocal" [0] 12 && returns m "armLocal" [1] 13 && returns m "armLocal" [2] 15

private def maxWordOk (m : CompilationModel) : Bool :=
  returns m "maxWord" [115792089237316195423570985008687907853269984665640564039457584007913129639935] 21 &&
  returns m "maxWord" [0] 22 && returns m "maxWord" [5] 23

private def revertArmOk (m : CompilationModel) : Bool :=
  reverts m "revertArm" [0] [0xde, 0xad, 0xbe, 0xef] && returns m "revertArm" [1] 43

#guard sameEverywhere "pick"
#guard sameEverywhere "noDefault"
#guard sameEverywhere "nested"
#guard sameEverywhere "computed"
#guard sameEverywhere "selectorReassigned"
#guard sameEverywhere "outerLocal"
#guard sameEverywhere "armLocal"
#guard sameEverywhere "maxWord"
#guard sameEverywhere "revertArm"

#guard everywhere pickOk
#guard everywhere noDefaultOk
#guard everywhere nestedOk
#guard everywhere computedOk
#guard everywhere selectorReassignedOk
#guard everywhere outerLocalOk
#guard everywhere armLocalOk
#guard everywhere maxWordOk
#guard everywhere revertArmOk

-- Rejections. A `case` label outside the supported word subset is refused at its case node, and a
-- statement the importer does not lower at all is refused inside its arm: the importer never
-- imports only the arms an example input would select.

/--
error: YulSwitchRejections.sol:15:13: YulCase: [solidity-import:unsupported] a Yul switch case label must be an untyped Yul number literal or `default`
closure: StringCaseC.run
case "abc" { r := 1 }
-/
#guard_msgs in
solidity_import stringCase from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StringCaseC
  function run(uint256)

/--
error: YulSwitchRejections.sol:29:17: YulForLoop: [solidity-import:unsupported] unsupported Yul statement YulForLoop
closure: LoopArmC.run
for { let i := 0 } lt(i, 2) { i := add(i, 1) } { r := add(r, i) }
-/
#guard_msgs in
solidity_import loopArm from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract LoopArmC
  function run(uint256)

end SolidityImportSmoke.YulSwitchChecks
