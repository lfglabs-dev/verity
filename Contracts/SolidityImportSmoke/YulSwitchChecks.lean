import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Word-valued Yul `switch` (`YulSwitchOneSlot.sol`, `YulSwitchTwoSlots.sol`,
`YulSwitchRejections.sol`).

Yul evaluates the selector once and runs exactly one arm: the first `case` whose word literal
equals the selector, else `default` when that arm exists. The importer binds the selector to one
fresh word and tests it with one exclusive chain of `ite` statements, so an arm that reassigns the
variable the selector read cannot change which arm runs, a missing `default` leaves the
destination untouched, and an arm's own `let` declarations stay inside it. Only the block-scoped
Yul fields are rewound between arms: whole-root state an arm records (raw storage, encoding
memory, mcopy/create2 sites, code-read sites, narrow-read sites, return-data reads) survives, and
so do the fresh-name counters.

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
  function rawStorage(uint256,uint256)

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
  function rawStorage(uint256,uint256)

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
  function rawStorage(uint256,uint256)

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
  function rawStorage(uint256,uint256)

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

/-- Raw storage written and read inside an arm: the arm's `usedRawStorage` must survive the
switch, or the model would not carry the raw-storage field this body writes through. -/
private def rawStorageOk (m : CompilationModel) : Bool :=
  returns m "rawStorage" [0, 5] 5 && returns m "rawStorage" [1, 5] 6 &&
  returns m "rawStorage" [3, 0] 1

#guard sameEverywhere "pick"
#guard sameEverywhere "noDefault"
#guard sameEverywhere "nested"
#guard sameEverywhere "computed"
#guard sameEverywhere "selectorReassigned"
#guard sameEverywhere "outerLocal"
#guard sameEverywhere "armLocal"
#guard sameEverywhere "maxWord"
#guard sameEverywhere "revertArm"
#guard sameEverywhere "rawStorage"

#guard everywhere pickOk
#guard everywhere noDefaultOk
#guard everywhere nestedOk
#guard everywhere computedOk
#guard everywhere selectorReassignedOk
#guard everywhere outerLocalOk
#guard everywhere armLocalOk
#guard everywhere maxWordOk
#guard everywhere revertArmOk
#guard everywhere rawStorageOk

-- Rejections. A `case` label outside the supported word subset is refused at its case node, a
-- statement the importer does not lower at all is refused inside its arm, and a whole-root
-- restriction still applies to a read inside an arm. The importer never imports only the arms an
-- example input would select.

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
error: YulSwitchRejections.sol:27:13: YulCase: [solidity-import:unsupported] a Yul switch case label must be an untyped Yul number literal or `default`
closure: BoolCaseC.run
case true { r := 1 }
-/
#guard_msgs in
solidity_import boolCase from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoolCaseC
  function run(uint256)

/--
error: YulSwitchRejections.sol:41:17: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: LoopArmC.run
for { let i := 0 } lt(i, 2) {} { r := add(r, i) }
-/
#guard_msgs in
solidity_import loopArm from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract LoopArmC
  function run(uint256)

/--
error: YulSwitchRejections.sol:82:17: YulFunctionDefinition: [solidity-import:unsupported] unsupported Yul statement YulFunctionDefinition
closure: FunctionDefArmC.run
function h() {}
-/
#guard_msgs in
solidity_import functionDefArm from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FunctionDefArmC
  function run(uint256)

/--
error: YulSwitchRejections.sol:57:13: YulFunctionCall: [solidity-import:unsupported] Yul revert with revert data is supported only for a literal range below 0x40 that this Yul block wrote on every path
closure: ConditionalRevertDataC.run
revert(0x1c, 4)
-/
#guard_msgs in
solidity_import conditionalRevert from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ConditionalRevertDataC
  function run(uint256)

/--
error: YulSwitchRejections.sol:68:27: YulFunctionCall: [solidity-import:unsupported] code length of an account that may be the executing contract is unsupported
closure: CodeReadArmC.run
extcodesize(address())
-/
#guard_msgs in
solidity_import codeReadArm from "Contracts/SolidityImportSmoke" entry "YulSwitchRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CodeReadArmC
  function run(uint256)

/-- The imported function with the given name, or an empty spec if it is absent. -/
private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

/-- The imported `pick` returns the `default` arm's value for every input below `2^256`, not only
for the example inputs the guards above check: the lowered body is one bound selector and an
exclusive chain of comparisons, and this runs that body on an arbitrary oracle, world, sender and
selector. -/
theorem pick_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "pick")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [if x = 0 then 7 else if x = 1 then 11 else 9] := by
  have h1 : ("pick" == "pick") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, h1, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  by_cases h0 : x = 0 <;> by_cases h2 : x = 1 <;>
    simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
      Denote.successResult, Denote.lookupValue, Denote.bindValue, Denote.boolWord,
      Denote.wordNormalize, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
      Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hx]

/-- Without a `default` arm the same body leaves the destination untouched, for every input. -/
theorem noDefault_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "noDefault")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [if x = 0 then 7 else if x = 1 then 11 else 99] := by
  have h1 : ("pick" == "noDefault") = false := by decide
  have h2 : ("noDefault" == "noDefault") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, h1, h2, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  by_cases h0 : x = 0 <;> by_cases h3 : x = 1 <;>
    simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
      Denote.successResult, Denote.lookupValue, Denote.bindValue, Denote.boolWord,
      Denote.wordNormalize, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
      Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hx]

end SolidityImportSmoke.YulSwitchChecks
