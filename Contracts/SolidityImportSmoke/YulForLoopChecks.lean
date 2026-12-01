import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Word-valued Yul `for` loops (`YulForLoopOneSlot.sol`, `YulForLoopTwoSlots.sol`,
`YulForLoopRejections.sol`, #3049).

Verifies:
1. `MathLoopExample.powFixed` imports cleanly under both `viaIR := false` and `viaIR := true`
   with `denoteCovered = true`.
2. `YulForLoopOneSlot` and `YulForLoopTwoSlots` produce identical function bodies across
   state-variable counts (`1 -> 2`) on both `legacy` and `via-IR` pipelines.
3. Exact 256-bit semantics across `powFixed` (including `x = 0`, `n = 0`, `n = 1`, even/odd `n`,
   `powFixed(1e18, 2^255) = 1e18`, `powFixed(1e18, 2^256 - 1) = 1e18`, and `revert(0, 0)` on
   intermediate overflow), `fullBitHalving` (`2^255` and `2^256 - 1` take 256 steps), `shr`,
   ascending `lt(i, bound)` (step 1 and bounded stride 32), `pre`/`body`/`post` lexical scoping,
   inherited private-variable shadowing, nested `YulSwitch` + `YulForLoop`, `revert(0, 0)`
   short-circuiting, narrow local updates, and raw storage persistence.
4. Located fail-closed diagnostics for `break`, `continue`, `leave` (`YulFunctionDefinition`),
   unproven termination (`for {} n {}`, `div(n, 1)`, `shr(0, n)`, `shr(n, 1)`, `iszero(n)`),
   body mutation of loop counter/bound, wrapping `step > 1`, self-dependent bound, `0x40` access,
   external `staticcall`, conditional scratch `revert(0x1c, 4)`, and legacy dirty `address` write.
-/
namespace SolidityImportSmoke.YulForLoopChecks
open Compiler.CompilationModel

solidity_import mathLegacy from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract MathLoopExample
  function powFixed(uint256,uint256)

solidity_import mathIr from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract MathLoopExample
  function powFixed(uint256,uint256)

#guard mathLegacy.report.functions.all (·.denoteCovered)
#guard mathIr.report.functions.all (·.denoteCovered)

solidity_import shadowChild from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ShadowPrivateChild
  function run(uint256)

#guard shadowChild.report.functions.all (·.denoteCovered)

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulForLoopOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopOneSlot
  function powFixed(uint256,uint256)
  function fullBitHalving(uint256)
  function shrPopSteps(uint256)
  function ascendSum(uint256,uint256)
  function ascendStride(uint256)
  function lexicalScopes(uint256)
  function nestedSwitchAndFor(uint256,uint256,uint256)
  function revertShortCircuit(uint256,uint256)
  function narrowLocalUpdate(uint256)
  function rawStorageLoop(uint256,uint256)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "YulForLoopTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopTwoSlots
  function powFixed(uint256,uint256)
  function fullBitHalving(uint256)
  function shrPopSteps(uint256)
  function ascendSum(uint256,uint256)
  function ascendStride(uint256)
  function lexicalScopes(uint256)
  function nestedSwitchAndFor(uint256,uint256,uint256)
  function revertShortCircuit(uint256,uint256)
  function narrowLocalUpdate(uint256)
  function rawStorageLoop(uint256,uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulForLoopOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopOneSlot
  function powFixed(uint256,uint256)
  function fullBitHalving(uint256)
  function shrPopSteps(uint256)
  function ascendSum(uint256,uint256)
  function ascendStride(uint256)
  function lexicalScopes(uint256)
  function nestedSwitchAndFor(uint256,uint256,uint256)
  function revertShortCircuit(uint256,uint256)
  function narrowLocalUpdate(uint256)
  function rawStorageLoop(uint256,uint256)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "YulForLoopTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopTwoSlots
  function powFixed(uint256,uint256)
  function fullBitHalving(uint256)
  function shrPopSteps(uint256)
  function ascendSum(uint256,uint256)
  function ascendStride(uint256)
  function lexicalScopes(uint256)
  function nestedSwitchAndFor(uint256,uint256,uint256)
  function revertShortCircuit(uint256,uint256)
  function narrowLocalUpdate(uint256)
  function rawStorageLoop(uint256,uint256)

#guard oneLegacy.report.functions.all (·.denoteCovered)
#guard twoLegacy.report.functions.all (·.denoteCovered)
#guard oneIr.report.functions.all (·.denoteCovered)
#guard twoIr.report.functions.all (·.denoteCovered)

private def body (model : CompilationModel) (name : String) : String :=
  match model.functions.find? (·.name == name) with
  | some f => (repr f.body).pretty 100000
  | none => ""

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

private def returnsTuple (model : CompilationModel) (name : String) (args words : List Nat) :
    Bool :=
  match run model name args with
  | some r => r.success && r.returnWords == words
  | none => false

private def revertsEmpty (model : CompilationModel) (name : String) (args : List Nat) : Bool :=
  match run model name args with
  | some r => !r.success && (r.revertData == some [] || r.revertData == none)
  | none => false

private def everywhere (check : CompilationModel → Bool) : Bool :=
  [oneLegacy.model, twoLegacy.model, oneIr.model, twoIr.model].all check

private def sameEverywhere (name : String) : Bool :=
  sameBody oneLegacy.model twoLegacy.model name && sameBody oneIr.model twoIr.model name

private def maxWord : Nat := 2 ^ 256 - 1
private def scale18 : Nat := 10 ^ 18

private def powFixedOk (m : CompilationModel) : Bool :=
  returns m "powFixed" [0, 0] scale18 &&
  returns m "powFixed" [0, 5] 0 &&
  returns m "powFixed" [2 * scale18, 0] scale18 &&
  returns m "powFixed" [2 * scale18, 1] (2 * scale18) &&
  returns m "powFixed" [2 * scale18, 2] (4 * scale18) &&
  returns m "powFixed" [2 * scale18, 3] (8 * scale18) &&
  returns m "powFixed" [15 * 10 ^ 17, 4] (50625 * 10 ^ 14) &&
  returns m "powFixed" [scale18, 2 ^ 255] scale18 &&
  returns m "powFixed" [scale18, maxWord] scale18 &&
  revertsEmpty m "powFixed" [maxWord, 2] &&
  revertsEmpty m "powFixed" [2 * scale18, 256]

/-- `2^255` and `2^256 - 1` take all 256 halving steps when `pre` is empty. -/
private def fullBitHalvingOk (m : CompilationModel) : Bool :=
  returns m "fullBitHalving" [0] 0 &&
  returns m "fullBitHalving" [1] 1 &&
  returns m "fullBitHalving" [2 ^ 255 - 1] 255 &&
  returns m "fullBitHalving" [2 ^ 255] 256 &&
  returns m "fullBitHalving" [maxWord] 256

private def shrPopStepsOk (m : CompilationModel) : Bool :=
  returns m "shrPopSteps" [0] 0 &&
  returns m "shrPopSteps" [0x1a3] 1038 &&
  returns m "shrPopSteps" [maxWord]
    45923472384264255778048488350703773481499814825630113081776689284454612575680

private def ascendSumOk (m : CompilationModel) : Bool :=
  returns m "ascendSum" [5, 3] 0 &&
  returns m "ascendSum" [4, 4] 0 &&
  returns m "ascendSum" [0, 4] 22 &&
  returns m "ascendSum" [maxWord - 2, maxWord]
    ((3 * (maxWord - 2) + 1 + 3 * (maxWord - 1) + 1) % (2 ^ 256))

private def ascendStrideOk (m : CompilationModel) : Bool :=
  returns m "ascendStride" [0] 0 &&
  returns m "ascendStride" [1] 1 &&
  returns m "ascendStride" [64] 34 &&
  returns m "ascendStride" [65] 99

private def lexicalScopesOk (m : CompilationModel) : Bool :=
  returns m "lexicalScopes" [0] 677 &&
  returns m "lexicalScopes" [10] 687

private def nestedSwitchAndForOk (m : CompilationModel) : Bool :=
  returns m "nestedSwitchAndFor" [0, 1, 4] 80 &&
  returns m "nestedSwitchAndFor" [1, 0x1b, 0] 9 &&
  returns m "nestedSwitchAndFor" [2, 2, 3] 27

private def revertShortCircuitOk (m : CompilationModel) : Bool :=
  returns m "revertShortCircuit" [4, 99] 1010 &&
  revertsEmpty m "revertShortCircuit" [4, 2] &&
  revertsEmpty m "revertShortCircuit" [4, 0]

private def narrowLocalUpdateOk (m : CompilationModel) : Bool :=
  returnsTuple m "narrowLocalUpdate" [0] [1, 0] &&
  returnsTuple m "narrowLocalUpdate" [3] [10, 0] &&
  returnsTuple m "narrowLocalUpdate" [4] [13, 1]

private def rawStorageLoopOk (m : CompilationModel) : Bool :=
  returns m "rawStorageLoop" [0, 5] 0 &&
  returns m "rawStorageLoop" [3, 5] 48

#guard sameEverywhere "powFixed"
#guard sameEverywhere "fullBitHalving"
#guard sameEverywhere "shrPopSteps"
#guard sameEverywhere "ascendSum"
#guard sameEverywhere "ascendStride"
#guard sameEverywhere "lexicalScopes"
#guard sameEverywhere "nestedSwitchAndFor"
#guard sameEverywhere "revertShortCircuit"
#guard sameEverywhere "narrowLocalUpdate"
#guard sameEverywhere "rawStorageLoop"

#guard powFixedOk mathLegacy.model
#guard powFixedOk mathIr.model
#guard returns shadowChild.model "run" [4] 30

#guard everywhere powFixedOk
#guard everywhere fullBitHalvingOk
#guard everywhere shrPopStepsOk
#guard everywhere ascendSumOk
#guard everywhere ascendStrideOk
#guard everywhere lexicalScopesOk
#guard everywhere nestedSwitchAndForOk
#guard everywhere revertShortCircuitOk
#guard everywhere narrowLocalUpdateOk
#guard everywhere rawStorageLoopOk

-- Located fail-closed rejection controls.

/--
error: YulForLoopRejections.sol:55:31: YulBreak: [solidity-import:unsupported] unsupported Yul statement YulBreak
closure: BreakInForC.run
break
-/
#guard_msgs in
solidity_import breakInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BreakInForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:66:31: YulContinue: [solidity-import:unsupported] unsupported Yul statement YulContinue
closure: ContinueInForC.run
continue
-/
#guard_msgs in
solidity_import continueInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ContinueInForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:77:17: YulFunctionDefinition: [solidity-import:unsupported] unsupported Yul statement YulFunctionDefinition
closure: LeaveInFuncInForC.run
function helper() { leave }
-/
#guard_msgs in
solidity_import leaveInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract LeaveInFuncInForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:87:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: NonTerminatingEmptyPostC.run
for {} n {} { r := add(r, 1) }
-/
#guard_msgs in
solidity_import emptyPostFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NonTerminatingEmptyPostC
  function run(uint256)

/--
error: YulForLoopRejections.sol:95:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: DivByOneC.run
for {} n { n := div(n, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import divByOneFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DivByOneC
  function run(uint256)

/--
error: YulForLoopRejections.sol:103:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: ShrByZeroC.run
for {} n { n := shr(0, n) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import shrByZeroFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ShrByZeroC
  function run(uint256)

/--
error: YulForLoopRejections.sol:111:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: ReversedShrArgsC.run
for {} n { n := shr(n, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import reversedShrFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ReversedShrArgsC
  function run(uint256)

/--
error: YulForLoopRejections.sol:119:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: NegatedZeroCondC.run
for {} iszero(n) { n := div(n, 2) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import negatedZeroCondFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NegatedZeroCondC
  function run(uint256)

/--
error: YulForLoopRejections.sol:127:57: YulBlock: [solidity-import:unsupported] Yul for loop body must not reassign loop variable n
closure: BodyMutatesDivVarC.run
{ n := add(n, 1) }
-/
#guard_msgs in
solidity_import bodyMutatesDivVar from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BodyMutatesDivVarC
  function run(uint256)

/--
error: YulForLoopRejections.sol:135:60: YulBlock: [solidity-import:unsupported] Yul for loop body must not reassign loop variable i
closure: BodyMutatesAscCounterC.run
{ i := add(i, 1) }
-/
#guard_msgs in
solidity_import bodyMutatesAscCounter from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BodyMutatesAscCounterC
  function run(uint256)

/--
error: YulForLoopRejections.sol:143:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: BodyMutatesAscBoundC.run
for { let i := 0 } lt(i, k) { i := add(i, 1) } { k := add(k, 1) }
-/
#guard_msgs in
solidity_import bodyMutatesAscBound from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BodyMutatesAscBoundC
  function run(uint256)

/--
error: YulForLoopRejections.sol:151:41: YulBlock: [solidity-import:unsupported] ascending Yul for loop with step > 1 requires a bound proven <= 2^256 - step so add(i, step) cannot wrap
closure: WrappingStrideC.run
{ i := add(i, 2) }
-/
#guard_msgs in
solidity_import wrappingStrideFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WrappingStrideC
  function run(uint256)

/--
error: YulForLoopRejections.sol:159:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: SelfDependentBoundC.run
for { let i := 0 } lt(i, add(i, 1)) { i := add(i, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import selfDependentBoundFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract SelfDependentBoundC
  function run()

/--
error: YulForLoopRejections.sol:168:17: YulFunctionCall: [solidity-import:unsupported] Yul mstore inside a Yul for loop is supported only for a literal range inside scratch space below 0x40
closure: DirtyFreePtrInForC.run
mstore(0x40, 0x80)
-/
#guard_msgs in
solidity_import dirtyFreePtrInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DirtyFreePtrInForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:179:26: YulFunctionCall: [solidity-import:unsupported] reading or modifying the free-memory pointer 0x40 inside a Yul for loop is unsupported
closure: ReadFreePtrInForC.run
mload(0x40)
-/
#guard_msgs in
solidity_import readFreePtrInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ReadFreePtrInForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:190:27: YulFunctionCall: [solidity-import:unsupported] Yul staticcall inside a Yul for loop is unsupported
closure: ExternalStaticcallInForC.run
staticcall(gas(), target, 0, 0, 0, 0)
-/
#guard_msgs in
solidity_import externalStaticcallInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ExternalStaticcallInForC
  function run(address,uint256)

/--
error: YulForLoopRejections.sol:203:13: YulFunctionCall: [solidity-import:unsupported] Yul revert with revert data is supported only for a literal range below 0x40 that this Yul block wrote on every path
closure: ConditionalScratchRevertAfterForC.run
revert(0x1c, 4)
-/
#guard_msgs in
solidity_import conditionalScratchRevertAfterFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ConditionalScratchRevertAfterForC
  function run(uint256)

/--
error: YulForLoopRejections.sol:213:17: YulAssignment: [solidity-import:unsupported] Yul assignment to narrow local addrLocal is unsupported
closure: DirtyAddressLegacyInForC.run
addrLocal := add(x, i)
-/
#guard_msgs in
solidity_import dirtyAddressLegacyInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DirtyAddressLegacyInForC
  function run(uint256,uint256)

solidity_import dirtyAddressViaIrOk from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DirtyAddressLegacyInForC
  function run(uint256,uint256)

#guard dirtyAddressViaIrOk.report.functions.all (·.denoteCovered)

/--
error: YulForLoopRejections.sol:226:26: YulIdentifier: [solidity-import:unsupported] Yul read of a narrow local assigned a possibly dirty word in Yul is unsupported
closure: DirtyAddressReadViaIrInForC.run
r
-/
#guard_msgs in
solidity_import dirtyAddressReadViaIrInFor from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DirtyAddressReadViaIrInForC
  function run(uint256,uint256)

/--
error: YulForLoopRejections.sol:239:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: NestedHelperPostShadowsDivConstC.run -> NestedHelperPostShadowsDivConstC.outerHelper -> NestedHelperPostShadowsDivConstC.innerHelper
for {} n { let k := 1  n := div(n, k) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import nestedHelperPostShadowsDivConst from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NestedHelperPostShadowsDivConstC
  function run(uint256)

/--
error: YulForLoopRejections.sol:255:13: YulForLoop: [solidity-import:unsupported] Yul for loop requires a proven-terminating division/right-shift step or monotone ascending lt(i, bound) counter
closure: NestedHelperPostShadowsAscStepC.run -> NestedHelperPostShadowsAscStepC.outerHelper -> NestedHelperPostShadowsAscStepC.innerHelper
for { let i := 0 } lt(i, bound) { let k := 2  i := add(i, k) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import nestedHelperPostShadowsAscStep from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NestedHelperPostShadowsAscStepC
  function run(uint256)

-- Universal specification theorems over imported models.

private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

/-- For every 256-bit exponent `n`, `powFixed(0, n)` returns `10^18` when `n = 0` and `0` when
`n > 0`. -/
theorem powFixed_zero_base_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector n : Nat) (hn : n < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "powFixed")
      { sender := sender, functionSelector := selector, args := [0, n] } world).returnWords
      = [if n = 0 then 10 ^ 18 else 0] := by
  have h1 : ("powFixed" == "powFixed") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, h1, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  by_cases hn0 : n = 0 <;>
    simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
      Denote.successResult, Denote.lookupValue, Denote.bindValue, Denote.boolWord,
      Denote.wordNormalize, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
      Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hn]

/-- For every 256-bit `start`, `ascendSum(start, 0)` runs zero iterations and returns `0`. -/
theorem ascendSum_zero_bound_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector start : Nat) (hs : start < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "ascendSum")
      { sender := sender, functionSelector := selector, args := [start, 0] } world).returnWords
      = [0] := by
  have h1 : ("powFixed" == "ascendSum") = false := by decide
  have h2 : ("fullBitHalving" == "ascendSum") = false := by decide
  have h3 : ("shrPopSteps" == "ascendSum") = false := by decide
  have h4 : ("ascendSum" == "ascendSum") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, h1, h2, h3, h4, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.execForEachWhileLoop, Denote.evalExpr,
    Denote.evalExprList, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Option.bind, Option.map, List.map,
    Nat.mod_eq_of_lt hs]

end SolidityImportSmoke.YulForLoopChecks
