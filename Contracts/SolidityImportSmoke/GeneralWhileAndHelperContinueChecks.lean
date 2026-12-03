import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.Transactions

/-!
Smoke, theorem, state-count-invariance, and located fail-closed rejection checks for
general bounded `while`/`for` loops and `continue` (#2709, #2916, #3045):
- `#2709`: `while (v != sentinel)` / `while (sentinel != v)` (decreasing with `Panic(0x11)`
  underflow when `start < sentinel`, guarded increasing when `start <= sentinel`), plus
  array-index-bounded sentinel linked-map walks (`collectBoundedItems`, `Panic(0x32)` on overflow/cycle)
- `#3045 (2c)`: relational `while (h > shorterHeight + 1)` with panicking compound bounds,
  and non-final `--depth` vs `depth--` updates inside helper call arguments on both `via-IR` and `legacy`
- `#3045 (2b)`: `continue` inside both root and inlined-helper `while` and `for` loops, including
  `continue` + `break` + early `return` in the same helper loop above 256 iterations
- `#3045 (2a, 2d)`: two-phase `while (true)` state machines (`phase == 0`), bidirectional
  `coord = goDown ? coord - 1 : coord + 1` loops, negated `!isExhausted()` predicates, and
  bounded cursor `for` loops
- `OneSlot` vs `TwoSlots` state-count model invariance on both `via-IR` and `legacy`
- Crisp located rejections for `continue` skipping progress in `while`, wrap-unsafe
  `while (v != sentinel)`, `while (true) {}`, and unbounded pointer-chasing `while` / cursor `for`.
-/
namespace SolidityImportSmoke.GeneralWhileAndHelperContinueChecks
open Compiler.CompilationModel Denote
open Compiler.CompilationModel.SolidityImport.Transactions

solidity_profile viaIrProfile where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacyProfile where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import importedViaIR from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinue.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinue
  function seedItems(«address[]»)
  function setRawLink(address,address,uint256)
  function sentinelDecrement(uint256,uint256)
  function sentinelIncrementGuarded(uint256,uint256)
  function collectBoundedItems(uint256,address)
  function relationalCompoundBound(uint256,uint256)
  function stackPopPreDec(«uint256[]»,uint256,uint256)
  function stackPopPostDec(«uint256[]»,uint256,uint256)
  function rootForAndWhileContinue(uint256,uint256,uint256)
  function helperAllJumps(uint256,uint256,uint256,uint256)
  function whileTruePhaseMachine(uint256,uint256,uint256,uint256,uint256)
  function whileTrueBidirectional(uint256,uint256,uint256)
  function negatedHelperAndCursorFor(uint256,uint256,uint256)

solidity_import importedLegacy from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinue.sol"
  using legacyProfile
  contract GeneralWhileAndHelperContinue
  function stackPopPreDec(«uint256[]»,uint256,uint256)
  function stackPopPostDec(«uint256[]»,uint256,uint256)
  function helperAllJumps(uint256,uint256,uint256,uint256)
  function whileTruePhaseMachine(uint256,uint256,uint256,uint256,uint256)
  function whileTrueBidirectional(uint256,uint256,uint256)
  function negatedHelperAndCursorFor(uint256,uint256,uint256)

-- Kernel coverage theorems on both via-IR and legacy profiles
example := importedViaIR.covered
example := importedLegacy.covered

#guard importedViaIR.report.functions.length == 13
#guard importedViaIR.report.functions.all (·.denoteCovered)
#guard importedLegacy.report.functions.length == 6
#guard importedLegacy.report.functions.all (·.denoteCovered)

private def oracle := SolidityImport.Differential.oracle

private def runOn (m : CompilationModel) (name : String) (args : List Nat)
    (st : Verity.ContractState := Verity.defaultState) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← m.functions.find? (·.name == name)
  let r := denoteFunction oracle m fn { sender := 1, functionSelector := 0, args } st
  let words := if r.returnWords.isEmpty then r.returnValue.toList else r.returnWords
  return (r.success, r.revertData, words)

private def runViaIR (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) :=
  runOn importedViaIR.model name args

private def runLegacy (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) :=
  runOn importedLegacy.model name args

private def stepWorld (world : Verity.ContractState) (name : String) (args : List Nat) :
    Option (Bool × List UInt8 × Verity.ContractState) := do
  let fn ← importedViaIR.model.functions.find? (·.name == name)
  let tx : DenoteTransaction := { sender := 1, functionSelector := 0, args }
  let prepared := withTransactionContext world tx
  let bindings ← bindExternalParams 0 fn.bindingParams args
  match executeBody oracle (effectiveFields importedViaIR.model) prepared bindings fn.body
      importedViaIR.model.errors {} with
  | .ok r => some (r.success, r.data, r.world)
  | .error _ => none

-- 1. `#2709` `while (v != sentinel)` / `while (sentinel != v)`
#guard runViaIR "sentinelDecrement" [8, 5] == some (true, none, [1449])
#guard runViaIR "sentinelDecrement" [5, 5] == some (true, none, [0])
#guard runViaIR "sentinelDecrement" [2, 5] == some (false, some (panicBytes 0x11), [])
#guard runViaIR "sentinelIncrementGuarded" [3, 6] == some (true, none, [237])
#guard runViaIR "sentinelIncrementGuarded" [6, 6] == some (true, none, [0])

-- `#2709` array-bounded sentinel walk (`collectBoundedItems`, including `continue` and `Panic(0x32)`)
#guard (do
  let (_, _, s1) ← stepWorld Verity.defaultState "setRawLink" [0x1, 0x11, 3]
  let (_, _, s2) ← stepWorld s1 "setRawLink" [0x11, 0x22, 3]
  let (_, _, s3) ← stepWorld s2 "setRawLink" [0x22, 0x33, 3]
  let (_, _, s4) ← stepWorld s3 "setRawLink" [0x33, 0x1, 3]
  let fitRes ← runOn importedViaIR.model "collectBoundedItems" [4, 0x22] s4
  let oobRes ← runOn importedViaIR.model "collectBoundedItems" [2, 0] s4
  let (_, _, sCycle) ← stepWorld s4 "setRawLink" [0x33, 0x11, 3]
  let cycRes ← runOn importedViaIR.model "collectBoundedItems" [4, 0] sCycle
  return (fitRes == (true, none, [4420, 3]),
          oobRes == (false, some (panicBytes 0x32), []),
          cycRes == (false, some (panicBytes 0x32), []))) ==
  some (true, true, true)

-- 2. `#3045 (2c)` relational `while (h > shorterHeight + 1)` with panicking compound bound
#guard runViaIR "relationalCompoundBound" [7, 3] == some (true, none, [18, 4])
#guard runViaIR "relationalCompoundBound" [4, 3] == some (true, none, [0, 4])
#guard runViaIR "relationalCompoundBound" [7, 2^256 - 1] == some (false, some (panicBytes 0x11), [])

-- 3. `#3045 (2c)` non-final `--depth` vs `depth--` across BOTH `via-IR` and `legacy`
#guard runViaIR "stackPopPreDec" [96, 3, 5, 3, 3, 5, 7] == some (true, none, [7230])
#guard runLegacy "stackPopPreDec" [96, 3, 5, 3, 3, 5, 7] == some (true, none, [7230])
#guard runViaIR "stackPopPostDec" [96, 3, 3, 3, 3, 5, 7] == some (true, none, [7251])
#guard runLegacy "stackPopPostDec" [96, 3, 3, 3, 3, 5, 7] == some (true, none, [7251])
#guard runViaIR "stackPopPreDec" [96, 4, 99, 3, 3, 5, 7] == some (false, some (panicBytes 0x32), [])
#guard runLegacy "stackPopPreDec" [96, 4, 99, 3, 3, 5, 7] == some (false, some (panicBytes 0x32), [])

-- 4. `#3045 (2b)` `continue` in root & helper `for`/`while` loops (including >256 early `return` + `break` + `continue`)
#guard runViaIR "rootForAndWhileContinue" [4, 1, 3] == some (true, none, [35021])
#guard runViaIR "helperAllJumps" [6, 4, 1, 99] == some (true, none, [13, 2])
#guard runLegacy "helperAllJumps" [6, 4, 1, 99] == some (true, none, [13, 2])
#guard runViaIR "helperAllJumps" [600, 598, 10, 596] == some (true, none, [51794, 65])
#guard runLegacy "helperAllJumps" [600, 598, 10, 596] == some (true, none, [51794, 65])

-- 5. `#3045 (2a, 2d)` two-phase `while (true)`, bidirectional `coord`, `!isExhausted`, and cursor `for`
#guard runViaIR "whileTruePhaseMachine" [2, 3, 11, 5, 99] == some (true, none, [12])
#guard runLegacy "whileTruePhaseMachine" [2, 3, 11, 5, 99] == some (true, none, [12])
#guard runViaIR "whileTruePhaseMachine" [2, 3, 20, 5, 11] == some (true, none, [9023])
#guard runLegacy "whileTruePhaseMachine" [2, 3, 20, 5, 11] == some (true, none, [9023])
#guard runViaIR "whileTrueBidirectional" [3, 6, 99] == some (true, none, [785])
#guard runViaIR "whileTrueBidirectional" [6, 3, 99] == some (true, none, [678])
#guard runLegacy "whileTrueBidirectional" [6, 3, 99] == some (true, none, [678])
#guard runViaIR "negatedHelperAndCursorFor" [5, 2, 4] == some (true, none, [12, 7])
#guard runLegacy "negatedHelperAndCursorFor" [5, 2, 4] == some (true, none, [12, 7])

-- 6. OneSlot vs TwoSlots state-count model invariance on both `via-IR` and `legacy`
solidity_import oneSlotIR from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueOneSlot.sol"
  using viaIrProfile
  contract GeneralWhileStateCountOneSlot
  function executeLoops(uint256,uint256)

solidity_import twoSlotsIR from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueTwoSlots.sol"
  using viaIrProfile
  contract GeneralWhileStateCountTwoSlots
  function executeLoops(uint256,uint256)

solidity_import oneSlotLeg from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueOneSlot.sol"
  using legacyProfile
  contract GeneralWhileStateCountOneSlot
  function executeLoops(uint256,uint256)

solidity_import twoSlotsLeg from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueTwoSlots.sol"
  using legacyProfile
  contract GeneralWhileStateCountTwoSlots
  function executeLoops(uint256,uint256)

private def stripSlotBAndName (m : CompilationModel) : String :=
  (repr { m with name := "C", fields := m.fields.filter (·.name != "slotB") }).pretty 1000000

#guard stripSlotBAndName oneSlotIR.model == stripSlotBAndName twoSlotsIR.model
#guard stripSlotBAndName oneSlotLeg.model == stripSlotBAndName twoSlotsLeg.model

-- 7. Located fail-closed rejection controls
/--
error: GeneralWhileAndHelperContinueRejections.sol:13:9: WhileStatement: [solidity-import:unsupported] continue inside a while loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.continueSkipsProgressRoot
while (i < n) {
            if (i == skipAt) {
                continue;
            }
            acc += i;
           
-/
#guard_msgs in
solidity_import rejRootCont from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function continueSkipsProgressRoot(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:23:9: WhileStatement: [solidity-import:unsupported] continue inside a while loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.continueSkipsProgressHelper -> GeneralWhileAndHelperContinueRejections._badHelperContinue
while (depth > 0) {
            if (depth == skipAt) {
                continue;
            }
            --depth;
    
-/
#guard_msgs in
solidity_import rejHelperCont from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function continueSkipsProgressHelper(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:39:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.uncheckedSentinelWrapDec
v != sentinel
-/
#guard_msgs in
solidity_import rejUncheckedSentinel from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function uncheckedSentinelWrapDec(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:48:16: BinaryOperation: [solidity-import:unsupported] while (v != sentinel) with an increasing step requires v <= sentinel at loop entry
closure: GeneralWhileAndHelperContinueRejections.unprovenSentinelInc
v != sentinel
-/
#guard_msgs in
solidity_import rejUnprovenSentinelInc from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function unprovenSentinelInc(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:55:22: Block: [solidity-import:unsupported] a while (true) loop body must end with a progress step and break guard
closure: GeneralWhileAndHelperContinueRejections.unboundedWhileTrueEmpty
{}
-/
#guard_msgs in
solidity_import rejWhileTrueEmpty from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function unboundedWhileTrueEmpty()

/--
error: GeneralWhileAndHelperContinueRejections.sol:60:16: UnaryOperation: [solidity-import:unsupported] a while loop with a negated condition has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.unboundedPointerWhileNegated
!_isNullKey(cur)
-/
#guard_msgs in
solidity_import rejPointerWhile from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function unboundedPointerWhileNegated(bytes32)

/--
error: GeneralWhileAndHelperContinueRejections.sol:69:14: VariableDeclaration: [solidity-import:unsupported] a cursor for loop has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.unboundedPointerCursorFor
bytes32 cur
-/
#guard_msgs in
solidity_import rejPointerCursorFor from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function unboundedPointerCursorFor(bytes32)

/--
error: GeneralWhileAndHelperContinueRejections.sol:101:17: BinaryOperation: [solidity-import:unsupported] a while (true) break condition must test v == 0
closure: GeneralWhileAndHelperContinueRejections.whileTrueContinueBeforeExitGuard
cur >= target
-/
#guard_msgs in
solidity_import rejWhileTrueContBeforeGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function whileTrueContinueBeforeExitGuard(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:108:9: WhileStatement: [solidity-import:unsupported] continue inside a cursor for loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.cursorForContinueSkipsBodyStep
for (RangeCursor memory c = RangeCursor({pos: 0, limit: limit}); !_cursorExhausted(c); ++iters) {
            if (c.pos
-/
#guard_msgs in
solidity_import rejCursorForContSkip from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForContinueSkipsBodyStep(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:123:9: WhileStatement: [solidity-import:unsupported] continue inside a while loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.whileTrueBidirContinueWithSideEffect
while (true) {
            if (coord == start) {
                break;
            }
            if (coord == skipVal)
-/
#guard_msgs in
solidity_import rejWhileTrueBidirCont from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function whileTrueBidirContinueWithSideEffect(uint256,uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:137:22: Block: [solidity-import:unsupported] a while (true) loop body must end with a progress step and break guard
closure: GeneralWhileAndHelperContinueRejections.whileTruePhaseAsBound
{
            if (phase == 0) {
                phase = 100;
            } else {
                cur += 1;
-/
#guard_msgs in
solidity_import rejWhileTruePhaseBound from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function whileTruePhaseAsBound()

/--
error: GeneralWhileAndHelperContinueRejections.sol:157:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.uncheckedOrderSwapArrayIndex
idx != stopAt
-/
#guard_msgs in
solidity_import rejUncheckedOrderSwapArrayIdx from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function uncheckedOrderSwapArrayIndex(uint256,uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:175:22: Block: [solidity-import:unsupported] a while (true) loop body must end with a progress step and break guard
closure: GeneralWhileAndHelperContinueRejections.whileTrueUnprovenPhaseEntry
{
            if (phase == 0) {
                phase = 1;
                cur = start;
            } else {
-/
#guard_msgs in
solidity_import rejUnprovenPhaseEntry from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function whileTrueUnprovenPhaseEntry(uint256,uint16,uint16,uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:190:14: VariableDeclaration: [solidity-import:unsupported] a cursor for loop has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.cursorForBodyMutatesMember
RangeCursor memory c
-/
#guard_msgs in
solidity_import rejCursorForBodyMutates from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForBodyMutatesMember(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:207:16: BinaryOperation: [solidity-import:unsupported] while (v != sentinel) with an increasing step requires v <= sentinel at loop entry
closure: GeneralWhileAndHelperContinueRejections.clobberedStructGuardSentinelInc
v != s.pos
-/
#guard_msgs in
solidity_import rejClobberedStructGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function clobberedStructGuardSentinelInc(uint16,uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:216:16: BinaryOperation: [solidity-import:unsupported] a while loop condition must test v != 0 or v > 0
closure: GeneralWhileAndHelperContinueRejections.tupleStructMemberWriteInWhile
c.pos < c.limit
-/
#guard_msgs in
solidity_import rejTupleStructMemberWrite from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function tupleStructMemberWriteInWhile(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:230:16: BinaryOperation: [solidity-import:unsupported] while loop jumps require a uint256 loop variable
closure: GeneralWhileAndHelperContinueRejections.narrowAndBreakWhile
true && v != 0
-/
#guard_msgs in
solidity_import rejNarrowAndBreakWhile from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function narrowAndBreakWhile(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:244:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.narrowedConstSentinelWrap
v != 10
-/
#guard_msgs in
solidity_import rejNarrowedConstWrap from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function narrowedConstSentinelWrap()

/--
error: GeneralWhileAndHelperContinueRejections.sol:258:16: BinaryOperation: [solidity-import:unsupported] while (v != sentinel) with an increasing step requires v <= sentinel at loop entry
closure: GeneralWhileAndHelperContinueRejections.asmLengthShrinkClobbersGuard
v != arr.length
-/
#guard_msgs in
solidity_import rejAsmLenShrinkGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function asmLengthShrinkClobbersGuard(uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:269:37: UnaryOperation: [solidity-import:unsupported] assignment expression in multi-argument call requires explicit evaluation-order support
closure: GeneralWhileAndHelperContinueRejections.calldataArrayBesidePreDec
--d
-/
#guard_msgs in
solidity_import rejCalldataArrBesidePreDec from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function calldataArrayBesidePreDec(«uint8[]»,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:278:16: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.uncheckedContinueTruncated
v != sentinel
-/
#guard_msgs in
solidity_import rejUncheckedContTrunc from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function uncheckedContinueTruncated(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:298:35: Block: [solidity-import:unsupported] a binary-search while loop body must declare mid followed by an if/else update
closure: GeneralWhileAndHelperContinueRejections.mixedBranchSentinelTruncated
{
                if (bigStep) {
                    v += 3;
                } else {
                    v += 1;
-/
#guard_msgs in
solidity_import rejMixedBranchSentinel from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function mixedBranchSentinelTruncated(bool)

/--
error: GeneralWhileAndHelperContinueRejections.sol:314:24: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.nestedLoopStaleZeroInit
v != s
-/
#guard_msgs in
solidity_import rejNestedLoopStaleZeroInit from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function nestedLoopStaleZeroInit()

/--
error: GeneralWhileAndHelperContinueRejections.sol:326:55: BinaryOperation: [solidity-import:unsupported] while (v != sentinel) with an increasing step requires v <= sentinel at loop entry
closure: GeneralWhileAndHelperContinueRejections.forInitClobbersGuard
v != limit
-/
#guard_msgs in
solidity_import rejForInitClobbersGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function forInitClobbersGuard()

/--
error: GeneralWhileAndHelperContinueRejections.sol:341:20: UnaryOperation: [solidity-import:unsupported] a while loop with a negated condition has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.negatedHelperParamMutationTruncates
!_isPastNext(v, bound)
-/
#guard_msgs in
solidity_import rejNegHelperParamMut from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function negatedHelperParamMutationTruncates(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:354:14: VariableDeclaration: [solidity-import:unsupported] a cursor for loop has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.cursorForMutatesStructBound
bytes32 cur
-/
#guard_msgs in
solidity_import rejCursorForMutatesStructBound from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForMutatesStructBound(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:369:9: WhileStatement: [solidity-import:unsupported] continue inside a while loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.twoPhaseSuffixUncheckedWrap
while (true) {
            if (phase == 0) {
                phase = 1;
                cur = start;
                con
-/
#guard_msgs in
solidity_import rejTwoPhaseSuffixUnchecked from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function twoPhaseSuffixUncheckedWrap(uint8,uint8)

/--
error: GeneralWhileAndHelperContinueRejections.sol:405:13: UncheckedBlock: [solidity-import:unsupported] a while (true) loop must end with `if (v == 0) break;`
closure: GeneralWhileAndHelperContinueRejections.bidirIfBranchUncheckedWrap
unchecked {
                acc += 1;
            }
-/
#guard_msgs in
solidity_import rejBidirIfBranchUnchecked from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function bidirIfBranchUncheckedWrap(uint8,uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:425:13: ExpressionStatement: [solidity-import:unsupported] a while (true) loop must end with `if (v == 0) break;`
closure: GeneralWhileAndHelperContinueRejections.bidirIfSignedInt8
acc += 1
-/
#guard_msgs in
solidity_import rejBidirIfSignedInt8 from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function bidirIfSignedInt8()

/--
error: GeneralWhileAndHelperContinueRejections.sol:432:16: BinaryOperation: [solidity-import:unsupported] a while loop condition must test v != 0 or v > 0
closure: GeneralWhileAndHelperContinueRejections.truncatingVarStrideWrap
cur < 10
-/
#guard_msgs in
solidity_import rejTruncatingVarStride from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function truncatingVarStrideWrap(uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:461:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.delegateCallClobbersLoopGuard
v != lim
-/
#guard_msgs in
solidity_import rejDelegateCallClobbersGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function delegateCallClobbersLoopGuard(bytes,uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:481:34: UnaryOperation: [solidity-import:unsupported] assignment expression in multi-argument call requires explicit evaluation-order support
closure: GeneralWhileAndHelperContinueRejections.storageToMemoryBesideInc
++flatMap[k]
-/
#guard_msgs in
solidity_import rejStorageToMemoryBesideInc from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using legacyProfile
  contract GeneralWhileAndHelperContinueRejections
  function storageToMemoryBesideInc(uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:488:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.hexLiteralDistinctSentinel
v != uint8(bytes1(hex"fe"))
-/
#guard_msgs in
solidity_import rejHexLiteralDistinctSentinel from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function hexLiteralDistinctSentinel()

/--
error: GeneralWhileAndHelperContinueRejections.sol:502:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.customUdvtOperatorGuard
v != s
-/
#guard_msgs in
solidity_import rejCustomUdvtOperatorGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function customUdvtOperatorGuard()

/--
error: GeneralWhileAndHelperContinueRejections.sol:523:13: UncheckedBlock: [solidity-import:unsupported] a while (true) loop must end with `if (v == 0) break;`
closure: GeneralWhileAndHelperContinueRejections.whileTrueNoopHelperUnbounded
unchecked {
                acc += 1;
            }
-/
#guard_msgs in
solidity_import rejWhileTrueNoopHelper from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function whileTrueNoopHelperUnbounded()

/--
error: GeneralWhileAndHelperContinueRejections.sol:539:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.helperMaybeRevertGuardWrap
v != sentinel
-/
#guard_msgs in
solidity_import rejHelperMaybeRevertGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function helperMaybeRevertGuardWrap(uint8,uint8)

/--
error: GeneralWhileAndHelperContinueRejections.sol:560:14: VariableDeclaration: [solidity-import:unsupported] a cursor for loop has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.cursorForHelperNarrowTruncatingStep
NarrowCursor8 memory c
-/
#guard_msgs in
solidity_import rejCursorForHelperNarrowTrunc from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForHelperNarrowTruncatingStep()

/--
error: GeneralWhileAndHelperContinueRejections.sol:574:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.selfRefExprInitWrap
v != 4
-/
#guard_msgs in
solidity_import rejSelfRefExprInitWrap from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function selfRefExprInitWrap(uint8)

/--
error: GeneralWhileAndHelperContinueRejections.sol:584:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.subdenomSentinelWrap
v != uint16(uint256(1 minutes))
-/
#guard_msgs in
solidity_import rejSubdenomSentinelWrap from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function subdenomSentinelWrap()

/--
error: GeneralWhileAndHelperContinueRejections.sol:595:9: WhileStatement: [solidity-import:unsupported] continue inside a while loop must progress the loop bound on every path
closure: GeneralWhileAndHelperContinueRejections.twoPhaseClobbersGuardWrap
while (true) {
            if (phase == 0) {
                phase = 1;
                cur = 10;
                contin
-/
#guard_msgs in
solidity_import rejTwoPhaseClobbersGuard from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function twoPhaseClobbersGuardWrap(uint8)

/--
error: GeneralWhileAndHelperContinueRejections.sol:620:16: BinaryOperation: [solidity-import:unsupported] binary-search while (low != high) requires low to be zero at loop entry
closure: GeneralWhileAndHelperContinueRejections.cursorForInitClobbersZeroInit
low != high
-/
#guard_msgs in
solidity_import rejCursorForInitClobbersZeroInit from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForInitClobbersZeroInit(uint256,uint256)

/--
error: GeneralWhileAndHelperContinueRejections.sol:642:20: BinaryOperation: [solidity-import:unsupported] an unchecked while (v != sentinel) loop can wrap past its sentinel
closure: GeneralWhileAndHelperContinueRejections.widthMismatchSentinelWrap
v != _shl8Wide(a)
-/
#guard_msgs in
solidity_import rejWidthMismatchSentinel from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function widthMismatchSentinelWrap(uint8,uint16)

/--
error: GeneralWhileAndHelperContinueRejections.sol:651:14: VariableDeclaration: [solidity-import:unsupported] a cursor for loop has no derivable iteration bound
closure: GeneralWhileAndHelperContinueRejections.cursorForContinueCancelsStep
bytes32 tag
-/
#guard_msgs in
solidity_import rejCursorForContinueCancelsStep from "Contracts/SolidityImportSmoke" entry "GeneralWhileAndHelperContinueRejections.sol"
  using viaIrProfile
  contract GeneralWhileAndHelperContinueRejections
  function cursorForContinueCancelsStep(uint256)

end SolidityImportSmoke.GeneralWhileAndHelperContinueChecks
