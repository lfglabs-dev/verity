import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential
import Compiler.SolidityImport.TransactionAccess

/-!
Yul `leave` (`YulLeaveOneSlot.sol`, `YulLeaveFixedTrip.sol`, `YulLeaveLoopTrip.sol`,
`YulLeaveRejections.sol`).

`leave` exits the innermost user-defined Yul function immediately: the return variables keep the
values they already hold, and every remaining statement of that function is skipped — the rest of an
enclosing `{ ... }` block, `if` body or `switch` arm, and the remaining body, `post` block and
condition re-tests of every enclosing `for` loop. Since the importer has no Yul call stack, a
function body is inlined at its call site and `leave` is lowered with a per-function flag: the
function's return variables are fresh bindings, `leave` sets the flag, and every statement after one
that may `leave` (in whatever block, arm or loop it sits) runs only while the flag is still `0`. A
`leave` is therefore not a `break` (which only leaves one loop), not a no-op, and not a return that
loses the values assigned before it.

Expected values are solc 0.8.34 on Anvil (osaka, 466 optimizer runs), the same for both pipelines;
`stored` and `last` are the only state variables.
-/
namespace SolidityImportSmoke.YulLeaveChecks
open Compiler.CompilationModel

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulLeaveOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveOneSlot
  function leaveBasic(uint256)
  function leaveDefaultReturn(uint256)
  function leaveInNestedBlock(uint256)
  function leaveInNestedIf(uint256,uint256)
  function leaveInSwitch(uint256)
  function leaveFromLoop(uint256)
  function leaveFromNestedLoop(uint256)
  function leaveFromForPost(uint256)
  function leaveWithBreak(uint256)
  function leaveWithContinue(uint256)
  function leaveFromLoopAfterStore(uint256)
  function leaveVoidFunction(uint256)
  function leaveInCalledFunction(uint256)
  function leaveScopeIsolation(uint256)
  function leaveRightToLeftArgs()
  function leaveRightToLeftRead()
  function leaveInForwardNestedFunction(uint256)
  function leaveMultiReturn(uint256)
  function leaveMultiReturnAssign(uint256)
  function leaveFromForPre(uint256)
  function leaveFromForPreStore(uint256)
  function leaveFromForPreTwice(uint256)
  function leaveFromForPrefixLocal(uint256)
  function leaveFromForLateLocal(uint256)
  function siblingLoopLocals(uint256)
  function siblingLoopRenamed(uint256)
  function siblingBlockLocal(uint256)
  function siblingLoopAfterLeave(uint256)
  function leaveConditionReads(uint256)
  function cleanPtrBeforeLeave(uint256)
  function cleanBeforeLeave(uint256)
  function cleanZeroSlotBeforeLeave(uint256)
  function leaveWithScratchBase(uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulLeaveOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveOneSlot
  function leaveBasic(uint256)
  function leaveDefaultReturn(uint256)
  function leaveInNestedBlock(uint256)
  function leaveInNestedIf(uint256,uint256)
  function leaveInSwitch(uint256)
  function leaveFromLoop(uint256)
  function leaveFromNestedLoop(uint256)
  function leaveFromForPost(uint256)
  function leaveWithBreak(uint256)
  function leaveWithContinue(uint256)
  function leaveFromLoopAfterStore(uint256)
  function leaveVoidFunction(uint256)
  function leaveInCalledFunction(uint256)
  function leaveScopeIsolation(uint256)
  function leaveRightToLeftArgs()
  function leaveRightToLeftRead()
  function leaveInForwardNestedFunction(uint256)
  function leaveMultiReturn(uint256)
  function leaveMultiReturnAssign(uint256)
  function leaveFromForPre(uint256)
  function leaveFromForPreStore(uint256)
  function leaveFromForPreTwice(uint256)
  function leaveFromForPrefixLocal(uint256)
  function leaveFromForLateLocal(uint256)
  function siblingLoopLocals(uint256)
  function siblingLoopRenamed(uint256)
  function siblingBlockLocal(uint256)
  function siblingLoopAfterLeave(uint256)
  function leaveConditionReads(uint256)
  function cleanPtrBeforeLeave(uint256)
  function cleanBeforeLeave(uint256)
  function cleanZeroSlotBeforeLeave(uint256)
  function leaveWithScratchBase(uint256)

solidity_import fixedLegacy from "Contracts/SolidityImportSmoke" entry "YulLeaveFixedTrip.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveFixedTrip
  function leaveInNestedBlock(uint256)

solidity_import fixedIr from "Contracts/SolidityImportSmoke" entry "YulLeaveFixedTrip.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveFixedTrip
  function leaveInNestedBlock(uint256)

solidity_import loopLegacy from "Contracts/SolidityImportSmoke" entry "YulLeaveLoopTrip.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveLoopTrip
  function leaveFromLoop(uint256)

solidity_import loopIr from "Contracts/SolidityImportSmoke" entry "YulLeaveLoopTrip.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulLeaveLoopTrip
  function leaveFromLoop(uint256)

private def run (model : CompilationModel) (name : String) (args : List Nat) :
    Option Denote.DenoteResult :=
  (model.functions.find? (·.name == name)).map fun f =>
    Denote.denoteFunction SolidityImport.Differential.oracle model f
      { sender := 1, functionSelector := 0, args } Verity.defaultState

private def returns (model : CompilationModel) (name : String) (args : List Nat) (n : Nat) : Bool :=
  match run model name args with
  | some r => r.success && r.returnWords == [n]
  | none => false

/-- Both imported pipelines: the legacy and the via-IR AST of the same source. -/
private def everywhere (check : CompilationModel → Bool) : Bool :=
  [oneLegacy.model, oneIr.model].all check

/-- Both pipelines of the nested fixed-trip fixture, whose results the theorems below cover. -/
private def bothFixed (check : CompilationModel → Bool) : Bool :=
  [fixedLegacy.model, fixedIr.model].all check

/-- Both pipelines of the loop fixed-trip fixture. -/
private def bothLoop (check : CompilationModel → Bool) : Bool :=
  [loopLegacy.model, loopIr.model].all check

/-- `leave` keeps the value assigned before it, skips the assignment after it, and the caller's
statements after the call still run. -/
private def leaveBasicOk (m : CompilationModel) : Bool :=
  returns m "leaveBasic" [0] 10001 && returns m "leaveBasic" [1] 11002 &&
  returns m "leaveBasic" [5] 11006 && returns m "leaveBasic" [2 ^ 256 - 1] 11000

/-- A `leave` before any assignment returns the default `0`. -/
private def leaveDefaultReturnOk (m : CompilationModel) : Bool :=
  returns m "leaveDefaultReturn" [0] 0 && returns m "leaveDefaultReturn" [1] 5

/-- `leave` in a standalone block skips the rest of the block and the statements after it. -/
private def leaveInNestedBlockOk (m : CompilationModel) : Bool :=
  returns m "leaveInNestedBlock" [0] 7 && returns m "leaveInNestedBlock" [3] 108

/-- `leave` under two `if`s skips every enclosing tail. -/
private def leaveInNestedIfOk (m : CompilationModel) : Bool :=
  returns m "leaveInNestedIf" [0, 0] 1 && returns m "leaveInNestedIf" [0, 1] 111 &&
  returns m "leaveInNestedIf" [1, 0] 101 && returns m "leaveInNestedIf" [1, 1] 101

/-- `leave` in a `switch` arm skips the statements after the switch. -/
private def leaveInSwitchOk (m : CompilationModel) : Bool :=
  returns m "leaveInSwitch" [0] 2 && returns m "leaveInSwitch" [1] 1012 &&
  returns m "leaveInSwitch" [5] 1102

/-- `leave` from a loop skips the rest of the body, the `post` block, the later iterations and the
post-loop statement. -/
private def leaveFromLoopOk (m : CompilationModel) : Bool :=
  returns m "leaveFromLoop" [0] 0 && returns m "leaveFromLoop" [1] 11 &&
  returns m "leaveFromLoop" [2] 22 && returns m "leaveFromLoop" [9] 1033

/-- `leave` from an inner loop exits the outer loop too. -/
private def leaveFromNestedLoopOk (m : CompilationModel) : Bool :=
  returns m "leaveFromNestedLoop" [0] 0 && returns m "leaveFromNestedLoop" [1] 11 &&
  returns m "leaveFromNestedLoop" [2] 138 && returns m "leaveFromNestedLoop" [3] 1254 &&
  returns m "leaveFromNestedLoop" [99] 1254

/-- `leave` in a loop's `post` block skips the rest of it, the re-test and every later iteration. -/
private def leaveFromForPostOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForPost" [0] 1033 && returns m "leaveFromForPost" [1] 11 &&
  returns m "leaveFromForPost" [2] 22 && returns m "leaveFromForPost" [3] 33 &&
  returns m "leaveFromForPost" [9] 1033

/-- `leave` next to `break`: `leave` exits the function where `break` only leaves the loop. -/
private def leaveWithBreakOk (m : CompilationModel) : Bool :=
  returns m "leaveWithBreak" [0] 0 && returns m "leaveWithBreak" [1] 11 &&
  returns m "leaveWithBreak" [2] 22 && returns m "leaveWithBreak" [3] 1022 &&
  returns m "leaveWithBreak" [9] 1022

/-- `leave` next to `continue`: a continuing iteration still runs `post`, a leaving one does not. -/
private def leaveWithContinueOk (m : CompilationModel) : Bool :=
  returns m "leaveWithContinue" [0] 0 && returns m "leaveWithContinue" [1] 1032 &&
  returns m "leaveWithContinue" [2] 21 && returns m "leaveWithContinue" [9] 1032

/-- `leave` in a loop that writes storage: the update before it holds, the ones after it and after
the loop are skipped. -/
private def leaveFromLoopAfterStoreOk (m : CompilationModel) : Bool :=
  returns m "leaveFromLoopAfterStore" [0] 1 && returns m "leaveFromLoopAfterStore" [1] 102 &&
  returns m "leaveFromLoopAfterStore" [2] 203 && returns m "leaveFromLoopAfterStore" [9] 1303

/-- A `0`-return Yul function: `leave` skips its second `sstore` while the caller's next call runs. -/
private def leaveVoidFunctionOk (m : CompilationModel) : Bool :=
  returns m "leaveVoidFunction" [0] 12 && returns m "leaveVoidFunction" [1] 22 &&
  returns m "leaveVoidFunction" [2] 22

/-- `leave` in an inner function exits only that function. -/
private def leaveInCalledFunctionOk (m : CompilationModel) : Bool :=
  returns m "leaveInCalledFunction" [0] 1001 && returns m "leaveInCalledFunction" [1] 1102

/-- A Yul function body never sees the caller's Yul `let`s. -/
private def leaveScopeIsolationOk (m : CompilationModel) : Bool :=
  returns m "leaveScopeIsolation" [0] 109 && returns m "leaveScopeIsolation" [1] 111

/-- Arguments are evaluated right to left: `201`, not the `102` of a left-to-right lowering. -/
private def leaveRightToLeftArgsOk (m : CompilationModel) : Bool :=
  returns m "leaveRightToLeftArgs" [] 201

/-- Each argument is bound as its own effects finish: `pick(change(), sload(0))` passes the `7` slot
0 held before `change()` wrote `9`. -/
private def leaveRightToLeftReadOk (m : CompilationModel) : Bool :=
  returns m "leaveRightToLeftRead" [] 7

/-- A function declared after its call inside another body is visible there. -/
private def leaveInForwardNestedFunctionOk (m : CompilationModel) : Bool :=
  returns m "leaveInForwardNestedFunction" [0] 12 &&
  returns m "leaveInForwardNestedFunction" [1] 11 &&
  returns m "leaveInForwardNestedFunction" [3] 13

/-- A two-result function keeps the assigned word and the default zero the `leave` skipped. -/
private def leaveMultiReturnOk (m : CompilationModel) : Bool :=
  returns m "leaveMultiReturn" [0] 1 && returns m "leaveMultiReturn" [1] 3002 &&
  returns m "leaveMultiReturn" [5] 7006

/-- The same two-result call assigned to two existing Yul variables. -/
private def leaveMultiReturnAssignOk (m : CompilationModel) : Bool :=
  returns m "leaveMultiReturnAssign" [0] 1 && returns m "leaveMultiReturnAssign" [1] 3002 &&
  returns m "leaveMultiReturnAssign" [5] 7006

/-- `leave` in a `for` loop's `init`: the loop is skipped whole — no body, no `post`, no post-loop
statement — and the `let i := 0` declared after the exit is only used on the fallthrough. -/
private def leaveFromForPreOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForPre" [0] 0 && returns m "leaveFromForPre" [1] 1022 &&
  returns m "leaveFromForPre" [2] 1022 && returns m "leaveFromForPre" [9] 1022

/-- The same loop with an observable `post` block and post-loop statement in storage. -/
private def leaveFromForPreStoreOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForPreStore" [0] 0 && returns m "leaveFromForPreStore" [1] 1022 &&
  returns m "leaveFromForPreStore" [2] 1022 && returns m "leaveFromForPreStore" [9] 1022

/-- The zero slot restored before the `leave` leaves every path clean: the positive control for the
dirty-slot refusal in `YulLeaveRejections.sol`. -/
private def cleanBeforeLeaveOk (m : CompilationModel) : Bool :=
  returns m "cleanBeforeLeave" [0] 0 && returns m "cleanBeforeLeave" [1] 11

/-- Two conditional exits in `init`: the first one that fires stops the loop, so `x = 0` and
`x = 1` both return the `7` assigned before the loop and only the fallthrough runs it. -/
private def leaveFromForPreTwiceOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForPreTwice" [0] 7 && returns m "leaveFromForPreTwice" [1] 7 &&
  returns m "leaveFromForPreTwice" [2] 109 && returns m "leaveFromForPreTwice" [3] 109

/-- Two sequential loops that both declare `i` in `init`: each is scoped to its own loop. -/
private def siblingLoopLocalsOk (m : CompilationModel) : Bool :=
  returns m "siblingLoopLocals" [0] 22 && returns m "siblingLoopLocals" [1] 12 &&
  returns m "siblingLoopLocals" [2] 2 && returns m "siblingLoopLocals" [3] 2

/-- The renamed control for `siblingLoopLocals`. -/
private def siblingLoopRenamedOk (m : CompilationModel) : Bool :=
  returns m "siblingLoopRenamed" [0] 22 && returns m "siblingLoopRenamed" [1] 12 &&
  returns m "siblingLoopRenamed" [2] 2 && returns m "siblingLoopRenamed" [3] 2

/-- A `let` in a sibling `if` after a loop that declared the same name. -/
private def siblingBlockLocalOk (m : CompilationModel) : Bool :=
  returns m "siblingBlockLocal" [0] 2 && returns m "siblingBlockLocal" [1] 12 &&
  returns m "siblingBlockLocal" [2] 12 && returns m "siblingBlockLocal" [3] 12

/-- The same reuse after a loop with a conditional `leave`: the exit skips both loops. -/
private def siblingLoopAfterLeaveOk (m : CompilationModel) : Bool :=
  returns m "siblingLoopAfterLeave" [0] 22 && returns m "siblingLoopAfterLeave" [1] 12 &&
  returns m "siblingLoopAfterLeave" [2] 2 && returns m "siblingLoopAfterLeave" [3] 0

/-- A `let` declared after both conditional exits is still in scope for the guarded loop. -/
private def leaveFromForLateLocalOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForLateLocal" [0] 0 && returns m "leaveFromForLateLocal" [1] 0 &&
  returns m "leaveFromForLateLocal" [2] 2 && returns m "leaveFromForLateLocal" [3] 2

/-- A `let` declared before the conditional exit stays assignable in the `post` block behind it. -/
private def leaveFromForPrefixLocalOk (m : CompilationModel) : Bool :=
  returns m "leaveFromForPrefixLocal" [0] 0 && returns m "leaveFromForPrefixLocal" [1] 2 &&
  returns m "leaveFromForPrefixLocal" [2] 2 && returns m "leaveFromForPrefixLocal" [3] 2

/-- The free-memory pointer restored before the conditional exit: the positive control for the
refusal in `YulLeaveRejections.sol`. -/
private def cleanPtrBeforeLeaveOk (m : CompilationModel) : Bool :=
  returns m "cleanPtrBeforeLeave" [0] 0 && returns m "cleanPtrBeforeLeave" [1] 17

/-- The storage keys read on the path `x` takes through `leaveConditionReads`, in order. -/
private def conditionReadsOf (m : CompilationModel) (name : String) (x : Nat) : Option (List Nat) :=
  match m.functions.find? (·.name == name) with
  | none => none
  | some f =>
    match Denote.bindExternalParams 0 f.bindingParams [x] with
    | none => none
    | some bs =>
      let world := ((Verity.defaultState.writeSlot 10 1).writeSlot 11 1).writeSlot 12 1
      match SolidityImport.Transactions.observedBodyAccesses SolidityImport.Differential.oracle
          (Denote.effectiveFields m) { world, bindings := bs } f.body m.events with
      | .error _ => none
      | .ok keys => keys.mapM fun k => match k with
        | .slot n => some n
        | _ => none

/-- The condition reads each exit path performs: none after an `init` exit, the first slot after a
body or `post` exit, and all three when the counter is exhausted (Yul's `and` evaluates both
operands, so the slot is read even when the counter test already fails). -/
private def leaveConditionReadsOk (m : CompilationModel) : Bool :=
  conditionReadsOf m "leaveConditionReads" 0 == some [] &&
  conditionReadsOf m "leaveConditionReads" 1 == some [10] &&
  conditionReadsOf m "leaveConditionReads" 2 == some [10] &&
  conditionReadsOf m "leaveConditionReads" 3 == some [10, 11, 12]

/-- `0x60` is written and cleared again before the conditional exit, so the block imports. -/
private def cleanZeroSlotBeforeLeaveOk (m : CompilationModel) : Bool :=
  returns m "cleanZeroSlotBeforeLeave" [0] 0 && returns m "cleanZeroSlotBeforeLeave" [1] 11 &&
  returns m "cleanZeroSlotBeforeLeave" [5] 15

/-- The argument is the leaving index of a nested block: `10` when it leaves (`x = 0`) and `111`
otherwise. Both cases are theorems over the import below, so the result is known for every word;
these anchored values, `x = 2^256 - 1` included, are the independent check against the compiled
bytecode. -/
private def fixedTripLeaveOk (m : CompilationModel) : Bool :=
  returns m "leaveInNestedBlock" [0] 10 && returns m "leaveInNestedBlock" [1] 111 &&
  returns m "leaveInNestedBlock" [2] 111 && returns m "leaveInNestedBlock" [2 ^ 256 - 1] 111

/-- The argument is the leaving index of a two-iteration loop: `0` when the first iteration leaves,
`11` when the second does, and `122` for every index at or above the trip count. All three are
theorems over the import below. A lowering that ran `post` after a `leave`, or that treated `leave`
as a `break`, changes one of the three. -/
private def loopTripLeaveOk (m : CompilationModel) : Bool :=
  returns m "leaveFromLoop" [0] 0 && returns m "leaveFromLoop" [1] 11 &&
  returns m "leaveFromLoop" [2] 122 && returns m "leaveFromLoop" [2 ^ 256 - 1] 122

/-- The first `forEachWhile` in a statement list, however deeply nested, with its guard and body. -/
private partial def firstLoop : List Stmt → Option (Expr × List Stmt)
  | [] => none
  | .forEachWhile _ _ guard body :: _ => some (guard, body)
  | .ite _ yes no :: rest => firstLoop yes <|> firstLoop no <|> firstLoop rest
  | .unsafeBlock _ body :: rest => firstLoop body <|> firstLoop rest
  | _ :: rest => firstLoop rest

/-- The first loop of a function's body, and the statement immediately before it when the loop is a
top-level statement of the body. -/
private def loopWithPre (m : CompilationModel) (name : String) :
    Option (Option Stmt × Expr × List Stmt) :=
  let rec find : List Stmt → Option (Option Stmt × Expr × List Stmt)
    | [] => none
    | [.forEachWhile _ _ guard body] => some (none, guard, body)
    | s :: (.forEachWhile _ _ guard body :: _) => some (some s, guard, body)
    | _ :: rest => find rest
  (m.functions.find? (·.name == name)).bind fun f => find f.body

/-- A loop that may `leave` caches the condition in its flag before the loop, guards on the loop
flag and the function's leave flag together (pure local reads only, so no storage or memory read
that Yul does not perform), and fences its `post` block and re-test on the leave flag. A lowering
that left the source condition in the guard, that ran `post` after a `leave`, or that reused the
loop flag for both exits, fails this. -/
private def leaveLoopShape (m : CompilationModel) (name : String) : Bool :=
  match loopWithPre m name with
  | some (some (.letVar _ _), .eq (.add (.localVar _) (.localVar _)) (.literal 0), body) =>
      match body.getLast? with
      | some (.ite (.eq (.localVar _) (.literal 0)) _ _) => true
      | _ => false
  | _ => false

/-- A `leave` in a `for` loop's `init` gates the whole loop: the function body carries one `ite`
whose guard is the function's leave flag and whose branch holds the loop, so neither the condition
nor the body runs once the flag is set. -/
private def preLeaveGateShape (m : CompilationModel) (name : String) : Bool :=
  let rec containsLoop : List Stmt → Bool
    | [] => false
    | .forEachWhile _ _ _ _ :: _ => true
    | .ite _ yes no :: rest => containsLoop yes || containsLoop no || containsLoop rest
    | _ :: rest => containsLoop rest
  let rec find : List Stmt → Bool
    | [] => false
    | .ite (.eq (.localVar _) (.literal 0)) yes _ :: rest => containsLoop yes || find rest
    | _ :: rest => find rest
  ((m.functions.find? (·.name == name)).map fun f => find f.body).getD false

#guard everywhere leaveBasicOk
#guard everywhere leaveDefaultReturnOk
#guard everywhere leaveInNestedBlockOk
#guard everywhere leaveInNestedIfOk
#guard everywhere leaveInSwitchOk
#guard everywhere leaveFromLoopOk
#guard everywhere leaveFromNestedLoopOk
#guard everywhere leaveFromForPostOk
#guard everywhere leaveWithBreakOk
#guard everywhere leaveWithContinueOk
#guard everywhere leaveFromLoopAfterStoreOk
#guard everywhere leaveVoidFunctionOk
#guard everywhere leaveInCalledFunctionOk
#guard everywhere leaveScopeIsolationOk
#guard everywhere leaveRightToLeftArgsOk
#guard everywhere cleanBeforeLeaveOk
#guard everywhere leaveRightToLeftReadOk
#guard everywhere leaveInForwardNestedFunctionOk
#guard everywhere leaveMultiReturnOk
#guard everywhere leaveMultiReturnAssignOk
#guard everywhere leaveFromForPreOk
#guard everywhere leaveFromForPreStoreOk
#guard everywhere cleanZeroSlotBeforeLeaveOk
#guard everywhere leaveFromForPreTwiceOk
#guard everywhere leaveFromForPrefixLocalOk
#guard everywhere leaveFromForLateLocalOk
#guard everywhere siblingLoopLocalsOk
#guard everywhere siblingLoopRenamedOk
#guard everywhere siblingBlockLocalOk
#guard everywhere siblingLoopAfterLeaveOk
#guard everywhere leaveConditionReadsOk
#guard everywhere cleanPtrBeforeLeaveOk
#guard everywhere fun m => returns m "leaveWithScratchBase" [0] 7 && returns m "leaveWithScratchBase" [3] 13
#guard everywhere (preLeaveGateShape · "leaveFromForPre")
#guard everywhere (preLeaveGateShape · "leaveFromForPreStore")
#guard bothFixed fixedTripLeaveOk
#guard bothLoop loopTripLeaveOk
#guard everywhere (leaveLoopShape · "leaveFromLoop")
#guard everywhere (leaveLoopShape · "leaveFromNestedLoop")
#guard everywhere (leaveLoopShape · "leaveFromForPost")

--
-- Rejections. Each refused construct is reported at its own node, so nothing this importer cannot
-- lower becomes an approximation: direct and mutual recursion (inlining them would not terminate),
-- a `leave` that skips a zero-slot restore (`cleanZeroSlotBeforeLeave` above is the positive
-- control), a `leave` that skips a free-memory pointer restore (`cleanPtrBeforeLeave` above is the
-- positive control: the same function with the restore moved before the exit), an unbounded loop
-- containing a `leave`, dead unsupported code after a `leave`, a user call in a `for` condition, and
-- a stateful sibling argument.

/--
error: YulLeaveRejections.sol:17:39: YulFunctionCall: [solidity-import:unsupported] recursive Yul function call f
closure: DirectRecursionC.run
f(add(v, 1))
-/
#guard_msgs in
solidity_import leaveRejectDirectRecursionC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DirectRecursionC
  function run(uint256)

/--
error: YulLeaveRejections.sol:28:43: YulFunctionCall: [solidity-import:unsupported] recursive Yul function call a
closure: MutualRecursionC.run
a(v)
-/
#guard_msgs in
solidity_import leaveRejectMutualRecursionC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract MutualRecursionC
  function run(uint256)

/--
error: YulLeaveRejections.sol:36:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the zero slot at 0x60 to zero before it ends
closure: ZeroSlotLeaveC.run
assembly { function f(v) -> out { mstore(0x60, 1) if eq(v, 0) { leave } mstore(0x60, 0) out := v } r := f(x) }
-/
#guard_msgs in
solidity_import leaveRejectZeroSlotLeaveC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ZeroSlotLeaveC
  function run(uint256)

/--
error: YulLeaveRejections.sol:45:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: FreePointerLeaveC.run
assembly { function f(v)->o { let p := mload(0x40) mstore(0x40,0x80) if iszero(v) { leave } mstore(0x40,p) } r := f(x) }
-/
#guard_msgs in
solidity_import leaveRejectFreePointerLeaveC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FreePointerLeaveC
  function run(uint256)

/--
error: YulLeaveRejections.sol:51:43: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: UnboundedLeaveLoopC.run
for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, a) { leave } }
-/
#guard_msgs in
solidity_import leaveRejectUnboundedLeaveLoopC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract UnboundedLeaveLoopC
  function run(uint256)

/--
error: YulLeaveRejections.sol:60:17: YulExpressionStatement: [solidity-import:unsupported] unsupported Yul expression statement invalid (unsupported statement InlineAssembly)
closure: DeadUnsupportedAfterLeaveC.run
invalid()
-/
#guard_msgs in
solidity_import leaveRejectDeadUnsupportedAfterLeaveC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract DeadUnsupportedAfterLeaveC
  function run(uint256)

/--
error: YulLeaveRejections.sol:71:32: YulFunctionCall: [solidity-import:unsupported] a Yul for loop condition must be a call-free expression: it is evaluated before every iteration
closure: FnCallInForCondC.run
lt(i, step(x))
-/
#guard_msgs in
solidity_import leaveRejectFnCallInForCondC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FnCallInForCondC
  function run(uint256)

/--
error: YulLeaveRejections.sol:83:18: YulFunctionCall: [solidity-import:unsupported] Yul operands left of an external call must not need hoisting; assign the call to a variable first
closure: StatefulSiblingBuiltinC.run
add(bump(), bump())
-/
#guard_msgs in
solidity_import leaveRejectStatefulSiblingBuiltinC from "Contracts/SolidityImportSmoke"
  entry "YulLeaveRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract StatefulSiblingBuiltinC
  function run(uint256)

private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

--
-- The fixed-trip theorems below unroll the imported model, which needs a deeper recursion budget
-- than the default (heartbeats are untouched).
set_option maxRecDepth 8000

/-- A `leave` from the nested block: `7` (`+ 3` in the caller) for `x = 0`. -/
theorem fixedTripLeave_zero (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle fixedIr.model (fnOf fixedIr.model "leaveInNestedBlock")
      { sender := sender, functionSelector := selector, args := [0] } world).returnWords
      = [10] := by
  have h1 : ("leaveInNestedBlock" == "leaveInNestedBlock") = true := by decide
  simp only [fnOf, fixedIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;> decide

/-- The same nested block for every word that does not leave: `7 + 1 + 100 + 3 = 111`. -/
theorem fixedTripLeave_fallthrough (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) (hx1 : 1 ≤ x) :
    (Denote.denoteFunction oracle fixedIr.model (fnOf fixedIr.model "leaveInNestedBlock")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [111] := by
  have hmod : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have e0 : ¬ (x = 0) := by omega
  have h1 : ("leaveInNestedBlock" == "leaveInNestedBlock") = true := by decide
  simp only [fnOf, fixedIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map, hmod, e0] <;> decide

/-- A `leave` from the first loop iteration: `0`, with the `post` block and the post-loop `+ 100`
skipped. -/
theorem loopTripLeave_first (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle loopIr.model (fnOf loopIr.model "leaveFromLoop")
      { sender := sender, functionSelector := selector, args := [0] } world).returnWords
      = [0] := by
  have h1 : ("leaveFromLoop" == "leaveFromLoop") = true := by decide
  simp only [fnOf, loopIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;> decide

/-- A `leave` from the second iteration: `1 + 10 + 0 = 11`, with the rest of the body, the `post`
block, the re-test and the post-loop `+ 100` skipped. -/
theorem loopTripLeave_second (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle loopIr.model (fnOf loopIr.model "leaveFromLoop")
      { sender := sender, functionSelector := selector, args := [1] } world).returnWords
      = [11] := by
  have h1 : ("leaveFromLoop" == "leaveFromLoop") = true := by decide
  simp only [fnOf, loopIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;> decide

/-- No `leave` fires for `2 ≤ x < 2^256`: both iterations run their body and `post` block and the
post-loop `+ 100` runs too, for `1 + 10 + 1 + 10 + 100 = 122`. -/
theorem loopTripLeave_fallthrough (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) (hx2 : 2 ≤ x) :
    (Denote.denoteFunction oracle loopIr.model (fnOf loopIr.model "leaveFromLoop")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [122] := by
  have hmod : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have e0 : ¬ (0 = x) := by omega
  have e1 : ¬ (1 = x) := by omega
  have h1 : ("leaveFromLoop" == "leaveFromLoop") = true := by decide
  simp only [fnOf, loopIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map, hmod, e0, e1] <;> decide

end SolidityImportSmoke.YulLeaveChecks
