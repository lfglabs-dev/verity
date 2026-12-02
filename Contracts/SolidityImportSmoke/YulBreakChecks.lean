import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Yul `break` (`YulBreakOneSlot.sol`, `YulBreakRejections.sol`).

A Yul `for init cond post body` runs `init` once, then tests `cond`, runs `body`, runs `post` and
tests `cond` again. `break` leaves the innermost enclosing loop: it skips the rest of that
iteration, the loop's `post` block and every later iteration, and execution continues with the
statement after the loop. The importer lowers it with the loop's exit flag: the flag starts `0`,
a `break` sets it to `2`, the statements after one that may `break` (fenced in whatever block or
`switch` arm they sit in) run only while it is still `0`, the `post` block is fenced the same
way, and the loop guard retests it so no iteration starts after a break. A break therefore never
becomes a function return and never becomes a no-op.

Expected values are solc 0.8.34 on Anvil (osaka, 466 optimizer runs), the same for both
pipelines; `stored` is the only state variable.
-/
namespace SolidityImportSmoke.YulBreakChecks
open Compiler.CompilationModel

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulBreakOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulBreakOneSlot
  function stopAt(uint256,uint256)
  function stopAfterStore(uint256,uint256)
  function postSkipped(uint256)
  function nestedInner(uint256,uint256,uint256)
  function nestedOuter(uint256,uint256,uint256)
  function inSwitch(uint256)
  function inNestedIf(uint256,uint256)
  function firstIteration(uint256,uint256)
  function neverTaken(uint256)
  function twoLoops(uint256)
  function cleanBeforeBreak(uint256)
  function condAfterBreak(uint256)
  function readsPerTest(uint256)
  function readsStopAtBreak(uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulBreakOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulBreakOneSlot
  function stopAt(uint256,uint256)
  function stopAfterStore(uint256,uint256)
  function postSkipped(uint256)
  function nestedInner(uint256,uint256,uint256)
  function nestedOuter(uint256,uint256,uint256)
  function inSwitch(uint256)
  function inNestedIf(uint256,uint256)
  function firstIteration(uint256,uint256)
  function neverTaken(uint256)
  function twoLoops(uint256)
  function cleanBeforeBreak(uint256)
  function condAfterBreak(uint256)
  function readsPerTest(uint256)
  function readsStopAtBreak(uint256)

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

/-- `break` stops the iterations after it and keeps the ones before it. -/
private def stopAtOk (m : CompilationModel) : Bool :=
  returns m "stopAt" [5, 2] 1 && returns m "stopAt" [5, 9] 10 && returns m "stopAt" [5, 0] 0 &&
  returns m "stopAt" [3, 0] 0 && returns m "stopAt" [0, 0] 0

/-- A state update before the break holds, the statement after it does not run, and no later
iteration starts: `1` for the breaking iteration plus `100` for each iteration before it. -/
private def stopAfterStoreOk (m : CompilationModel) : Bool :=
  returns m "stopAfterStore" [5, 2] 203 && returns m "stopAfterStore" [1, 0] 1 &&
  returns m "stopAfterStore" [4, 3] 304 && returns m "stopAfterStore" [0, 0] 0

/-- The post block does not run after a break: the body breaks on the second iteration, so only
the first one adds its `10`. -/
private def postSkippedOk (m : CompilationModel) : Bool :=
  returns m "postSkipped" [5] 12 && returns m "postSkipped" [1] 11 && returns m "postSkipped" [0] 0

/-- A break in the inner loop leaves only that loop: the outer loop adds `100` after every
iteration and runs all of them. -/
private def nestedInnerOk (m : CompilationModel) : Bool :=
  returns m "nestedInner" [2, 5, 2] 204 && returns m "nestedInner" [1, 3, 1] 101 &&
  returns m "nestedInner" [0, 3, 1] 0

/-- A break in the outer loop leaves both loops from inside the inner body. -/
private def nestedOuterOk (m : CompilationModel) : Bool :=
  returns m "nestedOuter" [3, 4, 1] 104 && returns m "nestedOuter" [2, 3, 0] 0 &&
  returns m "nestedOuter" [2, 3, 5] 206

/-- A break inside a `switch` arm skips the statements after the switch as well. -/
private def inSwitchOk (m : CompilationModel) : Bool :=
  returns m "inSwitch" [4] 22 && returns m "inSwitch" [2] 22 && returns m "inSwitch" [0] 0

/-- A break under two `if`s skips the rest of the body, including the statement after the outer
`if`. -/
private def inNestedIfOk (m : CompilationModel) : Bool :=
  returns m "inNestedIf" [5, 2] 22 && returns m "inNestedIf" [5, 9] 55 &&
  returns m "inNestedIf" [0, 0] 0

/-- A break on the first iteration and a loop that runs zero times. -/
private def firstIterationOk (m : CompilationModel) : Bool :=
  returns m "firstIteration" [5, 0] 1 && returns m "firstIteration" [5, 1] 505 &&
  returns m "firstIteration" [0, 0] 0

/-- A break the loop never reaches leaves the loop to its own condition. -/
private def neverTakenOk (m : CompilationModel) : Bool :=
  returns m "neverTaken" [5] 10 && returns m "neverTaken" [0] 0

/-- The break flag belongs to its loop, so the loop after it runs to completion. -/
private def twoLoopsOk (m : CompilationModel) : Bool :=
  returns m "twoLoops" [5] 22 && returns m "twoLoops" [1] 21 && returns m "twoLoops" [0] 20

/-- The guard and body of the first `forEachWhile` in a function's body, however deeply nested. -/
private partial def firstLoop : List Stmt → Option (Expr × List Stmt)
  | [] => none
  | .forEachWhile _ _ guard body :: _ => some (guard, body)
  | .ite _ yes no :: rest => firstLoop yes <|> firstLoop no <|> firstLoop rest
  | .unsafeBlock _ body :: rest => firstLoop body <|> firstLoop rest
  | _ :: rest => firstLoop rest

/-- The loop, and the statement immediately before it, when the loop is a top-level statement of
the function body. -/
private def loopWithPre (m : CompilationModel) (name : String) :
    Option (Option Stmt × Expr × List Stmt) :=
  let rec find : List Stmt → Option (Option Stmt × Expr × List Stmt)
    | [] => none
    | [.forEachWhile _ _ guard body] => some (none, guard, body)
    | s :: (.forEachWhile _ _ guard body :: _) => some (some s, guard, body)
    | _ :: rest => find rest
  (m.functions.find? (·.name == name)).bind fun f => find f.body

private def shows (e : Expr) (needle : String) : Bool :=
  ((repr e).pretty 4000).contains needle

/-- The guard is the exit flag alone, with no storage read left in it. -/
private def flagGuard (guard : Expr) : Bool :=
  match guard with
  | .eq (.localVar _) (.literal 0) => true
  | _ => false

/-- A zero-slot restore *before* the break keeps every path out of the block clean, so the block
imports: the fixture is the positive control for the refusals in `YulBreakRejections.sol`. -/
private def cleanBeforeBreakOk (m : CompilationModel) : Bool :=
  returns m "cleanBeforeBreak" [5] 1 && returns m "cleanBeforeBreak" [1] 1 &&
  returns m "cleanBeforeBreak" [0] 0

/-- The source condition is tested exactly where Yul tests it: once after `init` (the `letVar` that
precedes the loop) and once after every normal `post` (an assignment at the end of the flag-fenced
tail), never in the guard and never on a path a `break` took. `and(cond, flag)` in the guard fails
this: it re-reads the condition after a `break`. Testing the condition only inside the iteration
fails it too: the test after `init` and the one after the last `post` are dropped. -/
private def testsWhereYulTests (m : CompilationModel) (name : String) : Bool :=
  match loopWithPre m name with
  | some (some (.letVar _ initTest), guard, body) =>
      flagGuard guard && !shows guard "storageArrayElement" &&
      shows initTest "storageArrayElement" &&
      (match body.reverse with
       | .ite fenceGuard thenBranch _ :: _ =>
           flagGuard fenceGuard &&
           (match thenBranch.reverse with
            | .assignVar _ postTest :: _ => shows postTest "storageArrayElement"
            | _ => false)
       | _ => false)
  | _ => false

/-- The `i == 1` break is reachable (`iszero(iszero(sload(0)))` keeps the read truthy) and the
values match solc. -/
private def condAfterBreakOk (m : CompilationModel) : Bool :=
  returns m "condAfterBreak" [5] 1 && returns m "condAfterBreak" [3] 1 &&
  returns m "condAfterBreak" [0] 0

/-- The three paths of a break-capable loop, on a condition that reads a different slot each test:
no iteration, a complete run bounded by the reads, and a run that breaks. -/
private def readsPerTestOk (m : CompilationModel) : Bool :=
  returns m "readsPerTest" [0] 0 && returns m "readsPerTest" [2] 2 &&
  returns m "readsPerTest" [5] 3

private def readsStopAtBreakOk (m : CompilationModel) : Bool :=
  returns m "readsStopAtBreak" [2] 1 && returns m "readsStopAtBreak" [0] 0

#guard everywhere stopAtOk
#guard everywhere stopAfterStoreOk
#guard everywhere postSkippedOk
#guard everywhere nestedInnerOk
#guard everywhere nestedOuterOk
#guard everywhere inSwitchOk
#guard everywhere inNestedIfOk
#guard everywhere firstIterationOk
#guard everywhere neverTakenOk
#guard everywhere twoLoopsOk
#guard everywhere cleanBeforeBreakOk
#guard everywhere condAfterBreakOk
#guard everywhere (testsWhereYulTests · "condAfterBreak")
#guard everywhere (testsWhereYulTests · "readsPerTest")
#guard everywhere readsPerTestOk
#guard everywhere readsStopAtBreakOk

-- Rejections. A loop that may `break` fences off everything after the jump, so a block that
-- restores the zero slot or the free-memory pointer only after a `break` never restores it on the
-- breaking path: the block stays dirty and is refused. `cleanBeforeBreak` above restores first and
-- imports, which is the positive control. A loop with no provable counter is refused even when it
-- can `break`.

--
-- The zero slot is written before the break and restored after it, so the restore is skipped when
-- the loop breaks.
/--
error: YulBreakRejections.sol:13:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the zero slot at 0x60 to zero before it ends
closure: ZeroSlotBreakC.run
assembly { for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x60, i) if eq(i, 2) { break } mstore(0x60, 0) } }
-/
#guard_msgs in
solidity_import zeroSlotBreak from "Contracts/SolidityImportSmoke" entry "YulBreakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ZeroSlotBreakC
  function run(uint256)

--
-- The free-memory pointer is written before the break and restored after it.
/--
error: YulBreakRejections.sol:21:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: FreePointerBreakC.run
assembly { let p := mload(0x40) for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x40, 0x80) if eq(i, 2) { break 
-/
#guard_msgs in
solidity_import freePointerBreak from "Contracts/SolidityImportSmoke"
  entry "YulBreakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FreePointerBreakC
  function run(uint256)

--
-- A `break` does not make an unbounded loop boundable: the counter still has no exit value.
/--
error: YulBreakRejections.sol:29:20: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: UnboundedBreakLoopC.run
for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, x) { break } r := add(r, 1) }
-/
#guard_msgs in
solidity_import unboundedBreakLoop from "Contracts/SolidityImportSmoke"
  entry "YulBreakRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract UnboundedBreakLoopC
  function run(uint256)

end SolidityImportSmoke.YulBreakChecks
