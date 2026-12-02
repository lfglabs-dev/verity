import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Yul `continue` (`YulContinueOneSlot.sol`, `YulContinueRejections.sol`).

A Yul `for init cond post body` runs `init` once, then tests `cond`, runs `body`, runs `post` and
tests `cond` again. `continue` ends the current iteration of the innermost enclosing loop: it skips
the rest of that body, the loop's `post` block still runs, and the condition is tested again. The
importer lowers it with the loop's exit flag: `0` keeps the iteration running, a `continue` sets it
to `1` and a `break` to `2`, the statements after one that may jump (fenced in whatever block or
`switch` arm they sit in) run only while it is still `0`, and the loop's `post`/guard are fenced so
that a `continue` still runs them while a `break` skips both. A `continue` therefore never becomes
a `break`, never becomes a no-op, and never touches an enclosing loop's flag.

Expected values are solc 0.8.34 on Anvil (osaka, 466 optimizer runs), the same for both
pipelines; `stored` is the only state variable.
-/
namespace SolidityImportSmoke.YulContinueChecks
open Compiler.CompilationModel

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulContinueOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueOneSlot
  function skipAt(uint256,uint256)
  function skipAfterStore(uint256,uint256)
  function postRunsAfterContinue(uint256,uint256)
  function postOnFirstIteration(uint256)
  function nestedInnerContinue(uint256,uint256,uint256)
  function nestedOuterAndInner(uint256,uint256,uint256,uint256)
  function continueAndBreak(uint256,uint256,uint256)
  function breakBeforeContinue(uint256,uint256,uint256)
  function inSwitch(uint256)
  function inNestedIf(uint256,uint256,uint256)
  function continueWithLetAfter(uint256,uint256)
  function bodyStepBeforeContinue(uint256)
  function cleanBeforeContinue(uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulContinueOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueOneSlot
  function skipAt(uint256,uint256)
  function skipAfterStore(uint256,uint256)
  function postRunsAfterContinue(uint256,uint256)
  function postOnFirstIteration(uint256)
  function nestedInnerContinue(uint256,uint256,uint256)
  function nestedOuterAndInner(uint256,uint256,uint256,uint256)
  function continueAndBreak(uint256,uint256,uint256)
  function breakBeforeContinue(uint256,uint256,uint256)
  function inSwitch(uint256)
  function inNestedIf(uint256,uint256,uint256)
  function continueWithLetAfter(uint256,uint256)
  function bodyStepBeforeContinue(uint256)
  function cleanBeforeContinue(uint256)

solidity_import fixedLegacy from "Contracts/SolidityImportSmoke" entry "YulContinueFixedTrip.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueFixedTrip
  function fixedTripContinue(uint256)

solidity_import fixedIr from "Contracts/SolidityImportSmoke" entry "YulContinueFixedTrip.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueFixedTrip
  function fixedTripContinue(uint256)

solidity_import nestedLegacy from "Contracts/SolidityImportSmoke" entry "YulContinueNestedTrip.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueNestedTrip
  function fixedTripNested(uint256)
  function fixedTripNestedOnce(uint256)

solidity_import nestedIr from "Contracts/SolidityImportSmoke" entry "YulContinueNestedTrip.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulContinueNestedTrip
  function fixedTripNested(uint256)
  function fixedTripNestedOnce(uint256)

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

/-- Both pipelines of the fixed-trip fixture, whose results the theorems below cover. -/
private def bothFixed (check : CompilationModel → Bool) : Bool :=
  [fixedLegacy.model, fixedIr.model].all check

/-- Both pipelines of the nested fixed-trip fixture. -/
private def bothNested (check : CompilationModel → Bool) : Bool :=
  [nestedLegacy.model, nestedIr.model].all check

/-- `continue` skips the rest of the iteration and later iterations still run. -/
private def skipAtOk (m : CompilationModel) : Bool :=
  returns m "skipAt" [5, 2] 8 && returns m "skipAt" [5, 9] 10 &&
  returns m "skipAt" [5, 0] 10 && returns m "skipAt" [3, 2] 1 && returns m "skipAt" [0, 0] 0

/-- A state update before the `continue` holds, the one after it is skipped, and later iterations
run: `1` for every iteration plus `100` for each one that did not continue. -/
private def skipAfterStoreOk (m : CompilationModel) : Bool :=
  returns m "skipAfterStore" [5, 2] 405 && returns m "skipAfterStore" [4, 4] 404 &&
  returns m "skipAfterStore" [1, 0] 1 && returns m "skipAfterStore" [0, 0] 0

/-- The post block runs after a `continue`: `10` per iteration including the continuing one, `100`
only on the iterations that fell through. -/
private def postRunsAfterContinueOk (m : CompilationModel) : Bool :=
  returns m "postRunsAfterContinue" [5, 2] 450 && returns m "postRunsAfterContinue" [3, 0] 230 &&
  returns m "postRunsAfterContinue" [1, 0] 10 && returns m "postRunsAfterContinue" [5, 5] 550 &&
  returns m "postRunsAfterContinue" [0, 0] 0

/-- A `continue` on the first iteration still runs that iteration's post block, and the loop's
condition is tested again afterwards. -/
private def postOnFirstIterationOk (m : CompilationModel) : Bool :=
  returns m "postOnFirstIteration" [4] 340 && returns m "postOnFirstIteration" [0] 0

/-- A `continue` in the inner loop leaves only that loop: the inner tail is skipped there while the
outer tail runs on every outer iteration. -/
private def nestedInnerContinueOk (m : CompilationModel) : Bool :=
  returns m "nestedInnerContinue" [2, 5, 2] 208 && returns m "nestedInnerContinue" [1, 3, 1] 102 &&
  returns m "nestedInnerContinue" [0, 3, 1] 0

/-- An independent `continue` in both loops: the inner flag does not clobber the outer one, so an
outer `continue` skips the inner loop and the outer tail while the outer post still runs. -/
private def nestedOuterAndInnerOk (m : CompilationModel) : Bool :=
  returns m "nestedOuterAndInner" [3, 3, 1, 1] 234 &&
  returns m "nestedOuterAndInner" [2, 3, 0, 2] 122 &&
  returns m "nestedOuterAndInner" [3, 3, 5, 1] 336

/-- `continue` before `break` in one loop: `continue` skips a later `break` without leaving the
loop, and a taken `break` still skips the post block. -/
private def continueAndBreakOk (m : CompilationModel) : Bool :=
  returns m "continueAndBreak" [5, 2, 3] 230 && returns m "continueAndBreak" [5, 3, 2] 220 &&
  returns m "continueAndBreak" [5, 5, 9] 550 && returns m "continueAndBreak" [5, 5, 3] 330 &&
  returns m "continueAndBreak" [0, 0, 0] 0 && returns m "continueAndBreak" [3, 1, 1] 230

/-- `break` before `continue`: a taken `break` skips the later `continue` and the post block. -/
private def breakBeforeContinueOk (m : CompilationModel) : Bool :=
  returns m "breakBeforeContinue" [5, 1, 2] 120 &&
  returns m "breakBeforeContinue" [5, 2, 1] 110 &&
  returns m "breakBeforeContinue" [4, 9, 9] 440 &&
  returns m "breakBeforeContinue" [3, 1, 1] 110

/-- A `continue` inside a `switch` arm skips the statements after the switch as well. -/
private def inSwitchOk (m : CompilationModel) : Bool :=
  returns m "inSwitch" [4] 242 && returns m "inSwitch" [1] 10 && returns m "inSwitch" [0] 0

/-- A `continue` under two `if`s skips the rest of the body, including the statements after the
outer `if`, and still runs the post block. -/
private def inNestedIfOk (m : CompilationModel) : Bool :=
  returns m "inNestedIf" [3, 2, 1] 231 && returns m "inNestedIf" [3, 2, 5] 332 &&
  returns m "inNestedIf" [0, 0, 0] 0

/-- A `let` written after `if ... { continue }` stays scoped to the continuation fence and is
usable by the statements after it on every path that reaches them. -/
private def continueWithLetAfterOk (m : CompilationModel) : Bool :=
  returns m "continueWithLetAfter" [4, 1] 10 && returns m "continueWithLetAfter" [5, 9] 20 &&
  returns m "continueWithLetAfter" [3, 0] 6

/-- A counter step in the body *before* the `continue` runs on every iteration, so the loop still
terminates: the positive control for the refusal in `YulContinueRejections.sol`. -/
private def bodyStepBeforeContinueOk (m : CompilationModel) : Bool :=
  returns m "bodyStepBeforeContinue" [3] 4 && returns m "bodyStepBeforeContinue" [9] 5 &&
  returns m "bodyStepBeforeContinue" [1] 4

/-- The argument is the skip index of a two-iteration loop, so the result is piecewise: skipping
the first iteration gives `22`, the second `21`, and an out-of-range index falls through for `23`
(the post block still adds `10` on both). All three cases are proved as theorems over the import
below, so the result is known for every word; these anchored values, `x = 2` and `x = 2^256 - 1`
included, are the independent check against the compiled bytecode. A lowering that skipped the post
block, or that treated `continue` as `break`, changes one of the three. -/
private def fixedTripContinueOk (m : CompilationModel) : Bool :=
  returns m "fixedTripContinue" [0] 22 && returns m "fixedTripContinue" [1] 21 &&
  returns m "fixedTripContinue" [2] 23 && returns m "fixedTripContinue" [2 ^ 256 - 1] 23

/-- The same skip index in an inner loop: skipping the first inner iteration leaves the second one
observable (`204`), skipping the second gives `202`, and an out-of-range index falls through for
`206`; the outer tail runs on both iterations of its two in every case. The single-outer-iteration
form of the same loop carries the theorems (`102` / `101` / `103`). -/
private def fixedTripNestedOk (m : CompilationModel) : Bool :=
  returns m "fixedTripNested" [0] 204 && returns m "fixedTripNested" [1] 202 &&
  returns m "fixedTripNested" [2] 206 && returns m "fixedTripNested" [2 ^ 256 - 1] 206

/-- The same inner-loop skip in a single outer iteration: the first inner skip leaves the second
inner iteration observable (`102`), the second gives `101`, and an out-of-range index falls through
for `103`. -/
private def fixedTripNestedOnceOk (m : CompilationModel) : Bool :=
  returns m "fixedTripNestedOnce" [0] 102 && returns m "fixedTripNestedOnce" [1] 101 &&
  returns m "fixedTripNestedOnce" [2] 103 && returns m "fixedTripNestedOnce" [2 ^ 256 - 1] 103

/-- The zero slot is restored before the `continue`, so every path out of the block is clean: the
positive control for the dirty-slot refusals. -/
private def cleanBeforeContinueOk (m : CompilationModel) : Bool :=
  returns m "cleanBeforeContinue" [5] 4 && returns m "cleanBeforeContinue" [1] 1 &&
  returns m "cleanBeforeContinue" [0] 0

/-- The first `forEachWhile` in a statement list, however deeply nested, with its guard and body. -/
private partial def firstLoop : List Stmt → Option (Expr × List Stmt)
  | [] => none
  | .forEachWhile _ _ guard body :: _ => some (guard, body)
  | .ite _ yes no :: rest => firstLoop yes <|> firstLoop no <|> firstLoop rest
  | .unsafeBlock _ body :: rest => firstLoop body <|> firstLoop rest
  | _ :: rest => firstLoop rest

/-- The first loop of a function's body. -/
private def loopOf (m : CompilationModel) (name : String) : Option (Expr × List Stmt) :=
  (m.functions.find? (·.name == name)).bind fun f => firstLoop f.body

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

/-- The guard is the loop's exit flag alone. -/
private def flagGuard (guard : Expr) : Bool :=
  match guard with
  | .eq (.localVar _) (.literal 0) => true
  | _ => false

/-- The `continue`-only lowering keeps the source condition as the guard and starts the flag at `0`
inside every iteration, so the post block is the unfenced tail of the body and runs after a
`continue`. A lowering that cached the condition in a flag before the loop, or that fenced the post
block on `flag == 0`, fails this. -/
private def continueOnlyShape (m : CompilationModel) (name : String) : Bool :=
  match loopOf m name with
  | some (guard, .letVar _ (.literal 0) :: rest) =>
      !flagGuard guard &&
      (match rest.getLast? with
       | some (.assignVar _ _) => true
       | _ => false)
  | _ => false

/-- A loop that may also `break` caches the condition in the flag before the loop, guards on the
flag, and fences the post block on `flag < 2`, so a `continue` (`1`) still runs it while a `break`
(`2`) does not. -/
private def mixedShape (m : CompilationModel) (name : String) : Bool :=
  match loopWithPre m name with
  | some (some (.letVar _ _), guard, body) =>
      flagGuard guard &&
      (match body.getLast? with
       | some (.ite (.lt (.localVar _) (.literal 2)) _ _) => true
       | _ => false)
  | _ => false

#guard everywhere skipAtOk
#guard everywhere skipAfterStoreOk
#guard everywhere postRunsAfterContinueOk
#guard everywhere postOnFirstIterationOk
#guard everywhere nestedInnerContinueOk
#guard everywhere nestedOuterAndInnerOk
#guard everywhere continueAndBreakOk
#guard everywhere breakBeforeContinueOk
#guard everywhere inSwitchOk
#guard everywhere inNestedIfOk
#guard everywhere continueWithLetAfterOk
#guard everywhere bodyStepBeforeContinueOk
#guard everywhere cleanBeforeContinueOk
#guard bothFixed fixedTripContinueOk
#guard bothNested fixedTripNestedOk
#guard bothNested fixedTripNestedOnceOk
#guard everywhere (continueOnlyShape · "postRunsAfterContinue")
#guard everywhere (continueOnlyShape · "skipAt")
#guard everywhere (mixedShape · "continueAndBreak")
#guard everywhere (mixedShape · "breakBeforeContinue")


-- Rejections. A loop that may `continue` fences off everything after the jump, so a block that
-- restores the zero slot or the free-memory pointer only after a `continue` never restores it
-- on the continuing path and is refused. `cleanBeforeContinue` above restores first and
-- imports, which is the positive control. A counter moved after the `continue` never runs on
-- a continuing iteration, so it does not bound the loop.

--
-- A counter step written after the `continue` never runs on a continuing iteration, so it cannot
-- bound the loop: the loop has no counter and is refused at the loop node.
/--
error: YulContinueRejections.sol:14:20: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: ContinueSkipsBodyStepC.run
for { let i := 0 } lt(i, 4) { } { if eq(i, 2) { continue } i := add(i, 1) r := add(r, i) }
-/
#guard_msgs in
solidity_import continueRejectContinueSkipsBodyStepC from "Contracts/SolidityImportSmoke"
  entry "YulContinueRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ContinueSkipsBodyStepC
  function run(uint256)

--
-- The zero slot is written before the `continue` and restored after it, so the restore is skipped
-- on the continuing path and the block stays dirty.
/--
error: YulContinueRejections.sol:22:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the zero slot at 0x60 to zero before it ends
closure: ZeroSlotContinueC.run
assembly { for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x60, i) if eq(i, 2) { continue } mstore(0x60, 0) } }
-/
#guard_msgs in
solidity_import continueRejectZeroSlotContinueC from "Contracts/SolidityImportSmoke"
  entry "YulContinueRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ZeroSlotContinueC
  function run(uint256)

--
-- The free-memory pointer is written before the `continue` and restored after it.
/--
error: YulContinueRejections.sol:30:9: InlineAssembly: [solidity-import:unsupported] inline assembly must restore the free-memory pointer at 0x40 before it ends
closure: FreePointerContinueC.run
assembly { let p := mload(0x40) for { let i := 0 } lt(i, 4) { i := add(i, 1) } { mstore(0x40, 0x80) if eq(i, 2) { contin
-/
#guard_msgs in
solidity_import continueRejectFreePointerContinueC from "Contracts/SolidityImportSmoke"
  entry "YulContinueRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract FreePointerContinueC
  function run(uint256)

--
-- A `continue` does not make an unbounded loop boundable: the counter still has no exit value.
/--
error: YulContinueRejections.sol:38:20: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: UnboundedContinueLoopC.run
for { let i := 0 } 1 { i := add(i, 1) } { if eq(i, x) { continue } r := add(r, 1) }
-/
#guard_msgs in
solidity_import continueRejectUnboundedContinueLoopC from "Contracts/SolidityImportSmoke"
  entry "YulContinueRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract UnboundedContinueLoopC
  function run(uint256)

--
-- A `mstore` inside the `if` before the `continue` is not written on every path, so the later
-- `revert(0x1c, 4)` over that range is refused.
/--
error: YulContinueRejections.sol:46:116: YulFunctionCall: [solidity-import:unsupported] Yul revert with revert data is supported only for a literal range below 0x40 that this Yul block wrote on every path
closure: ScratchWriteBeforeContinueC.run
revert(0x1c, 4)
-/
#guard_msgs in
solidity_import continueRejectScratchWriteBeforeContinueC from "Contracts/SolidityImportSmoke"
  entry "YulContinueRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ScratchWriteBeforeContinueC
  function run(uint256)


private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

--
-- The fixed-trip theorems below unroll the imported model, which needs a deeper recursion budget
-- than the default (heartbeats are untouched).
set_option maxRecDepth 8000

/-- Skipping the loop's first iteration: its `1 + 0` body is skipped while the post block still
adds `10`, so the imported model returns `22`. -/
theorem fixedTripContinue_skipFirst (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle fixedIr.model (fnOf fixedIr.model "fixedTripContinue")
      { sender := sender, functionSelector := selector, args := [0] } world).returnWords
      = [22] := by
  have h1 : ("fixedTripContinue" == "fixedTripContinue") = true := by decide
  simp only [fnOf, fixedIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;>
    first | decide | omega

/-- Skipping the loop's second iteration skips its `1 + 1` body only, so the imported model
returns `21`. -/
theorem fixedTripContinue_skipLast (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle fixedIr.model (fnOf fixedIr.model "fixedTripContinue")
      { sender := sender, functionSelector := selector, args := [1] } world).returnWords
      = [21] := by
  have h1 : ("fixedTripContinue" == "fixedTripContinue") = true := by decide
  simp only [fnOf, fixedIr.model, List.find?, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;>
    first | decide | omega

/-- Every skip index at or above the trip count falls through both iterations: `23` for all
`2 ≤ x < 2^256`. The two guards are Nat equalities on the imported model, so `¬ (0 = x)` and
`¬ (1 = x)` from `2 ≤ x` resolve them before the arithmetic is decided. -/
theorem fixedTripContinue_skipNone (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) (hx2 : 2 ≤ x) :
    (Denote.denoteFunction oracle fixedIr.model (fnOf fixedIr.model "fixedTripContinue")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [23] := by
  have e0 : ¬ (0 = x) := by omega
  have e1 : ¬ (1 = x) := by omega
  have h1 : ("fixedTripContinue" == "fixedTripContinue") = true := by decide
  simp only [fnOf, fixedIr.model, List.find?, h1, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hx,
    e0, e1]
  first | decide | omega

/-- A `continue` on the *first* inner iteration leaves the second one observable: the inner body
skips its `1 + 0` and still adds `1 + 1`, so the imported model returns `102`. -/
theorem fixedTripNestedOnce_skipFirst (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle nestedIr.model (fnOf nestedIr.model "fixedTripNestedOnce")
      { sender := sender, functionSelector := selector, args := [0] } world).returnWords
      = [102] := by
  have h1 : ("fixedTripNestedOnce" == "fixedTripNestedOnce") = true := by decide
  have f0 : ("fixedTripNested" == "fixedTripNestedOnce") = false := by decide

  simp only [fnOf, nestedIr.model, List.find?, f0, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;>
    first | decide | omega

/-- A `continue` on the second inner iteration skips its `1 + 1` body instead, for `101`. -/
theorem fixedTripNestedOnce_skipLast (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector : Nat) :
    (Denote.denoteFunction oracle nestedIr.model (fnOf nestedIr.model "fixedTripNestedOnce")
      { sender := sender, functionSelector := selector, args := [1] } world).returnWords
      = [101] := by
  have h1 : ("fixedTripNestedOnce" == "fixedTripNestedOnce") = true := by decide
  have f0 : ("fixedTripNested" == "fixedTripNestedOnce") = false := by decide

  simp only [fnOf, nestedIr.model, List.find?, f0, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map] <;>
    first | decide | omega

/-- The same for the inner loop: an out-of-range index falls through both inner iterations for
`103`, for all `2 ≤ x < 2^256`, and the outer loop still runs. -/
theorem fixedTripNestedOnce_skipNone (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) (hx2 : 2 ≤ x) :
    (Denote.denoteFunction oracle nestedIr.model (fnOf nestedIr.model "fixedTripNestedOnce")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [103] := by
  have e0 : ¬ (0 = x) := by omega
  have e1 : ¬ (1 = x) := by omega
  have f0 : ("fixedTripNested" == "fixedTripNestedOnce") = false := by decide
  have h1 : ("fixedTripNestedOnce" == "fixedTripNestedOnce") = true := by decide
  simp only [fnOf, nestedIr.model, List.find?, f0, h1, Denote.denoteFunction, Option.getD,
    Denote.bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    FunctionSpec.bindingParams, DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hx,
    e0, e1]
  first | decide | omega

end SolidityImportSmoke.YulContinueChecks
