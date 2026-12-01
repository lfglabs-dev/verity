import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Bounded Yul `for` loops (`YulForLoopOneSlot.sol`, `YulForLoopTwoSlots.sol`,
`YulForLoopRejections.sol`).

A Yul `for init cond post body` runs `init` once, then tests `cond`, runs `body`, runs `post` and
tests `cond` again. The importer lowers it onto `Stmt.forEachWhile`, the model's only loop whose
guard is re-evaluated: `init` becomes the statements before the loop, `cond` the guard, and the
body is `body` followed by `post`, so the body runs before the post block and the count is only
ever an upper bound. The count is derived from the loop's own counter — a shrinking step
(`shr`, `shl`, `div`, clearing the lowest bit) bounded by 256 iterations, or an `add`/`sub` step
toward a bound the condition implies. A loop whose counter cannot be proved to reach the exit
value is refused at the loop, never given a fuel constant.

Expected values are solc 0.8.34 on Anvil (osaka, 466 optimizer runs): the two contracts differ
only by one unrelated state variable and one unused function, and the same bodies must import
under both the via-IR and the legacy pipeline.
-/
namespace SolidityImportSmoke.YulForLoopChecks
open Compiler.CompilationModel

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "YulForLoopOneSlot.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopOneSlot
  function counted(uint256)
  function fromStart(uint256,uint256)
  function strided(uint256)
  function downward(uint256)
  function downTo(uint256)
  function shrink(uint256)
  function shrinkPre(uint256)
  function shiftTwo(uint256)
  function divTen(uint256)
  function clearBits(uint256)
  function grow(uint256)
  function capped(uint256,uint256,uint256)
  function zeroIterations(uint256)
  function constFalse(uint256)
  function outerLocal(uint256)
  function nested(uint256)
  function inSwitch(uint256)
  function revertInLoop(uint256)
  function storageLoop(uint256)
  function maxWord(uint256)
  function notZero(uint256)
  function downInclusive(uint256)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "YulForLoopTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := false, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopTwoSlots
  function counted(uint256)
  function fromStart(uint256,uint256)
  function strided(uint256)
  function downward(uint256)
  function downTo(uint256)
  function shrink(uint256)
  function shrinkPre(uint256)
  function shiftTwo(uint256)
  function divTen(uint256)
  function clearBits(uint256)
  function grow(uint256)
  function capped(uint256,uint256,uint256)
  function zeroIterations(uint256)
  function constFalse(uint256)
  function outerLocal(uint256)
  function nested(uint256)
  function inSwitch(uint256)
  function revertInLoop(uint256)
  function storageLoop(uint256)
  function maxWord(uint256)
  function notZero(uint256)
  function downInclusive(uint256)

solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "YulForLoopOneSlot.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopOneSlot
  function counted(uint256)
  function fromStart(uint256,uint256)
  function strided(uint256)
  function downward(uint256)
  function downTo(uint256)
  function shrink(uint256)
  function shrinkPre(uint256)
  function shiftTwo(uint256)
  function divTen(uint256)
  function clearBits(uint256)
  function grow(uint256)
  function capped(uint256,uint256,uint256)
  function zeroIterations(uint256)
  function constFalse(uint256)
  function outerLocal(uint256)
  function nested(uint256)
  function inSwitch(uint256)
  function revertInLoop(uint256)
  function storageLoop(uint256)
  function maxWord(uint256)
  function notZero(uint256)
  function downInclusive(uint256)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "YulForLoopTwoSlots.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract YulForLoopTwoSlots
  function counted(uint256)
  function fromStart(uint256,uint256)
  function strided(uint256)
  function downward(uint256)
  function downTo(uint256)
  function shrink(uint256)
  function shrinkPre(uint256)
  function shiftTwo(uint256)
  function divTen(uint256)
  function clearBits(uint256)
  function grow(uint256)
  function capped(uint256,uint256,uint256)
  function zeroIterations(uint256)
  function constFalse(uint256)
  function outerLocal(uint256)
  function nested(uint256)
  function inSwitch(uint256)
  function revertInLoop(uint256)
  function storageLoop(uint256)
  function maxWord(uint256)
  function notZero(uint256)
  function downInclusive(uint256)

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
  | some r => r.success && r.returnWords == [n]
  | none => false

private def reverts (model : CompilationModel) (name : String) (args : List Nat) : Bool :=
  match run model name args with
  | some r => !r.success && r.revertData == some []
  | none => false

/-- Every imported model: both contracts, both pipelines. -/
private def everywhere (check : CompilationModel → Bool) : Bool :=
  [oneLegacy.model, twoLegacy.model, oneIr.model, twoIr.model].all check

private def sameEverywhere (name : String) : Bool :=
  sameBody oneLegacy.model twoLegacy.model name && sameBody oneIr.model twoIr.model name

private def maxWord : Nat := 2 ^ 256 - 1

/-- The body reads the counter before the post block moves it: a swapped lowering would sum
`1 + … + n` instead of `0 + … + n - 1`. -/
private def countedOk (m : CompilationModel) : Bool :=
  returns m "counted" [0] 0 && returns m "counted" [1] 0 && returns m "counted" [5] 10

private def fromStartOk (m : CompilationModel) : Bool :=
  returns m "fromStart" [3, 7] 18 && returns m "fromStart" [7, 3] 0

/-- A stride in the body rather than the post block, over a literal bound. -/
private def stridedOk (m : CompilationModel) : Bool :=
  returns m "strided" [0] 9 && returns m "strided" [1] 12

private def downwardOk (m : CompilationModel) : Bool :=
  returns m "downward" [0] 0 && returns m "downward" [1] 1 && returns m "downward" [4] 10

private def downToOk (m : CompilationModel) : Bool :=
  returns m "downTo" [0] 0 && returns m "downTo" [4] 4 && returns m "downTo" [9] 21

/-- `shr(1, v)`: the count is the bit length, and the largest word needs all 256 iterations. -/
private def shrinkOk (m : CompilationModel) : Bool :=
  returns m "shrink" [0] 0 && returns m "shrink" [1] 1 && returns m "shrink" [5] 3 &&
  returns m "shrink" [maxWord] 256

/-- The initialization halves the counter once before the first test. -/
private def shrinkPreOk (m : CompilationModel) : Bool :=
  returns m "shrinkPre" [0] 0 && returns m "shrinkPre" [1] 0 && returns m "shrinkPre" [2] 1 &&
  returns m "shrinkPre" [5] 2 && returns m "shrinkPre" [maxWord] 255

private def shiftTwoOk (m : CompilationModel) : Bool :=
  returns m "shiftTwo" [0] 0 && returns m "shiftTwo" [1] 1 && returns m "shiftTwo" [7] 2

private def divTenOk (m : CompilationModel) : Bool :=
  returns m "divTen" [0] 0 && returns m "divTen" [1] 1 && returns m "divTen" [1000] 4

private def clearBitsOk (m : CompilationModel) : Bool :=
  returns m "clearBits" [0] 0 && returns m "clearBits" [5] 2 && returns m "clearBits" [maxWord] 256

/-- `shl(1, v)` moves the counter up until it is zero: `8` needs 253 shifts. -/
private def growOk (m : CompilationModel) : Bool :=
  returns m "grow" [0] 0 && returns m "grow" [8] 253 &&
  returns m "grow" [57896044618658097711785492504343953926634992332820282019728792003956564819968] 1

/-- The condition is a conjunction: the counter's own conjunct bounds the count, and the
accumulator's stops the loop first. -/
private def cappedOk (m : CompilationModel) : Bool :=
  returns m "capped" [0, 0, 10] 45 && returns m "capped" [0, 10, 10] 0 &&
  returns m "capped" [70, 0, 100] 0

/-- The initialization runs even when the condition is already false. -/
private def zeroIterationsOk (m : CompilationModel) : Bool :=
  returns m "zeroIterations" [0] 105 && returns m "zeroIterations" [7] 100

private def constFalseOk (m : CompilationModel) : Bool :=
  returns m "constFalse" [0] 7

private def outerLocalOk (m : CompilationModel) : Bool :=
  returns m "outerLocal" [0] 3

private def nestedOk (m : CompilationModel) : Bool :=
  returns m "nested" [0] 0 && returns m "nested" [5] 10

private def inSwitchOk (m : CompilationModel) : Bool :=
  returns m "inSwitch" [0] 14 && returns m "inSwitch" [1] 99

private def revertInLoopOk (m : CompilationModel) : Bool :=
  reverts m "revertInLoop" [0]

/-- Raw storage written and read inside the body: the loop must keep the model's whole-root
raw-storage fact alive. -/
private def storageLoopOk (m : CompilationModel) : Bool :=
  returns m "storageLoop" [0] 0 && returns m "storageLoop" [3] 3

private def maxWordOk (m : CompilationModel) : Bool :=
  returns m "maxWord" [0] 0 && returns m "maxWord" [maxWord] 256

/-- `iszero(eq(i, 0))` is the `i ≠ 0` test: the equality alone is true at zero, so reading it
without the negation would run the loop zero times instead of `i` times. -/
private def notZeroOk (m : CompilationModel) : Bool :=
  returns m "notZero" [0] 0 && returns m "notZero" [1] 1 && returns m "notZero" [4] 10

/-- An inclusive decreasing bound: `iszero(lt(i, 3))` holds while `i >= 3`. -/
private def downInclusiveOk (m : CompilationModel) : Bool :=
  returns m "downInclusive" [0] 0 && returns m "downInclusive" [2] 0 &&
  returns m "downInclusive" [3] 3 && returns m "downInclusive" [9] 42

#guard sameEverywhere "counted"
#guard sameEverywhere "fromStart"
#guard sameEverywhere "strided"
#guard sameEverywhere "downward"
#guard sameEverywhere "downTo"
#guard sameEverywhere "shrink"
#guard sameEverywhere "shrinkPre"
#guard sameEverywhere "shiftTwo"
#guard sameEverywhere "divTen"
#guard sameEverywhere "clearBits"
#guard sameEverywhere "grow"
#guard sameEverywhere "capped"
#guard sameEverywhere "zeroIterations"
#guard sameEverywhere "constFalse"
#guard sameEverywhere "outerLocal"
#guard sameEverywhere "nested"
#guard sameEverywhere "inSwitch"
#guard sameEverywhere "revertInLoop"
#guard sameEverywhere "storageLoop"
#guard sameEverywhere "maxWord"
#guard sameEverywhere "notZero"
#guard sameEverywhere "downInclusive"

#guard everywhere countedOk
#guard everywhere fromStartOk
#guard everywhere stridedOk
#guard everywhere downwardOk
#guard everywhere downToOk
#guard everywhere shrinkOk
#guard everywhere shrinkPreOk
#guard everywhere shiftTwoOk
#guard everywhere divTenOk
#guard everywhere clearBitsOk
#guard everywhere growOk
#guard everywhere cappedOk
#guard everywhere zeroIterationsOk
#guard everywhere constFalseOk
#guard everywhere outerLocalOk
#guard everywhere nestedOk
#guard everywhere inSwitchOk
#guard everywhere revertInLoopOk
#guard everywhere storageLoopOk
#guard everywhere maxWordOk
#guard everywhere notZeroOk
#guard everywhere downInclusiveOk

-- Rejections. A loop the importer cannot bound is refused at the loop node, a counter or bound
-- written inside the loop is refused, and `break`/`continue` are still refused at their own node
-- rather than approximated.

--
-- A condition the counter cannot satisfy: `1` is true forever, so no bound exists.
/--
error: YulForLoopRejections.sol:14:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: UnboundedLoopC.run
for { let i := 0 } 1 { i := add(i, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import unboundedLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract UnboundedLoopC
  function run(uint256)

--
-- The bound `x` is written inside the loop, so the count cannot be fixed at loop entry.
/--
error: YulForLoopRejections.sol:24:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: BoundMutatedLoopC.run
for { let i := 0 } lt(i, x) { i := add(i, 1) } {
                x := add(x, 1)
                r := add(r, i)
-/
#guard_msgs in
solidity_import boundMutatedLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BoundMutatedLoopC
  function run(uint256)

--
-- The counter is written twice, so an iteration can leave it where it was.
/--
error: YulForLoopRejections.sol:37:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: CounterTwiceLoopC.run
for { let i := 0 } lt(i, 4) { i := add(i, 1) } { i := add(i, 1) }
-/
#guard_msgs in
solidity_import counterTwiceLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract CounterTwiceLoopC
  function run(uint256)

--
-- A stride of 32 toward a runtime bound can wrap the counter past it, so it is refused.
/--
error: YulForLoopRejections.sol:47:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: WrapUnsafeLoopC.run
for { let i := 0 } lt(i, x) { } { i := add(i, 32) }
-/
#guard_msgs in
solidity_import wrapUnsafeLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract WrapUnsafeLoopC
  function run(uint256)

--
-- `sub(x, 2)` can underflow below zero before the condition is tested again.
/--
error: YulForLoopRejections.sol:57:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: UnderflowUnsafeLoopC.run
for { } gt(x, 0) { } {
                r := add(r, x)
                x := sub(x, 2)
            }
-/
#guard_msgs in
solidity_import underflowUnsafeLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract UnderflowUnsafeLoopC
  function run(uint256)

--
-- An inclusive bound with a runtime limit cannot be proved wrap-safe.
/--
error: YulForLoopRejections.sol:70:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: InclusiveDynamicLoopC.run
for { } iszero(gt(r, x)) { } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import inclusiveDynamicLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract InclusiveDynamicLoopC
  function run(uint256)

--
-- The bound reads the environment, so it is not a loop-invariant word.
/--
error: YulForLoopRejections.sol:80:32: YulFunctionCall: [solidity-import:unsupported] a Yul for loop condition must be a call-free expression: it is evaluated before every iteration
closure: EffectfulBoundLoopC.run
lt(i, extcodesize(0x1234))
-/
#guard_msgs in
solidity_import effectfulBoundLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract EffectfulBoundLoopC
  function run(uint256)

--
-- `break` is not lowered yet: exiting the loop early would be silently dropped.
/--
error: YulForLoopRejections.sol:92:31: YulBreak: [solidity-import:unsupported] unsupported Yul statement YulBreak
closure: BreakLoopC.run
break
-/
#guard_msgs in
solidity_import breakLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract BreakLoopC
  function run(uint256)

--
-- `continue` is not lowered yet: skipping the rest of the iteration would be dropped too.
/--
error: YulForLoopRejections.sol:104:31: YulContinue: [solidity-import:unsupported] unsupported Yul statement YulContinue
closure: ContinueLoopC.run
continue
-/
#guard_msgs in
solidity_import continueLoop from "Contracts/SolidityImportSmoke" entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract ContinueLoopC
  function run(uint256)

--
-- `eq(i, 0)` is true at zero, so it is not a test the counter has left zero, and it proves no
-- ordering: the loop is refused instead of being given a count of zero.
/--
error: YulForLoopRejections.sol:116:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: EqualityGuardLoopC.run
for { let i := 0 } eq(i, 0) { i := sub(i, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import equalityGuardLoop from "Contracts/SolidityImportSmoke"
  entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract EqualityGuardLoopC
  function run(uint256)

--
-- `¬(i > 2 ∧ i > 4)` implies neither `i ≤ 2` nor `i ≤ 4`, so negating one conjunct would bound
-- the loop below its real trip count; the loop is refused.
/--
error: YulForLoopRejections.sol:126:13: YulForLoop: [solidity-import:unsupported] a Yul for loop must have a counter this importer can prove reaches the condition's exit value: a `post` (or body) step `v := shr(k, v)`, `shl(k, v)`, `div(v, d)`, `and(v, sub(v, 1))`, `add(v, k)` or `sub(v, k)` toward a matching condition, written nowhere else in the loop
closure: NegatedConjunctionLoopC.run
for { let i := 0 } iszero(and(gt(i, 2), gt(i, 4))) { i := add(i, 1) } { r := add(r, 1) }
-/
#guard_msgs in
solidity_import negatedConjunctionLoop from "Contracts/SolidityImportSmoke"
  entry "YulForLoopRejections.sol"
  using { evmVersion := "osaka", viaIR := true, optimizerRuns := some 466, bytecodeHash := "none" }
  contract NegatedConjunctionLoopC
  function run(uint256)

private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

--
-- A loop whose condition is the literal zero imports, and its initialization still runs: the
-- theorem holds for every input word, not only for the example inputs above.
theorem constFalse_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "constFalse")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [7] := by
  have f0 : ("counted" == "constFalse") = false := by decide
  have f1 : ("fromStart" == "constFalse") = false := by decide
  have f2 : ("strided" == "constFalse") = false := by decide
  have f3 : ("downward" == "constFalse") = false := by decide
  have f4 : ("downTo" == "constFalse") = false := by decide
  have f5 : ("shrink" == "constFalse") = false := by decide
  have f6 : ("shrinkPre" == "constFalse") = false := by decide
  have f7 : ("shiftTwo" == "constFalse") = false := by decide
  have f8 : ("divTen" == "constFalse") = false := by decide
  have f9 : ("clearBits" == "constFalse") = false := by decide
  have f10 : ("grow" == "constFalse") = false := by decide
  have f11 : ("capped" == "constFalse") = false := by decide
  have f12 : ("zeroIterations" == "constFalse") = false := by decide
  have h1 : ("constFalse" == "constFalse") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9,
    f10, f11, f12, h1, Denote.denoteFunction, Option.getD, Denote.bindExternalParams,
    DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams,
    Denote.effectiveFields, DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.wordNormalize, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS,
    Option.bind, Option.map, List.map, Nat.mod_eq_of_lt hx]

--
-- The repeated-iteration case, for every input word: `outerLocal` seeds its counter in the loop's
-- initialization and runs three iterations, so the imported model must return 3 whatever `x` is.
-- (The body reads the counter before the post block moves it, so a body/post swap would return 6.)
-- `Uint256` addition of the loop's literal counter value, so `simp` can close the unrolled guard
-- tests without unfolding the whole word type.
private theorem uint_one_add_one : (1 + 1 : Verity.Core.Uint256) = 2 := by decide
private theorem uint_val_two : (2 : Verity.Core.Uint256).val = 2 := by decide

theorem outerLocal_spec (oracle : Denote.DenoteOracle) (world : Verity.ContractState)
    (sender selector x : Nat) (hx : x < 2 ^ 256) :
    (Denote.denoteFunction oracle oneIr.model (fnOf oneIr.model "outerLocal")
      { sender := sender, functionSelector := selector, args := [x] } world).returnWords
      = [3] := by
  have g0 : ("counted" == "outerLocal") = false := by decide
  have g1 : ("fromStart" == "outerLocal") = false := by decide
  have g2 : ("strided" == "outerLocal") = false := by decide
  have g3 : ("downward" == "outerLocal") = false := by decide
  have g4 : ("downTo" == "outerLocal") = false := by decide
  have g5 : ("shrink" == "outerLocal") = false := by decide
  have g6 : ("shrinkPre" == "outerLocal") = false := by decide
  have g7 : ("shiftTwo" == "outerLocal") = false := by decide
  have g8 : ("divTen" == "outerLocal") = false := by decide
  have g9 : ("clearBits" == "outerLocal") = false := by decide
  have g10 : ("grow" == "outerLocal") = false := by decide
  have g11 : ("capped" == "outerLocal") = false := by decide
  have g12 : ("zeroIterations" == "outerLocal") = false := by decide
  have g13 : ("constFalse" == "outerLocal") = false := by decide
  have h1 : ("outerLocal" == "outerLocal") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, h1, Denote.denoteFunction,
    Option.getD, Denote.bindExternalParams, DynamicAbi.bindExternalParams,
    DynamicAbi.bindSupportedParams, FunctionSpec.bindingParams, Denote.effectiveFields,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.wordNormalize,
    Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
  simp_all [Denote.execStmtList, Denote.execStmt, Denote.evalExpr, Denote.evalExprList,
    Denote.execForEachWhileLoop, Denote.successResult, Denote.lookupValue, Denote.bindValue,
    Denote.boolWord, Denote.wordNormalize, Verity.Core.Uint256.modulus,
    uint_one_add_one, uint_val_two, Verity.Core.UINT256_MODULUS, Option.bind, Option.map,
    List.map, Nat.mod_eq_of_lt hx] <;> decide

end SolidityImportSmoke.YulForLoopChecks
