import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
Mutable & nested `memory` structs and nested reverting guards in value-returning helpers (`#3045`,
`#2736`).

Covers:
1. In-place member writes through `memory` struct parameters in inlined helpers (compound `|=`,
   `+=`, `-=`, destructuring tuple writes `(span.originA, span.originB) = ...`, self-swap
   `(cfg.alpha, cfg.beta) = (cfg.beta, ...)`, nested sub-struct writes `ctx.cfg.alpha += ...`,
   `calldata -> memory` copy isolation, and aliased duplicate parameters `_doubleAliasSpan(d, d)`).
2. Returning `memory` structs with nested static struct members (`openFrame`, `_buildSignedOutcome`,
   `_openFrameWithTag`).
3. Uninitialized local declarations of nested `memory` structs (`StepOutcome memory zeroed;`
   zero-initializing `uint256`, `int256`, `int128`, `bool`, and `enum` fields recursively).
4. Nested reverting `if` guards inside `unchecked` / `if` / `{ ... }` blocks in value-returning
   helpers falling through on the non-reverting arm to the enclosing continuation (`return true;`),
   while genuinely non-returning helpers still fail closed with a located diagnostic.
-/
namespace SolidityImportSmoke.MutableNestedMemoryStructChecks
open Compiler.CompilationModel Denote

solidity_profile viaIr0834 where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacy0834 where
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile viaIr0838 where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_profile legacy0838 where
  solc := "0.8.38+commit.1835d247"
  evmVersion := "osaka"
  viaIR := false
  optimizerRuns := some 466
  bytecodeHash := "none"

solidity_import mainViaIr0834 from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructs.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsExample
  function applySpanAndFrame(uint256,uint256)
  function applyZeroedOutcome(uint256,int128,uint256)
  function applyCalldataAndAlias(SpanBounds,uint256)
  function applyGuardedUpdate(uint256,uint256,uint256)
  function applyTupleAndAliasCorners(uint256,uint256,uint256)
  function readInlineSpanPair(uint256)
  function applyMappedArrayOuterKeyCorners(uint256)
  function readSummary()

solidity_import mainLegacy0834 from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructs.sol"
  using legacy0834
  contract MutableNestedMemoryStructsExample
  function applySpanAndFrame(uint256,uint256)
  function applyZeroedOutcome(uint256,int128,uint256)
  function applyCalldataAndAlias(SpanBounds,uint256)
  function applyGuardedUpdate(uint256,uint256,uint256)
  function applyTupleAndAliasCorners(uint256,uint256,uint256)
  function readInlineSpanPair(uint256)
  function applyMappedArrayOuterKeyCorners(uint256)
  function readSummary()

solidity_import mainViaIr0838 from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructs.sol"
  using viaIr0838
  contract MutableNestedMemoryStructsExample
  function applySpanAndFrame(uint256,uint256)
  function applyZeroedOutcome(uint256,int128,uint256)
  function applyCalldataAndAlias(SpanBounds,uint256)
  function applyGuardedUpdate(uint256,uint256,uint256)
  function applyTupleAndAliasCorners(uint256,uint256,uint256)
  function readInlineSpanPair(uint256)
  function applyMappedArrayOuterKeyCorners(uint256)
  function readSummary()

solidity_import mainLegacy0838 from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructs.sol"
  using legacy0838
  contract MutableNestedMemoryStructsExample
  function applySpanAndFrame(uint256,uint256)
  function applyZeroedOutcome(uint256,int128,uint256)
  function applyCalldataAndAlias(SpanBounds,uint256)
  function applyGuardedUpdate(uint256,uint256,uint256)
  function applyTupleAndAliasCorners(uint256,uint256,uint256)
  function readInlineSpanPair(uint256)
  function applyMappedArrayOuterKeyCorners(uint256)
  function readSummary()

private def allProfiles : List CompilationModel :=
  [mainViaIr0834.model, mainLegacy0834.model, mainViaIr0838.model, mainLegacy0838.model]

#guard mainViaIr0834.report.functions.all (·.denoteCovered)
#guard mainLegacy0834.report.functions.all (·.denoteCovered)
#guard mainViaIr0838.report.functions.all (·.denoteCovered)
#guard mainLegacy0838.report.functions.all (·.denoteCovered)

private def runFn (m : CompilationModel) (name : String) (args : List Nat) :
    Option (Bool × Option (List UInt8) × List Nat) := do
  let fn ← m.functions.find? (·.name == name)
  let r := denoteFunction SolidityImport.Differential.oracle m fn
    { sender := 0x1234, functionSelector := 0, args } Verity.defaultState
  return (r.success, r.revertData,
    if r.returnWords.isEmpty then r.returnValue.toList else r.returnWords)

private def allAgreeOn (name : String) (args : List Nat)
    (expected : Bool × Option (List UInt8) × List Nat) : Bool :=
  allProfiles.all fun m => runFn m name args == some expected

private def negWord (mag : Nat) : Nat := 2 ^ 256 - mag
private def maxUint256 : Nat := 2 ^ 256 - 1

private def guardHaltedBytes (code : Nat) : List UInt8 :=
  ([0xd4, 0xf1, 0xf4, 0xad] : List UInt8) ++
    (List.range 32).map fun i => UInt8.ofNat ((code >>> ((31 - i) * 8)) &&& 0xff)

private def spanDeltaBytes (before after_ : Nat) : List UInt8 :=
  ([0x65, 0x7a, 0x91, 0x05] : List UInt8) ++
    ((List.range 32).map fun i => UInt8.ofNat ((before >>> ((31 - i) * 8)) &&& 0xff)) ++
    ((List.range 32).map fun i => UInt8.ofNat ((after_ >>> ((31 - i) * 8)) &&& 0xff))

-- (1a) + (1b): tuple member writes, self-swap, `openFrame`, `|=` flags, and L-to-R sibling args.
#guard allAgreeOn "applySpanAndFrame" [17, 0xff] (true, none, [2107])
#guard allAgreeOn "applySpanAndFrame" [42, 0x1234] (true, none, [4477])

-- (1b) + (1c): zero-initialized nested `StepOutcome` (`int256`, `int128`, `bool`, `enum`) + returns.
#guard allAgreeOn "applyZeroedOutcome" [0, 0, 0] (true, none, [0])
#guard allAgreeOn "applyZeroedOutcome" [15, negWord 7, 1] (true, none, [negWord 9])

-- `calldata -> memory` copy isolation, `_doubleAliasSpan(d, d)` R-to-L tuple target, and `ctx.cfg` write.
#guard allAgreeOn "applyCalldataAndAlias" [10, negWord 20, 7] (true, none, [81])

-- Duplicate root `.mem` tuple target + runtime-aliased `BytesBox` `.mem` tuple target,
-- multi-return helper + root tuple `(s.originA, _bumpSpanAndRead(s, ...))`, custom-error
-- sibling snapshot `SpanDelta(s.originA, _bumpSpanAndRead(s, 5))`, struct-event indexed topic
-- snapshot `SpanLogged(box.tag, s.originA, _bumpSpanAndRead(s, 4))`, root inline-array
-- `[s.originA, _bumpSpanAndRead(s, 3)]`, 3-level outer sub-struct rebind, and `byRef` loop bound.
#guard allAgreeOn "applyTupleAndAliasCorners" [1, 2, 7] (true, none, [26, 29])
#guard allAgreeOn "applyTupleAndAliasCorners" [1, 9999, 7] (false, some (spanDeltaBytes 22 27), [])
#guard allAgreeOn "readInlineSpanPair" [10] (true, none, [22, 25])
#guard allAgreeOn "applyMappedArrayOuterKeyCorners" [0] (true, none, [111, 222, 333])
#guard allAgreeOn "applyMappedArrayOuterKeyCorners" [9999] (false, some (guardHaltedBytes 60), [])

-- Part 4: nested reverting guards in `unchecked` / `if` / `{ ... }` fall through on non-reverting arm,
-- wrap inside `unchecked`, and revert with exact `Panic(0x11)` or `GuardHalted` when triggered.
#guard allAgreeOn "applyGuardedUpdate" [30, 40, 0] (true, none, [211])
#guard allAgreeOn "applyGuardedUpdate" [80, 90, 0] (true, none, [511])
#guard allAgreeOn "applyGuardedUpdate" [40, 60, 1] (true, none, [291])
#guard allAgreeOn "applyGuardedUpdate" [maxUint256, 5, 1] (true, none, [561])
#guard allAgreeOn "applyGuardedUpdate" [41, 60, 1] (false, some (panicBytes 0x11), [])
#guard allAgreeOn "applyGuardedUpdate" [120, 90, 8] (false, some (panicBytes 0x11), [])
#guard allAgreeOn "applyGuardedUpdate" [90, 30, 6] (false, some (guardHaltedBytes 60), [])

-- State-count invariance (`OneSlot` vs `TwoSlots`, both `via-IR` and `legacy`).
solidity_import oneIr from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsOneSlot.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsOneSlot
  function runStructOps(uint256)
  function runNestedGuard(uint256,uint256,bool)

solidity_import twoIr from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsTwoSlots.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsTwoSlots
  function runStructOps(uint256)
  function runNestedGuard(uint256,uint256,bool)

solidity_import oneLegacy from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsOneSlot.sol"
  using legacy0834
  contract MutableNestedMemoryStructsOneSlot
  function runStructOps(uint256)
  function runNestedGuard(uint256,uint256,bool)

solidity_import twoLegacy from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsTwoSlots.sol"
  using legacy0834
  contract MutableNestedMemoryStructsTwoSlots
  function runStructOps(uint256)
  function runNestedGuard(uint256,uint256,bool)

private def bodyStr (model : CompilationModel) (name : String) : String :=
  match model.functions.find? (·.name == name) with
  | some f => (repr f.body).pretty 100000
  | none => ""

private def sameBody (one two : CompilationModel) (name : String) : Bool :=
  bodyStr one name != "" && bodyStr one name == bodyStr two name

#guard sameBody oneIr.model twoIr.model "runStructOps"
#guard sameBody oneLegacy.model twoLegacy.model "runStructOps"
#guard sameBody oneIr.model twoIr.model "runNestedGuard"
#guard sameBody oneLegacy.model twoLegacy.model "runNestedGuard"

#guard [oneIr.model, twoIr.model, oneLegacy.model, twoLegacy.model].all fun m =>
  runFn m "runStructOps" [0] == some (true, none, [3]) &&
  runFn m "runStructOps" [10] == some (true, none, [43]) &&
  runFn m "runStructOps" [261] == some (true, none, [39]) &&
  runFn m "runNestedGuard" [80, 90, 0] == some (true, none, [81]) &&
  runFn m "runNestedGuard" [40, 60, 1] == some (true, none, [41]) &&
  runFn m "runNestedGuard" [41, 60, 1] == some (false, some (panicBytes 0x11), [])

-- Located rejection controls (`MutableNestedMemoryStructsRejections.sol`).
/--
error: MutableNestedMemoryStructsRejections.sol:32:34: VariableDeclaration: [solidity-import:unsupported] reassigned flat struct parameters are outside this slice
closure: MutableNestedMemoryStructsRejections.rejectReassignedParam -> MutableNestedMemoryStructsRejections._reassignWholeParam
PairCfg memory cfg
-/
#guard_msgs in
solidity_import rejReassignedParam from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectReassignedParam(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:43:16: Identifier: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectReturnedParamAlias -> MutableNestedMemoryStructsRejections._returnParamAlias
cfg
-/
#guard_msgs in
solidity_import rejReturnedParamAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectReturnedParamAlias(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectMutatedEscapedSubstructAlias -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejMutatedEscapedSubstructAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectMutatedEscapedSubstructAlias(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:69:9: MemberAccess: [solidity-import:unsupported] rebinding a nested struct member while an inner struct alias is live is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectRebindSubWhileInnerAliased -> MutableNestedMemoryStructsRejections._rebindSubWhileInnerAliased
ctx.cfg
-/
#guard_msgs in
solidity_import rejRebindSubWhileInnerAliased from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectRebindSubWhileInnerAliased(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:20:9: VariableDeclaration: [solidity-import:unsupported] unsupported flat struct return member inner of type struct MutableNestedMemoryStructsRejections.DynInner
closure: MutableNestedMemoryStructsRejections.rejectDynNestedReturn -> MutableNestedMemoryStructsRejections._makeDynOuter
DynInner inner
-/
#guard_msgs in
solidity_import rejDynNestedReturn from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectDynNestedReturn()

/--
error: MutableNestedMemoryStructsRejections.sol:20:9: VariableDeclaration: [solidity-import:unsupported] unsupported flat struct member type struct MutableNestedMemoryStructsRejections.DynInner
closure: MutableNestedMemoryStructsRejections.rejectDynNestedUninitLocal
DynInner inner
-/
#guard_msgs in
solidity_import rejDynNestedUninitLocal from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectDynNestedUninitLocal()

/--
error: MutableNestedMemoryStructsRejections.sol:94:9: IfStatement: [solidity-import:unsupported] inlined helper does not return on every path
closure: MutableNestedMemoryStructsRejections.rejectMissingReturnPath -> MutableNestedMemoryStructsRejections._missingReturnAfterNestedGuard
if (flag) {
            unchecked {
                if (a > 100) {
                    _panic(0x11);
                }
-/
#guard_msgs in
solidity_import rejMissingReturnPath from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectMissingReturnPath(uint256,bool)

/--
error: MutableNestedMemoryStructsRejections.sol:123:17: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectSelfAliasCallee -> MutableNestedMemoryStructsRejections._selfAliasCallee
c
-/
#guard_msgs in
solidity_import rejSelfAliasCallee from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectSelfAliasCallee(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:133:18: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectDupSubstructCallee -> MutableNestedMemoryStructsRejections._dupSub
c
-/
#guard_msgs in
solidity_import rejDupSubstructCallee from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectDupSubstructCallee(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectTwoHelperEscape -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejTwoHelperEscape from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectTwoHelperEscape(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:156:9: MemberAccess: [solidity-import:unsupported] rebinding a nested struct member while an inner struct alias is live is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectSingleFieldWrapperInnerAlias -> MutableNestedMemoryStructsRejections._rebindSingleWhileInnerAliased
outer.sub
-/
#guard_msgs in
solidity_import rejSingleFieldWrapperInnerAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectSingleFieldWrapperInnerAlias(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:167:16: BinaryOperation: [solidity-import:unsupported] a while loop condition must test v != 0 or v > 0
closure: MutableNestedMemoryStructsRejections.rejectAliasedWhileBound -> MutableNestedMemoryStructsRejections._aliasedWhile
i < a.alpha
-/
#guard_msgs in
solidity_import rejAliasedWhileBound from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectAliasedWhileBound(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectNamedReturnSubstructAlias -> MutableNestedMemoryStructsRejections._helperNamedRet -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejNamedReturnSubstructAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectNamedReturnSubstructAlias(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:200:52: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectDeepAncestorHelperWrite -> MutableNestedMemoryStructsRejections._makeDeepViaHelper
c
-/
#guard_msgs in
solidity_import rejDeepAncestorHelperWrite from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectDeepAncestorHelperWrite(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectArrayElemIntoSubstruct -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejArrayElemIntoSubstruct from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectArrayElemIntoSubstruct(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:43:16: Identifier: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectReturnedMemParamAlias -> MutableNestedMemoryStructsRejections._returnParamAlias
cfg
-/
#guard_msgs in
solidity_import rejReturnedMemParamAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectReturnedMemParamAlias(PairCfg)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectVoidHelperSubstructRewrap -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejVoidHelperSubstructRewrap from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectVoidHelperSubstructRewrap(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:227:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectExprStmtSubstructRewrap -> MutableNestedMemoryStructsRejections._setFrameCfg
cfg
-/
#guard_msgs in
solidity_import rejExprStmtSubstructRewrap from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectExprStmtSubstructRewrap(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectYulHashAfterSubstructMutate -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejYulHashAfterSubstructMutate from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectYulHashAfterSubstructMutate(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:270:17: Identifier: [solidity-import:unsupported] memory struct multi-return component before a memory-writing sibling is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectMultiRetStructBeforeMemWrite -> MutableNestedMemoryStructsRejections._retStructAndBump
localS
-/
#guard_msgs in
solidity_import rejMultiRetStructBeforeMemWrite from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectMultiRetStructBeforeMemWrite(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:280:16: Identifier: [solidity-import:unsupported] returning a memory struct parameter (an alias) is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectLocalMemParamAliasReturn -> MutableNestedMemoryStructsRejections._returnViaLocalAlias
localAlias
-/
#guard_msgs in
solidity_import rejLocalMemParamAliasReturn from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectLocalMemParamAliasReturn(PairCfg)

/--
error: MutableNestedMemoryStructsRejections.sol:54:19: Identifier: [solidity-import:unsupported] memory struct local aliasing is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectUsingForTrampolineSubstructEscape -> MutableNestedMemoryStructsRejections._openFrame
cfg
-/
#guard_msgs in
solidity_import rejUsingForTrampolineSubstructEscape from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectUsingForTrampolineSubstructEscape(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:312:27: Identifier: [solidity-import:unsupported] returning one memory struct in two tuple components (an alias) is outside this slice
closure: MutableNestedMemoryStructsRejections.rejectMemSubstructLocalCoAlias -> MutableNestedMemoryStructsRejections._dupCalldataConverted
memCfg
-/
#guard_msgs in
solidity_import rejMemSubstructLocalCoAlias from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectMemSubstructLocalCoAlias(PairCfg)

/--
error: MutableNestedMemoryStructsRejections.sol:327:35: FunctionCall: [solidity-import:unsupported] effectful inner mapping key requires outer key capture
closure: MutableNestedMemoryStructsRejections.rejectNestedMapMemWriteInnerKey
_bumpCfgAndRead(s, 5)
-/
#guard_msgs in
solidity_import rejNestedMapMemWriteInnerKey from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectNestedMapMemWriteInnerKey(uint256)

/--
error: MutableNestedMemoryStructsRejections.sol:340:16: BinaryOperation: [solidity-import:unsupported] a while loop condition must test v != 0 or v > 0
closure: MutableNestedMemoryStructsRejections.rejectWhileCondMutatesBound
i < b.alpha && _growBoundOnce(b)
-/
#guard_msgs in
solidity_import rejWhileCondMutatesBound from "Contracts/SolidityImportSmoke" entry "MutableNestedMemoryStructsRejections.sol"
  using viaIr0834
  contract MutableNestedMemoryStructsRejections
  function rejectWhileCondMutatesBound(uint256)

-- Symbolic theorem over the imported `runNestedGuard` function.
private def fnOf (model : CompilationModel) (name : String) : FunctionSpec :=
  (model.functions.find? (·.name == name)).getD
    { name := "", params := [], returnType := none, body := [] }

private theorem bind_runNestedGuard (selector b : Nat) (hb : b < 2 ^ 256) :
    bindExternalParams selector (fnOf oneIr.model "runNestedGuard").bindingParams [0, b, 0] =
      some [("a", 0), ("b", b), ("flag", 0)] := by
  have h1 : ("runStructOps" == "runNestedGuard") = false := by decide
  have h2 : ("runNestedGuard" == "runNestedGuard") = true := by decide
  simp only [fnOf, oneIr.model, List.find?, h1, h2, Option.getD, FunctionSpec.bindingParams]
  simp [bindExternalParams, DynamicAbi.bindExternalParams, DynamicAbi.bindSupportedParams,
    DynamicAbi.decodeSupportedParamWord, DynamicAbi.validatedWord,
    DynamicAbi.wordNormalize, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS, Nat.mod_eq_of_lt hb]

/-- When `flag = false` (`0`), the nested `unchecked` guard skips `_panic(0x11)` and falls through
to `return true;`, so `runNestedGuard(0, b, false)` returns `1` for every `b < 2 ^ 256` (including
`b > 100`) on an arbitrary oracle, world, sender, and selector. -/
theorem runNestedGuard_disabled_spec (oracle : DenoteOracle) (world : Verity.ContractState)
    (sender selector b : Nat) (hb : b < 2 ^ 256) :
    (denoteFunction oracle oneIr.model (fnOf oneIr.model "runNestedGuard")
      { sender := sender, functionSelector := selector, args := [0, b, 0] } world).returnWords
      = [1] := by
  have h1 : ("runStructOps" == "runNestedGuard") = false := by decide
  have h2 : ("runNestedGuard" == "runNestedGuard") = true := by decide
  simp only [denoteFunction]
  rw [bind_runNestedGuard selector b hb]
  simp only [fnOf, oneIr.model, List.find?, h1, h2, Option.getD, effectiveFields,
    withTransactionContext]
  simp [execStmtList, execStmt, evalExpr, evalExprList, calldataloadWord,
    successResult, lookupValue, bindValue, boolWord,
    wordNormalize, Denote.applySlotAliasRanges, Denote.applySlotAliasRanges.go,
    findFieldWriteSlots_cons, findFieldWithResolvedSlot_cons,
    writeUintFieldSlots, writeUintSlots, readFieldWord,
    Verity.ContractState.writePhysicalSlots, Verity.ContractState.readSlot,
    Verity.ContractState.storage,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]

end SolidityImportSmoke.MutableNestedMemoryStructChecks
