import Compiler.Linker
import Compiler.ParityPacks
import Compiler.Yul.TempReuse

/-!
# Pure regression tests for parity packs, the linker and temporary reuse

Build-time `#guard` checks split out of `Compiler.MainTest`, so they need neither the example
contracts nor Mathlib. The comment above each `#guard` states the property it checks.

Statement lists are joined with `List.append` or `::` rather than `++`: the heterogeneous `++`
elaborator postpones dot-constructors such as `.let_`, which made these literals slow to elaborate.
-/

namespace Compiler.TempReuseAndLinkerTest

open Compiler.Linker
open Compiler.Yul
open Compiler.Yul.TempReuse

private def contains (haystack needle : String) : Bool :=
  needle.isEmpty || (haystack.splitOn needle).length > 1

-- shipped parity packs have proof composition metadata.
#guard Compiler.allParityPacksProofCompositionValid

private def invalidPack : Compiler.ParityPack :=
  { id := "invalid-proof-pack"
    compat := {
      solcVersion := "0.8.28"
      solcCommit := "7893614a"
      optimizerRuns := 200
      viaIR := false
      evmVersion := "shanghai"
      metadataMode := "default"
    }
    backendProfile := .solidityParity
    forcePatches := true
    defaultPatchMaxIterations := 2
    rewriteBundleId := Compiler.Yul.foundationRewriteBundleId
    compositionProofRef := .anonymous
    requiredProofRefs := [] }

-- parity pack proof composition rejects empty metadata.
#guard (!invalidPack.proofCompositionValid)

private def missingBundlePack := { invalidPack with
  compositionProofRef := Compiler.Yul.proofRefName
    "Compiler.Proofs.YulGeneration.PatchRulesProofs.foundation_patch_pack_obligations"
  requiredProofRefs := Compiler.Yul.foundationProofAllowlist
  rewriteBundleId := "missing-rewrite-bundle" }

-- parity pack proof composition rejects unknown rewrite bundle IDs.
#guard (!missingBundlePack.proofCompositionValid)

private def libWithCommentAndStringBraces :=
  "{\n" ++
  "function PoseidonT3_hash(a, b) -> result {\n" ++
  "  // } stray brace in comment\n" ++
  "  result := add(a, b)\n" ++
  "}\n\n" ++
  "function PoseidonT4_hash(a, b, c) -> result {\n" ++
  "  let marker := \"} in string\"\n" ++
  "  result := add(add(a, b), c)\n" ++
  "}\n" ++
  "}\n"

/-- Fallback for out-of-range `getD` lookups; its empty name matches no expected function. -/
private def noFunction : LibraryFunction := { name := "", arity := 0, body := [] }

private def parsed := parseLibrary libWithCommentAndStringBraces

-- linker parses two functions when braces appear in comments/strings.
#guard (parsed.length == 2)

-- linker keeps first function boundary intact.
#guard ((parsed.getD 0 noFunction).name == "PoseidonT3_hash")

-- linker keeps second function boundary intact.
#guard ((parsed.getD 1 noFunction).name == "PoseidonT4_hash")

private def firstBody :=
  String.intercalate "\n" ((parsed.getD 0 noFunction).body)

-- first function body does not swallow next function.
#guard (!contains firstBody "function PoseidonT4_hash")

/-- Rendered text of `obj` linked against `libs`, or `none` when linking fails. -/
private def rendered (obj : YulObject) (libs : List LibraryFunction) : Option String :=
  (renderWithLibraries obj libs).toOption

/-- The part of a rendered object before its nested `runtime` object. -/
private def creationCode (text : Option String) : String :=
  ((text.getD "").splitOn "object \"runtime\"").headD ""

/-- The nested `runtime` object of a rendered object. -/
private def runtimeCode (text : Option String) : String :=
  ((text.getD "").splitOn "object \"runtime\"").getD 1 ""

private def oneLineLib :=
  "function libA() -> r { r := 1 }\n" ++
  "function libB() { libC() }\n" ++
  "function libC() { sstore(0, 2) }\n"

private def oneLineParsed := parseLibrary oneLineLib

-- linker parses consecutive one-line functions separately.
#guard (oneLineParsed.map (·.name) == ["libA", "libB", "libC"])

private def linkObj : YulObject := {
  name := "LinkSmoke"
  deployCode := [.let_ "x" (.call "libA" [])]
  runtimeCode := [.exprStmt (.call "libB" [])] }

private def linkRendered := rendered linkObj oneLineParsed

-- linker renders creation-code library calls.
#guard linkRendered.isSome

private def linkCreation := creationCode linkRendered

private def linkRuntime := runtimeCode linkRendered

-- linker injects library functions called from creation code.
#guard contains linkCreation "function libA()"

-- linker leaves unreferenced library functions out of creation code.
#guard (!contains linkCreation "function libB()" && !contains linkCreation "function libC()")

-- linker injects every library function into runtime code.
#guard (contains linkRuntime "function libA()" && contains linkRuntime "function libB()" &&
    contains linkRuntime "function libC()")

-- Call detection is per identifier: a space or a line break may sit between the
-- callee and `(`, and a longer identifier ending in a library name is not a call to it.
private def spacedLib :=
  "function libA() -> r {\n" ++
  "    r := libC (1)\n" ++
  "    r := add(r, libE\n" ++
  "        (r))\n" ++
  "}\n" ++
  "function libC(x) -> y { y := x }\n" ++
  "function libD() -> y { y := 4 }\n" ++
  "function libE(x) -> y { y := x }\n" ++
  "function xlibD() -> y { y := 5 }\n"

private def spacedParsed := parseLibrary spacedLib

private def spacedObj : YulObject := {
  name := "LinkSpacing"
  deployCode := [.let_ "a" (.call "libA" []), .let_ "b" (.call "xlibD" [])]
  runtimeCode := [.exprStmt (.call "pop" [.call "xlibD" []])] }

private def spacedRendered := rendered spacedObj spacedParsed

-- linker renders spaced library calls.
#guard spacedRendered.isSome

private def spacedCreation := creationCode spacedRendered

-- linker injects a library function called as `name (`.
#guard contains spacedCreation "function libC("

-- linker injects a library function whose `(` is on the next line.
#guard contains spacedCreation "function libE("

-- linker does not treat `xname(` as a call to `name`.
#guard (contains spacedCreation "function xlibD(" && !contains spacedCreation "function libD(")

private def xRuntimeObj : YulObject := { spacedObj with deployCode := [] }

-- referenced-library closure does not treat `xname(` as a call to `name`.
#guard ((selectDirectlyReferencedLibraries xRuntimeObj spacedParsed).map (·.name) ==
    ["xlibD"])

private def spacedRuntimeObj : YulObject :=
  { xRuntimeObj with runtimeCode := [.exprStmt (.call "pop" [.call "libA" []])] }

-- referenced-library closure follows spaced and line-split calls.
#guard ((selectDirectlyReferencedLibraries spacedRuntimeObj spacedParsed).map
    (·.name) == ["libA", "libC", "libE"])

-- `raiseFreePointerInit` (no longer on a compile path: raising the free pointer does not
-- protect spill words from runtime-sized writes at fixed low addresses, so the compile paths
-- spill only statically gated sections).
private def spillProbe : List YulStmt :=
  [.exprStmt (.call "mstore" [.lit 64, .lit 128]),
   .block [.exprStmt (.call "mstore" [.lit 4128, .lit 7]),
     .let_ "x" (.call "mload" [.lit 4096])]]

-- spill high-water mark is one past the highest spill slot.
#guard (spillHighWaterStmts spillProbe == 4160)

-- no spill slot means no high-water mark.
#guard (spillHighWaterStmts [.exprStmt (.call "mstore" [.lit 64, .lit 128])] == 0)

-- the free-pointer initialisation is raised above the spill slots.
#guard (raiseFreePointerInit 4160 spillProbe ==
    .exprStmt (.call "mstore" [.lit 64, .lit 4160]) :: spillProbe.drop 1)

-- `n` long-lived locals `p_i := calldataload(i)`, all read by one final `sstore` each.
private def longLived (p : String) (n : Nat) : List YulStmt :=
  List.append
    ((List.range n).map fun i => .let_ s!"{p}{i}" (.call "calldataload" [.lit (32 * i)]))
    ((List.range n).map fun i => .exprStmt (.call "sstore" [.lit i, .ident s!"{p}{i}"]))

private def topSpillSlots (stmts : List YulStmt) : List Nat :=
  stmts.filterMap fun
    | .exprStmt (.call "mstore" [.lit offset, _]) =>
        if defaultSpillBase ≤ offset then some offset else none
    | _ => none

-- An outer block whose spilled locals stay live across a nested block that also spills:
-- the outer slots must lie above every slot of the nested block (#2831).
private def outer := longLived "o" 14

private def nestedProbe : List YulStmt :=
  (outer.take 14).append (.block (longLived "i" 14) :: outer.drop 14)

private def nestedOut := reuseAndSpillTemps 12 [] true nestedProbe

private def innerOut := nestedOut.filterMap fun | .block b => some b | _ => none

-- nested block and enclosing block both spill.
#guard (!(topSpillSlots nestedOut).isEmpty && !(innerOut.flatMap topSpillSlots).isEmpty)

-- enclosing-block spill slots lie above the nested block's slots.
#guard ((topSpillSlots nestedOut).all fun offset =>
    spillHighWaterStmts innerOut.flatten ≤ offset)

-- Function bodies and `for` initialisers never spill to fixed slots (callers, recursion and
-- loop bodies would share them); they only reuse dead stack temporaries.
private def funcOut := reuseAndSpillTemps 12 [] true
  [.funcDef "f" [] [] (longLived "f" 14)]

-- function bodies do not spill.
#guard (spillHighWaterStmts funcOut == 0)

private def forOut := reuseAndSpillTemps 12 [] true
  [.for_ (longLived "l" 14) (.lit 0) [] []]

-- for initialisers do not spill.
#guard (spillHighWaterStmts forOut == 0)

-- A `for` initialiser variable that the rest of the initialiser no longer reads is still live
-- in the condition, body and post block: it must never be reused as a dead temporary.
private def forInitLive : List YulStmt :=
  .let_ "t" (.lit 5) ::
    (List.range 13).flatMap fun i =>
      [.let_ s!"l{i}" (.call "calldataload" [.lit (32 * i)]),
       .exprStmt (.call "sstore" [.lit i, .ident s!"l{i}"])]

private def forInitProbe : List YulStmt :=
  [.for_ forInitLive (.call "lt" [.ident "t", .lit 6])
    [.assign "t" (.call "add" [.ident "t", .lit 1])]
    [.exprStmt (.call "sstore" [.lit 99, .ident "t"])]]

-- a deep for initialiser keeps every variable it declares.
#guard (reuseAndSpillTemps 12 [] true forInitProbe == forInitProbe)

-- The compile paths spill a section only when its spill words are statically checked to be
-- disjoint from every other memory access (literal addresses below the spill base, no `msize`, no
-- call leaving the section); otherwise the section is returned unchanged.
private def staticDeep : List YulStmt :=
  .exprStmt (.call "mstore" [.lit 64, .lit 128]) :: (longLived "s" 14).append
    [.exprStmt (.call "return" [.lit 0, .lit 32])]

private def staticOut := reuseAndSpillTempsStaticSection 12 staticDeep

-- a static-memory section is spilled and keeps its free-pointer initialisation.
#guard (staticOut != staticDeep && staticOut.head? == staticDeep.head?)

private def withAlloc : List YulStmt := staticDeep.append
  [.let_ "ptr" (.call "mload" [.lit 64]), .exprStmt (.call "mstore" [.ident "ptr", .lit 1])]

-- a section that writes runtime-allocated memory is not spilled.
#guard (reuseAndSpillTempsStaticSection 12 withAlloc == withAlloc)

private def withDynamic : List YulStmt := staticDeep.append
  [.exprStmt (.call "return" [.lit 0, .call "calldataload" [.lit 0]])]

-- a section with a non-literal memory range is not spilled.
#guard (reuseAndSpillTempsStaticSection 12 withDynamic == withDynamic)

private def withMsize : List YulStmt :=
  staticDeep.append [.exprStmt (.call "pop" [.call "msize" []])]

-- a section that reads msize is not spilled.
#guard (reuseAndSpillTempsStaticSection 12 withMsize == withMsize)

private def withExternal : List YulStmt :=
  staticDeep.append [.exprStmt (.call "linkedHelper" [])]

-- a section that calls a function it does not define is not spilled.
#guard (reuseAndSpillTempsStaticSection 12 withExternal == withExternal)

private def withHighLiteral : List YulStmt :=
  staticDeep.append [.exprStmt (.call "mstore" [.lit 4096, .lit 1])]

-- a section that touches memory at or above the spill base is not spilled.
#guard (reuseAndSpillTempsStaticSection 12 withHighLiteral == withHighLiteral)

-- Per-dispatch-case spilling (`reuseAndSpillTempsDispatchedSection` /
-- `reuseAndSpillTempsDispatchedObject`, used by `Compiler.emitYulSpilled`).
private def revert00 : List YulStmt :=
  [.exprStmt (.call "revert" [.lit 0, .lit 0])]

private def mkRuntimeDispatch (funcs : List YulStmt)
    (noSelDefault : List YulStmt)
    (cases : List (Nat × List YulStmt))
    (swDefault : List YulStmt) : List YulStmt :=
  funcs.append [
    .exprStmt (.call "mstore" [.lit 64, .lit 128]),
    .block [
      .let_ "__has_selector"
        (.call "iszero" [.call "lt" [.call "calldatasize" [], .lit 4]]),
      .if_ (.call "iszero" [.ident "__has_selector"]) noSelDefault,
      .if_ (.ident "__has_selector")
        [ .switch
            (.call "shr" [.lit 224, .call "calldataload" [.lit 0]])
            cases
            (some swDefault) ]
    ]
  ]

private def extractCase? (tag : Nat) (code : List YulStmt) :
    Option (List YulStmt) :=
  code.findSome? fun
    | .block [ _, _, .if_ _ [ .switch _ cases _ ] ] =>
        (cases.find? (·.1 == tag)).map Prod.snd
    | _ => none

private def checkedAlloc (base next : String) (sz : YulExpr) :
    List YulStmt :=
  [ .let_ base (.call "mload" [.lit 64]),
    .let_ next (.call "add" [.ident base, sz]),
    .if_ (.call "gt" [.ident next, .lit (2 ^ 64 - 1)]) revert00,
    .if_ (.call "lt" [.ident next, .ident base]) revert00,
    .exprStmt (.call "mstore" [.lit 64, .ident next]) ]

-- Positive: heap-allocating case spills (with `mstore(64, highWater)` at case entry) next to an
-- untouched dynamic-scratch case in the same runtime section.
private def posAllocCase : List YulStmt :=
  (longLived "a" 14).append <|
    (checkedAlloc "p" "pEnd" (.lit 64)).append
    [ .exprStmt (.call "mstore" [.ident "p", .lit 11]),
      .exprStmt (.call "mstore" [.call "add" [.ident "p", .lit 32], .lit 22]),
      .exprStmt (.call "mstore" [.lit 0, .call "keccak256" [.ident "p", .lit 64]]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def dynScratchCase : List YulStmt :=
  (longLived "d" 14).append
    [ .let_ "len" (.call "calldataload" [.lit 4]),
      .exprStmt (.call "calldatacopy" [.lit 64, .lit 36, .ident "len"]),
      .exprStmt (.call "return" [.lit 0, .call "add" [.lit 64, .ident "len"]]) ]

private def mixedSection :=
  mkRuntimeDispatch [] revert00 [(1, posAllocCase), (2, dynScratchCase)] revert00

private def mixedOut := reuseAndSpillTempsDispatchedSection 12 mixedSection

private def posAllocOut := (extractCase? 1 mixedOut).getD []

private def dynScratchOut := (extractCase? 2 mixedOut).getD []

private def posHw := spillHighWaterStmts posAllocOut

-- dispatched gate spills checked-allocation case and prepends mstore(64, highWater).
#guard (posHw ≥ defaultSpillBase + 32 &&
    posAllocOut.head? == some (.exprStmt (.call "mstore" [.lit 64, .lit posHw])))

-- dispatched gate leaves sibling dynamic-scratch case unchanged.
#guard (dynScratchOut == dynScratchCase)

-- Positive: `loadimmutable` and `clz` are memory-free builtins, so their case spills.
private def immClzCase : List YulStmt :=
  (longLived "im" 14).append
    [ .let_ "iv" (.call "loadimmutable" [.str "immSlot"]),
      .let_ "lz" (.call "clz" [.ident "iv"]),
      .let_ "ep" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "ep", .ident "lz"]),
      .exprStmt (.call "mstore" [.lit 0, .call "keccak256" [.ident "ep", .lit 32]]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def immClzOut :=
  (extractCase? 1
    (reuseAndSpillTempsDispatchedSection 12
      (mkRuntimeDispatch [] revert00 [(1, immClzCase)] revert00))).getD []

-- dispatched gate spills loadimmutable and clz case.
#guard (spillHighWaterStmts immClzOut > 0)

-- Negative / Reproducer 1: in-case `mstore(64, 128)` is never rewritten to `highWater`, and a
-- literal store overlapping `[64, 96)` marks `fpClean := false` so a subsequent `mload(64)`
-- rejects spilling.
private def repro1TupleStore : List YulStmt :=
  (longLived "r1" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "mstore" [.lit 0, .lit 136]),
      .exprStmt (.call "mstore" [.lit 32, .lit 99]),
      .exprStmt (.call "mstore" [.lit 64, .lit 128]),
      .exprStmt (.call "return" [.lit 0, .lit 96]) ]

private def repro1TupleOut :=
  (extractCase? 1
    (reuseAndSpillTempsDispatchedSection 12
      (mkRuntimeDispatch [] revert00 [(1, repro1TupleStore)] revert00))).getD []

-- reproducer 1: user mstore(64, 128) in a case body is never rewritten to highWater.
#guard (repro1TupleOut.contains (.exprStmt (.call "mstore" [.lit 64, .lit 128])))

private def repro1ResetThenAlloc : List YulStmt :=
  (longLived "r1b" 14).append
    [ .exprStmt (.call "mstore" [.lit 64, .lit 128]),
      .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro1ResetOut :=
  (extractCase? 1
    (reuseAndSpillTempsDispatchedSection 12
      (mkRuntimeDispatch [] revert00 [(1, repro1ResetThenAlloc)] revert00))).getD []

-- reproducer 1b: mstore(64, 128) followed by mload(64) is not spilled.
#guard (repro1ResetOut == repro1ResetThenAlloc)

-- Negative / Reproducer 2: 256-bit wraparound addends (`2^256 - 32`, `calldataload`) and
-- unguarded or loop `mstore(64, next)` are rejected.
private def repro2WrapConst : List YulStmt :=
  (longLived "r2" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.call "add" [.ident "p", .lit (2 ^ 256 - 32)], .lit 999999]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro2DynAdd : List YulStmt :=
  (longLived "r2d" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.call "add" [.ident "p", .call "calldataload" [.lit 4]], .lit 1]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro2UnguardedBump : List YulStmt :=
  (longLived "r2u" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "mstore" [.lit 64, .call "add" [.ident "p", .lit 32]]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro2LoopAlloc : List YulStmt :=
  (longLived "r2l" 14).append
    [ .for_ [.let_ "i" (.lit 0)] (.call "lt" [.ident "i", .lit 4])
        [.assign "i" (.call "add" [.ident "i", .lit 1])]
        ((checkedAlloc "lp" "lpEnd" (.lit 32)).append
          [.exprStmt (.call "mstore" [.ident "lp", .lit 1])]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro2Out :=
  reuseAndSpillTempsDispatchedSection 12
    (mkRuntimeDispatch [] revert00
      [(1, repro2WrapConst), (2, repro2DynAdd), (3, repro2UnguardedBump), (4, repro2LoopAlloc)]
      revert00)

-- reproducer 2: wrapping constant addend is not spilled.
#guard ((extractCase? 1 repro2Out).getD [] == repro2WrapConst)

-- reproducer 2b: unbounded calldata addend is not spilled.
#guard ((extractCase? 2 repro2Out).getD [] == repro2DynAdd)

-- reproducer 2c: unguarded mstore(64, add(p, 32)) is not spilled.
#guard ((extractCase? 3 repro2Out).getD [] == repro2UnguardedBump)

-- reproducer 2d: allocation inside a for loop is not spilled.
#guard ((extractCase? 4 repro2Out).getD [] == repro2LoopAlloc)

-- Negative / Reproducer 3: observable `mem[64]` via overlapping static reads, hex literal `0x40`,
-- `mcopy`, or pointer values in non-address positions (`sstore`, `eq`).
private def repro3Return96 : List YulStmt :=
  (longLived "r3" 14).append
    [ .if_ (.call "calldataload" [.lit 4])
        [ .let_ "p" (.call "mload" [.lit 64]),
          .exprStmt (.call "mstore" [.ident "p", .lit 1]) ],
      .exprStmt (.call "return" [.lit 0, .lit 96]) ]

private def repro3Hex40 : List YulStmt :=
  (longLived "r3h" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "mstore" [.lit 0, .call "mload" [.hex 0x40]]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro3McopyFp : List YulStmt :=
  (longLived "r3m" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "mcopy" [.lit 0, .lit 64, .lit 32]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro3PtrLeak : List YulStmt :=
  (longLived "r3p" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "sstore" [.lit 0, .ident "p"]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro3Partial48 : List YulStmt :=
  (longLived "r3w" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "mstore" [.lit 48, .lit 0]),
      .exprStmt (.call "return" [.lit 0, .lit 96]) ]

private def repro3Out :=
  reuseAndSpillTempsDispatchedSection 12
    (mkRuntimeDispatch [] revert00
      [ (1, repro3Return96), (2, repro3Hex40), (3, repro3McopyFp),
        (4, repro3PtrLeak), (5, repro3Partial48) ]
      revert00)

-- reproducer 3: return(0, 96) reading unoverwritten mem[64] is not spilled.
#guard ((extractCase? 1 repro3Out).getD [] == repro3Return96)

-- reproducer 3b: mload(0x40) in value position is not spilled.
#guard ((extractCase? 2 repro3Out).getD [] == repro3Hex40)

-- reproducer 3c: mcopy from [64, 96) is not spilled.
#guard ((extractCase? 3 repro3Out).getD [] == repro3McopyFp)

-- reproducer 3d: sstore of free-pointer local is not spilled.
#guard ((extractCase? 4 repro3Out).getD [] == repro3PtrLeak)

-- reproducer 3e: partial write mstore(48, 0) before return(0, 96) is not spilled.
#guard ((extractCase? 5 repro3Out).getD [] == repro3Partial48)

-- Negative / Reproducer 4: inner `switch` inside fallback/default body, non-terminating cases,
-- `[leave, revert]`, and non-`buildSwitch` section shapes are left unchanged.
private def repro4Fallback : List YulStmt :=
  [ .let_ "buf" (.call "mload" [.lit 64]),
    .let_ "off" (.call "calldataload" [.lit 4]),
    .exprStmt (.call "mstore" [.call "add" [.ident "buf", .ident "off"], .lit 777]),
    .switch (.call "callvalue" []) [(0, longLived "fb" 14)] none,
    .exprStmt (.call "mstore" [.lit 0, .call "mload" [.call "add" [.ident "buf", .ident "off"]]]),
    .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro4Section := mkRuntimeDispatch [] repro4Fallback [(1, posAllocCase)] repro4Fallback

private def repro4Out := reuseAndSpillTempsDispatchedSection 12 repro4Section

-- reproducer 4: fallback with inner non-terminating switch is left unchanged.
#guard (repro4Out == mkRuntimeDispatch [] repro4Fallback [(1, posAllocOut)] repro4Fallback)

private def nonTerminatingCase : List YulStmt :=
  (longLived "nt" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]) ]

private def leaveBeforeRevertCase : List YulStmt :=
  (longLived "lv" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .leave,
      .exprStmt (.call "revert" [.lit 0, .lit 0]) ]

private def msizeCase : List YulStmt :=
  (longLived "ms" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .call "msize" []]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def forInitFpLeakCase : List YulStmt :=
  (longLived "fi" 14).append
    [ .for_ [.let_ "p" (.call "mload" [.lit 64])] (.lit 1) []
        [ .exprStmt (.call "mstore" [.ident "p", .lit 1]),
          .exprStmt (.call "mstore" [.lit 0, .ident "p"]),
          .exprStmt (.call "return" [.lit 0, .lit 32]) ],
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def termAndMsizeOut :=
  reuseAndSpillTempsDispatchedSection 12
    (mkRuntimeDispatch [] revert00
      [ (1, nonTerminatingCase), (2, leaveBeforeRevertCase),
        (3, msizeCase), (4, forInitFpLeakCase) ]
      revert00)

-- reproducer 4b: non-terminating dispatch case is not spilled.
#guard ((extractCase? 1 termAndMsizeOut).getD [] == nonTerminatingCase)

-- reproducer 4c: [leave, revert] does not count as terminating.
#guard ((extractCase? 2 termAndMsizeOut).getD [] == leaveBeforeRevertCase)

-- msize in a dispatch case is not spilled.
#guard ((extractCase? 3 termAndMsizeOut).getD [] == msizeCase)

-- for-init mload(64) pointer leak is not spilled.
#guard ((extractCase? 4 termAndMsizeOut).getD [] == forInitFpLeakCase)

private def trailingStmtSection : List YulStmt :=
  mixedSection.append [.exprStmt (.call "stop" [])]

-- runtime section with trailing statement after buildSwitch is left unchanged.
#guard (reuseAndSpillTempsDispatchedSection 12 trailingStmtSection ==
    trailingStmtSection)

-- Negative / Round-2 Reproducers 5 & 6: static access in `[128, 4096)` mixed with `mload(64)`
-- (static-vs-heap aliasing at `128`), and checked allocations with unbounded or near-`2^64`
-- reservation sizes (`maxFp + ub > 2^64 - 1`).
private def repro5Static128Alias : List YulStmt :=
  (longLived "r5" 14).append
    [ .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.ident "p", .lit 111]),
      .exprStmt (.call "mstore" [.lit 0, .call "mload" [.lit 128]]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro6DynSizeAlloc : List YulStmt :=
  (longLived "r6d" 14).append <|
    (checkedAlloc "p" "pEnd" (.call "calldataload" [.lit 4])).append
    [ .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro6NearU64Alloc : List YulStmt :=
  (longLived "r6c" 14).append <|
    (checkedAlloc "p" "pEnd" (.lit (2 ^ 64 - 200))).append
    [ .exprStmt (.call "mstore" [.ident "p", .lit 1]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro6CumulativeAlloc : List YulStmt :=
  (longLived "r6s" 14).append <|
    (checkedAlloc "p1" "p1End" (.lit (2 ^ 63))).append <|
    (checkedAlloc "p2" "p2End" (.lit (2 ^ 63))).append
    [ .exprStmt (.call "mstore" [.ident "p1", .lit 1]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def r2RoundOut :=
  reuseAndSpillTempsDispatchedSection 12
    (mkRuntimeDispatch [] revert00
      [ (1, repro5Static128Alias), (2, repro6DynSizeAlloc),
        (3, repro6NearU64Alloc), (4, repro6CumulativeAlloc) ]
      revert00)

-- reproducer 5: static mload(128) mixed with mload(64) heap is not spilled.
#guard ((extractCase? 1 r2RoundOut).getD [] == repro5Static128Alias)

-- reproducer 6a: checked allocation with unbounded calldata size is not spilled.
#guard ((extractCase? 2 r2RoundOut).getD [] == repro6DynSizeAlloc)

-- reproducer 6b: checked allocation with near-2^64 constant size is not spilled.
#guard ((extractCase? 3 r2RoundOut).getD [] == repro6NearU64Alloc)

-- reproducer 6c: cumulative checked allocations exceeding 2^64 - 1 are not spilled.
#guard ((extractCase? 4 r2RoundOut).getD [] == repro6CumulativeAlloc)

-- Negative / Round-3 Reproducer 7: Yul `break` / `continue` / `.exprStmt (.ident "leave")`
-- inside loops or blocks must fail closed and never count as `stmtsAlwaysTerminate`.
private def repro7BreakCase : List YulStmt :=
  (longLived "r7b" 14).append
    [ .for_ [.let_ "i" (.lit 0)] (.call "lt" [.ident "i", .lit 1])
        [.assign "i" (.call "add" [.ident "i", .lit 1])]
        [ .exprStmt (.call "mstore" [.lit 64, .lit 0]),
          .if_ (.call "calldataload" [.lit 4]) [.exprStmt (.ident "break")],
          .exprStmt (.call "revert" [.lit 0, .lit 0]) ],
      .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.call "add" [.ident "p", .lit 4096], .lit 999999]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro7ContinueCase : List YulStmt :=
  (longLived "r7c" 14).append
    [ .for_ [.let_ "i" (.lit 0)] (.call "lt" [.ident "i", .lit 2])
        [.assign "i" (.call "add" [.ident "i", .lit 1])]
        [ .if_ (.call "eq" [.ident "i", .lit 0])
            [ .exprStmt (.call "mstore" [.lit 64, .lit 0]),
              .if_ (.call "calldataload" [.lit 4]) [.exprStmt (.ident "continue")],
              .exprStmt (.call "revert" [.lit 0, .lit 0]) ] ],
      .let_ "p" (.call "mload" [.lit 64]),
      .exprStmt (.call "mstore" [.call "add" [.ident "p", .lit 4096], .lit 999999]),
      .exprStmt (.call "return" [.lit 0, .lit 32]) ]

private def repro7IdentLeaveCase : List YulStmt :=
  (longLived "r7l" 14).append
    [ .exprStmt (.call "mstore" [.lit 0, .lit 1]),
      .exprStmt (.ident "leave"),
      .exprStmt (.call "revert" [.lit 0, .lit 0]) ]

private def r3RoundOut :=
  reuseAndSpillTempsDispatchedSection 12
    (mkRuntimeDispatch [] revert00
      [(1, repro7BreakCase), (2, repro7ContinueCase), (3, repro7IdentLeaveCase)]
      revert00)

-- reproducer 7a: loop break before revert does not mask mstore(64, 0) or spill.
#guard ((extractCase? 1 r3RoundOut).getD [] == repro7BreakCase)

-- reproducer 7b: loop continue before revert does not mask mstore(64, 0) or spill.
#guard ((extractCase? 2 r3RoundOut).getD [] == repro7ContinueCase)

-- reproducer 7c: .exprStmt (.ident "leave") before revert does not count as terminating.
#guard ((extractCase? 3 r3RoundOut).getD [] == repro7IdentLeaveCase)

end Compiler.TempReuseAndLinkerTest
