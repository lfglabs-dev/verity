import AxiomAudit
import Lean.Compiler.CSimpAttr
import Lean.Compiler.ImplementedByAttr

/-!
Copyright (c) 2025 skbaek
Copyright (c) 2025 Thomas Marchand

Released under the MIT License. Derived from Jaune's `scripts/UnionAxiomsControls.lean`
with Verity multi-prefix, native-codegen, `bv_decide`, compiler-attribute, and
reverse-reachability controls.

# White-box controls of the axiom walker, run as an executable

The controls of `scripts/UnionAxiomsControls.lean` that call the walker's functions
directly (not through `#union_axioms_of_modules`). The executable
`audit-controls` loads the environment `UnionAxiomsControls` elaborates in (its
`.olean`, extensions loaded as the frontend loads them) and runs each control as a
command elaborator on it; `make lean-checks` and CI run it (`lake exe
audit-controls`) after building that module. It is silent and exits 0 when
every control holds; otherwise it prints each failing control's error and exits 1.
-/

namespace Jaune.AxiomAudit.Controls

open Lean Elab Command

/-- A compliant population passes with exactly the expected union and exactly the
module's own constants as roots. -/
def goodPopulation : CommandElabM Unit := do
  let env ← getEnv
  let (roots, mods) := moduleRoots env `UnionAxiomsFixture.Good
  match unionCheck env "Good" roots mods #["propext"] with
  | .error e => throwError "control: expected a pass, got: {e}"
  | .ok r =>
    unless r.axioms == #["propext"] && r.modules == 1 do
      throwError "control: wrong union {r.axioms} / modules {r.modules}"
    unless roots.contains `goodExt && roots.contains `GoodTree.node
        && roots.contains `goodSize && !roots.contains `badAx do
      throwError "control: unexpected roots {roots}"

/-- A reached constant absent from the environment fails and is located. -/
def absentConstant : CommandElabM Unit := do
  let env ← getEnv
  let (roots, mods) := moduleRoots env `UnionAxiomsFixture.Good
  match unionCheck env "Good" (roots.push `absentConstant) mods
      #["Classical.choice", "Quot.sound", "propext"] with
  | .ok _ => throwError "control: an absent constant was accepted"
  | .error e =>
    unless e.startsWith "#union_axioms_of_modules: Good reaches 1 constants absent from the environment, e.g. #[absentConstant]"
        && (e.splitOn "\n").contains "  absentConstant is itself a root" do
      throwError "control: unexpected failure text: {e}"

/-- Theorem-level `native_decide` and non-trivial `bv_decide` emit generated auxiliary
axioms caught by `walkMany`; `example ... := by native_decide` emits no module root;
`@[implemented_by]`, `@[extern]`, and `@[csimp]` are detectable in the environment;
and `exactAxiomsForRoots` matches per-root `walk` across inductive/constructor cycles. -/
def nativeAndAttrs : CommandElabM Unit := do
  let env ← getEnv
  let mr := moduleRoots env `UnionAxiomsFixture.NativeAndAttrs
  let roots := mr.1
  let mods := mr.2
  unless mods == 1 do
    throwError "control: expected 1 NativeAndAttrs module, got {mods}"
  unless !roots.any (fun r => (toString r).contains "_example") do
    throwError "control: unexpected example root in {roots}"
  let wm := walkMany env roots
  let axList := (wm.1.toList.map toString).toArray.qsort (· < ·)
  unless wm.2.1.isEmpty do
    throwError "control: unexpected missing constants {wm.2.1.toList}"
  unless axList.any (fun a => a.contains "thmNativeDecide._native.native_decide.ax_") do
    throwError "control: missing theorem native_decide auxiliary axiom in {axList}"
  unless axList.any (fun a => a.contains "thmBVNonTriv._native.bv_decide.ax_") do
    throwError "control: missing theorem bv_decide auxiliary axiom in {axList}"
  unless axList.contains "UnionAxiomsFixture.NativeAndAttrs.cycAx" do
    throwError "control: missing cycle axiom in {axList}"
  unless axList.contains "sorryAx" do
    throwError "control: missing sorryAx in {axList}"
  unless Lean.Compiler.getImplementedBy? env `UnionAxiomsFixture.NativeAndAttrs.implInc
      == some `UnionAxiomsFixture.NativeAndAttrs.fastInc do
    throwError "control: getImplementedBy? failed to detect @[implemented_by]"
  unless Lean.isExtern env `UnionAxiomsFixture.NativeAndAttrs.externOp do
    throwError "control: Lean.isExtern failed to detect @[extern]"
  unless (Lean.Compiler.CSimp.ext.getState env).map.contains
      `UnionAxiomsFixture.NativeAndAttrs.pureInc
      && (Lean.Compiler.CSimp.ext.getState env).thmNames.contains
        `UnionAxiomsFixture.NativeAndAttrs.pureInc_eq_fastInc do
    throwError "control: CSimp failed to detect @[csimp]"
  -- The core-generated `ctorIdx` override is exempt; a project-supplied `ctorIdx._impl` is not.
  unless (projectCompilerOverrideTags env
      `UnionAxiomsFixture.NativeAndAttrs.GenuineTag.ctorIdx).isEmpty do
    throwError "control: core-generated GenuineTag.ctorIdx override was reported"
  unless (projectCompilerOverrideTags env
      `UnionAxiomsFixture.NativeAndAttrs.SpoofTag.ctorIdx).contains "@[implemented_by]" do
    throwError "control: spoofed SpoofTag.ctorIdx._impl override was not reported"
  unless (projectCompilerOverrideTags env
      `UnionAxiomsFixture.NativeAndAttrs.PropSpoof.ctorIdx).contains "@[implemented_by]" do
    throwError "control: hand-written PropSpoof.ctorIdx override was not reported"
  unless (projectCompilerOverrideTags env
      `UnionAxiomsFixture.NativeAndAttrs.ConstMajor.ctorIdx).contains "@[implemented_by]" do
    throwError "control: constant-major ConstMajor.ctorIdx override was not reported"
  unless (projectCompilerOverrideTags env
      `UnionAxiomsFixture.NativeAndAttrs.ChainedTag.ctorIdx).contains "@[implemented_by]" do
    throwError "control: ChainedTag.ctorIdx with an override chained onto _impl was not reported"
  -- Reverse-reachability equivalence against `walk` on every fixture constant (cycles included).
  let allRoots := (moduleRootsOf env #[
    `UnionAxiomsFixture.Good,
    `UnionAxiomsFixture.Bad,
    `UnionAxiomsFixture.Dep,
    `UnionAxiomsFixture.ViaDep,
    `UnionAxiomsFixture.NativeAndAttrs
  ]).1
  let rev := exactAxiomsForRoots env allRoots
  unless rev.1.isEmpty do
    throwError "control: exactAxiomsForRoots saw missing constants {rev.1.toList}"
  for r in allRoots do
    let w := walk env r
    let wSorted := (w.1.toList.map toString).toArray.qsort (· < ·)
    let revSorted := ((rev.2.getD r #[]).map toString).qsort (· < ·)
    unless wSorted == revSorted do
      throwError "control: exactAxiomsForRoots mismatch on {r}: walk={wSorted} vs rev={revSorted}"
  -- Explicit auxiliary-origin allowlists accept real kernel-generated auxiliary axioms
  -- referenced by the allowlisted origin, and reject both foreign origins and same-origin
  -- hand-written spoof axioms (`ax_999 : False` and `ax_888 : Bool.false = Bool.true`).
  unless generatedAuxAxiomOrigin? "native_decide" "Foo.bar._native.native_decide.ax_1_1" == some "Foo.bar"
      && generatedAuxAxiomOrigin? "bv_decide" "Foo.baz._native.bv_decide.ax_1_9" == some "Foo.baz"
      && generatedAuxAxiomOrigin? "native_decide" "Foo.bar.native_decide.ax_1_1" == none
      && generatedAuxAxiomOrigin? "native_decide" "Foo.bar._native.native_decide.ax_bad" == none do
    throwError "control: generatedAuxAxiomOrigin? regression"
  let nativeRealStr? := axList.find? (fun a =>
    a.contains "thmNativeDecide._native.native_decide.ax_"
      && !a.endsWith ".ax_999" && !a.endsWith ".ax_888")
  let some nativeRealStr := nativeRealStr?
    | throwError "control: could not locate real thmNativeDecide auxiliary axiom in {axList}"
  let nativeReal := parseDottedName nativeRealStr
  let bvRealStr? := axList.find? (fun a => a.contains "thmBVNonTriv._native.bv_decide.ax_")
  let some bvRealStr := bvRealStr?
    | throwError "control: could not locate real thmBVNonTriv auxiliary axiom in {axList}"
  let bvReal := parseDottedName bvRealStr
  let spoofFalse := parseDottedName "UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide._native.native_decide.ax_999"
  let spoofBool := parseDottedName "UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide._native.native_decide.ax_888"
  let spoofRefFalse := parseDottedName "UnionAxiomsFixture.NativeAndAttrs.thmSpoofRef._native.native_decide.ax_777"
  let spoofRefTrue := parseDottedName "UnionAxiomsFixture.NativeAndAttrs.thmSpoofRefTrue._native.native_decide.ax_778"
  let spoofMacro := parseDottedName "UnionAxiomsFixture.NativeAndAttrs.thmMacroSpoof._native.native_decide.ax_779"
  let foreignSpoof := parseDottedName "Spoof.other._native.native_decide.ax_1_1"
  let allowedNative := #[
    "UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide",
    "UnionAxiomsFixture.NativeAndAttrs.thmSpoofRef",
    "UnionAxiomsFixture.NativeAndAttrs.thmSpoofRefTrue",
    "UnionAxiomsFixture.NativeAndAttrs.thmMacroSpoof"
  ]
  let allowedBv := #["UnionAxiomsFixture.NativeAndAttrs.thmBVNonTriv"]
  unless isAllowedUnionAxiom env #["propext"] allowedNative #[] nativeReal
      && isAllowedUnionAxiom env #["propext"] #[] allowedBv bvReal
      && !isAllowedUnionAxiom env #["propext"] #[] #[] nativeReal
      && !isAllowedUnionAxiom env #["propext"] #[] #[] bvReal
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] spoofFalse
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] spoofBool
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] spoofRefFalse
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] spoofRefTrue
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] spoofMacro
      && !isAllowedUnionAxiom env #["propext"] allowedNative #[] foreignSpoof do
    throwError "control: isAllowedUnionAxiom kernel-authenticated origin allowlist regression"
  unless (← isAllowedUnionAxiomM env #["propext"] allowedNative #[] nativeReal)
      && (← isAllowedUnionAxiomM env #["propext"] #[] allowedBv bvReal)
      && !(← isAllowedUnionAxiomM env #["propext"] allowedNative #[] spoofRefFalse)
      && !(← isAllowedUnionAxiomM env #["propext"] allowedNative #[] spoofRefTrue)
      && !(← isAllowedUnionAxiomM env #["propext"] allowedNative #[] spoofMacro) do
    throwError "control: isAllowedUnionAxiomM nativeEqTrue re-evaluation regression"
  -- `unionCheckM` and `reportPrintAxiomsForRootsM` accept `thmNativeDecide` when its origin is
  -- allowlisted, and reject every spoof user — including `thmSpoofRef` (`Bool.false = Bool.true`
  -- directly referenced by the allowlisted origin), `thmSpoofRefTrue` (`Bool.true = Bool.true`
  -- directly referenced alongside a real `native_decide`), and `thmMacroSpoof` (external
  -- single-token command-macro spoof).
  match (← unionCheckM env "NativeRealOnly" #[`UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide] 1
      #["propext", "Lean.ofReduceBool", "Lean.trustCompiler"] allowedNative #[]) with
  | .error e => throwError "control: real allowlisted native_decide theorem was rejected: {e}"
  | .ok _ => pure ()
  match (← reportPrintAxiomsForRootsM env #[`UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide]
      (some #["propext", "Lean.ofReduceBool", "Lean.trustCompiler"]) allowedNative #[]) with
  | .error e => throwError "control: reportPrintAxiomsForRootsM rejected real allowlisted theorem: {e}"
  | .ok _ => pure ()
  for spoofUser in #[
    `UnionAxiomsFixture.NativeAndAttrs.useSpoofedNativeFalse,
    `UnionAxiomsFixture.NativeAndAttrs.useSpoofedNativeBool,
    `UnionAxiomsFixture.NativeAndAttrs.thmSpoofRef,
    `UnionAxiomsFixture.NativeAndAttrs.thmSpoofRefTrue,
    `UnionAxiomsFixture.NativeAndAttrs.thmMacroSpoof
  ] do
    match (← unionCheckM env "SpoofCheck" #[spoofUser] 1
        #["propext", "Lean.ofReduceBool", "Lean.trustCompiler"] allowedNative #[]) with
    | .ok _ => throwError "control: unionCheckM accepted spoofed auxiliary axiom via {spoofUser}"
    | .error _ => pure ()
    match (← reportPrintAxiomsForRootsM env #[spoofUser]
        (some #["propext", "Lean.ofReduceBool", "Lean.trustCompiler"]) allowedNative #[]) with
    | .ok _ => throwError "control: reportPrintAxiomsForRootsM accepted spoofed auxiliary axiom via {spoofUser}"
    | .error _ => pure ()
  -- Private `native_decide` theorem (`_private.*.0.*` `Name.num`) passes when its exact private
  -- origin is allowlisted (no `parseDottedName` `Name.num` corruption) and fails when omitted.
  let privRoots := (walkMany env #[`UnionAxiomsFixture.NativeAndAttrs.pubUsesPrivNativeDecide]).1.toList
  let some privAux := privRoots.find? (fun a => (toString a).contains "privNativeDecide._native.native_decide.ax_")
    | throwError "control: missing private native_decide aux axiom in {privRoots}"
  let some (privOrigStr) := generatedAuxAxiomOrigin? "native_decide" (toString privAux)
    | throwError "control: could not extract private native_decide origin from {privAux}"
  match (← unionCheckM env "PrivNativeOk" #[`UnionAxiomsFixture.NativeAndAttrs.pubUsesPrivNativeDecide] 1
      #["propext"] #[privOrigStr] #[]) with
  | .error e => throwError "control: allowlisted private native_decide theorem was rejected: {e}"
  | .ok _ => pure ()
  match (← unionCheckM env "PrivNativeReject" #[`UnionAxiomsFixture.NativeAndAttrs.pubUsesPrivNativeDecide] 1
      #["propext"] #[] #[]) with
  | .ok _ => throwError "control: unallowlisted private native_decide theorem was accepted"
  | .error _ => pure ()
  -- Unallowlisted project compiler overrides (`@[implemented_by]`, `@[extern]`, `@[csimp]`) are
  -- rejected across transitive walk cones and `native_decide` LHS cones, and accepted only when
  -- explicitly allowlisted.
  let nativeImplAllowed := #["UnionAxiomsFixture.NativeAndAttrs.thmNativeUsesImpl"]
  match (← unionCheckM env "NativeImplReject" #[`UnionAxiomsFixture.NativeAndAttrs.thmNativeUsesImpl] 1
      #["propext"] nativeImplAllowed #[] #[]) with
  | .ok _ => throwError "control: native_decide cone with unallowlisted @[implemented_by] was accepted"
  | .error _ => pure ()
  match (← unionCheckM env "NativeImplAllow" #[`UnionAxiomsFixture.NativeAndAttrs.thmNativeUsesImpl] 1
      #["propext"] nativeImplAllowed #[] #["UnionAxiomsFixture.NativeAndAttrs.implInc"]) with
  | .error e => throwError "control: native_decide cone with allowlisted @[implemented_by] was rejected: {e}"
  | .ok _ => pure ()
  for overrideRoot in #[
    `UnionAxiomsFixture.NativeAndAttrs.usesImplInc,
    `UnionAxiomsFixture.NativeAndAttrs.usesExternOp,
    `UnionAxiomsFixture.NativeAndAttrs.usesPureIncCsimp
  ] do
    match (← unionCheckM env "OverrideConeReject" #[overrideRoot] 1 #["propext"] #[] #[] #[]) with
    | .ok _ => throwError "control: transitive compiler override cone was accepted for {overrideRoot}"
    | .error _ => pure ()
    match (← reportPrintAxiomsForRootsM env #[overrideRoot] (some #["propext"]) #[] #[] #[]) with
    | .ok _ => throwError "control: reportPrintAxiomsForRootsM accepted compiler override cone for {overrideRoot}"
    | .error _ => pure ()

/-- Every fixture constant the controls name. Each must exist, as the double-backtick
names of the former in-file controls had to resolve at elaboration time: otherwise a
renamed fixture would turn an expected rejection into a vacuous one. -/
def quotedFixtureNames : List Name := [
  `badAx,
  `goodExt,
  `goodSize,
  `GoodTree.node,
  `UnionAxiomsFixture.NativeAndAttrs.externOp,
  `UnionAxiomsFixture.NativeAndAttrs.fastInc,
  `UnionAxiomsFixture.NativeAndAttrs.implInc,
  `UnionAxiomsFixture.NativeAndAttrs.pubUsesPrivNativeDecide,
  `UnionAxiomsFixture.NativeAndAttrs.pureInc,
  `UnionAxiomsFixture.NativeAndAttrs.pureInc_eq_fastInc,
  `UnionAxiomsFixture.NativeAndAttrs.thmMacroSpoof,
  `UnionAxiomsFixture.NativeAndAttrs.thmNativeDecide,
  `UnionAxiomsFixture.NativeAndAttrs.thmNativeUsesImpl,
  `UnionAxiomsFixture.NativeAndAttrs.thmSpoofRef,
  `UnionAxiomsFixture.NativeAndAttrs.thmSpoofRefTrue,
  `UnionAxiomsFixture.NativeAndAttrs.usesExternOp,
  `UnionAxiomsFixture.NativeAndAttrs.usesImplInc,
  `UnionAxiomsFixture.NativeAndAttrs.useSpoofedNativeBool,
  `UnionAxiomsFixture.NativeAndAttrs.useSpoofedNativeFalse,
  `UnionAxiomsFixture.NativeAndAttrs.usesPureIncCsimp
]

/-- The quoted fixture names exist. -/
def fixtureNamesExist : CommandElabM Unit := do
  for n in quotedFixtureNames do
    unless (← getEnv).contains n do throwError "unknown constant '{n}'"

/-- The controls, by name, in their order in `UnionAxiomsControls.lean`. -/
def all : List (String × CommandElabM Unit) :=
  [("fixture names", fixtureNamesExist), ("good population", goodPopulation),
   ("absent constant", absentConstant), ("native and attributes", nativeAndAttrs)]

/-- Runs every control on `env`, each on its own (a failure does not skip the next),
printing each failure. Returns whether all held. -/
def runAll (env : Environment) : IO Bool := do
  let mut ok := true
  for (name, control) in all do
    let ctx : Core.Context := { fileName := "<audit-controls>", fileMap := default }
    let st : Core.State := { env }
    try
      discard <| (liftCommandElabM control).toIO ctx st
    catch e =>
      IO.eprintln s!"audit-controls: {name}: {e}"
      ok := false
  return ok

end Jaune.AxiomAudit.Controls

/-- Loads `UnionAxiomsControls` as the frontend does and runs the controls on it. -/
unsafe def main : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let env ← Lean.importModules #[{ module := `UnionAxiomsControls }] {} (loadExts := true)
  return if ← Jaune.AxiomAudit.Controls.runAll env then 0 else 1
