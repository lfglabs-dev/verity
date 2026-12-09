import Lean
import Std.Tactic.BVDecide

/-!
Copyright (c) 2025 Thomas Marchand. Released under the MIT License.

# Fixture declarations for native-codegen, `bv_decide`, and compiler-attribute controls

Used by `scripts/UnionAxiomsControls.lean` to pin how Lean v4.36.0 represents:
1. `example` vs `theorem` `native_decide` proofs in module constants,
2. trivial vs non-trivial `bv_decide` proofs,
3. `@[implemented_by]`, `@[extern]`, and `@[csimp]` compiler-attribute escapes,
4. inductive/constructor cycles (`leanprover/lean4#15226`).
-/

namespace UnionAxiomsFixture.NativeAndAttrs

-- `example` with `native_decide` produces no module constant in `constNames`;
-- source-level hygiene must reject non-test `native_decide` examples separately.
example : (1 : Nat) + 1 = 2 := by native_decide

theorem thmNativeDecide : (2 : Nat) + 2 = 4 := by native_decide

-- Hand-written spoofs under an allowlisted `native_decide` origin name:
-- `ax_999` has non-`nativeEqTrue` type (`False`); `ax_888` even mimics the
-- `Eq.{1} Bool _ Bool.true` kernel type, yet is not referenced by
-- `thmNativeDecide.value` and must still be rejected.
axiom thmNativeDecide._native.native_decide.ax_999 : False
axiom thmNativeDecide._native.native_decide.ax_888 : Bool.false = Bool.true

theorem useSpoofedNativeFalse : False := thmNativeDecide._native.native_decide.ax_999
theorem useSpoofedNativeBool : Bool.false = Bool.true := thmNativeDecide._native.native_decide.ax_888

-- Hand-written spoofs that ARE directly referenced inside the allowlisted origin's own
-- `value.getUsedConstants`:
-- `ax_777` has `Eq.{1} Bool Bool.false Bool.true` (unsound) and is referenced by `thmSpoofRef`;
-- `ax_778` has `Eq.{1} Bool Bool.true Bool.true` (evaluates to `Bool.true`) and is referenced by
-- `thmSpoofRefTrue`, yet still has a source `axiom` declaration range (`range != selectionRange`)
-- rather than a tactic single-ref range (`range == selectionRange`) and must also be rejected.
axiom thmSpoofRef._native.native_decide.ax_777 : Bool.false = Bool.true
theorem thmSpoofRef : Bool.false = Bool.true := by
  exact thmSpoofRef._native.native_decide.ax_777

axiom thmSpoofRefTrue._native.native_decide.ax_778 : Bool.true = Bool.true
theorem thmSpoofRefTrue : (2 : Nat) + 2 = 4 := by
  have _ := thmSpoofRefTrue._native.native_decide.ax_778
  native_decide

-- Command-macro spoof: synthesizes a single-ref token (`range == selectionRange`) so an external
-- `axiom` command would pass a naive `range == selectionRange` check unless `AxiomAudit` also
-- requires the auxiliary range to lie within the allowlisted origin's own declaration span.
local elab tk:"declare_macro_spoof_ax" : command => do
  let axName := `UnionAxiomsFixture.NativeAndAttrs.thmMacroSpoof._native.native_decide.ax_779
  let boolTy := Lean.mkConst ``Bool
  let boolTrue := Lean.mkConst ``Bool.true
  let eqTrue := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.succ Lean.Level.zero]) boolTy boolTrue boolTrue
  Lean.Elab.Command.liftCoreM do
    Lean.addDecl (.axiomDecl {
      name := axName
      levelParams := []
      type := eqTrue
      isUnsafe := false
    })
    Lean.Elab.addDeclarationRangesFromSyntax axName tk

declare_macro_spoof_ax
theorem thmMacroSpoof : (2 : Nat) + 2 = 4 := by
  have _ := thmMacroSpoof._native.native_decide.ax_779
  native_decide

theorem thmBVNonTriv (x y : BitVec 32) : (x ^^^ y) ^^^ y = x := by bv_decide

def pureInc (n : Nat) : Nat := n + 1
def fastInc (n : Nat) : Nat := n + 1

@[implemented_by fastInc]
def implInc (n : Nat) : Nat := n + 1

@[extern "verity_fixture_c_sym"]
opaque externOp : Nat → Nat

@[csimp]
theorem pureInc_eq_fastInc : @pureInc = @fastInc := rfl

-- Private `native_decide` theorem (`_private.*.0.*` `Name.num` hygiene component):
-- verifies `AxiomAudit.unionCheckM` preserves `Name.num` without string round-trip corruption.
private theorem privNativeDecide : (3 : Nat) + 3 = 6 := by native_decide
theorem pubUsesPrivNativeDecide : (3 : Nat) + 3 = 6 := privNativeDecide

-- Unallowlisted `@[implemented_by]` / `@[extern]` / `@[csimp]` inside a `native_decide` cone
-- or transitive definition cone must fail closed unless explicitly allowlisted.
theorem thmNativeUsesImpl : implInc 2 = 3 := by native_decide
def usesImplInc (n : Nat) : Nat := implInc n
def usesExternOp (n : Nat) : Nat := externOp n
def usesPureIncCsimp (n : Nat) : Nat := pureInc n

-- `sorry` emits `sorryAx` in the module's constant dependencies.
set_option warn.sorry false in
theorem thmSorry : False := by sorry

axiom cycAx : Prop

inductive CycInd : Type where
  | base : CycInd
  | step : (cycAx → Prop) → CycInd → CycInd

theorem useCycInd (x : CycInd) : x = x := rfl

-- Since Lean 4.36 every inductive with several constructors gets a core-generated
-- `GenuineTag.ctorIdx` implemented by `GenuineTag.ctorIdx._impl` (`getObjTagNat`), which is not
-- a project override. A single-constructor inductive gets no core `_impl`, so a project can
-- supply its own and attach it: that spoof (a constant tag) must still be reported.
inductive GenuineTag where
  | a | b | c

inductive SpoofTag where
  | a

unsafe def SpoofTag.ctorIdx._impl : SpoofTag → Nat := fun _ => 0
attribute [implemented_by SpoofTag.ctorIdx._impl] SpoofTag.ctorIdx

-- A `Prop` inductive gets no core `ctorIdx`: a hand-written one (constant `1`) implemented by a
-- `getObjTagNat` read has a runtime value that differs from its logical one; still reported.
inductive PropSpoof : Prop where
  | a | b

def PropSpoof.ctorIdx (_ : PropSpoof) : Nat := 1
unsafe def PropSpoof.ctorIdx._impl (x : PropSpoof) : Nat := getObjTagNat x
attribute [implemented_by PropSpoof.ctorIdx._impl] PropSpoof.ctorIdx

-- With core generation disabled, a `ctorIdx` can be added by hand as `casesOn` of a constant
-- (`ConstMajor.a`) with the literal alternatives: its value is always `0`, while a
-- `getObjTagNat` implementation returns the real tag. Still reported.
set_option genCtorIdx false in
inductive ConstMajor where
  | a | b | c

local elab "declare_const_major_ctorIdx" : command => Lean.Elab.Command.liftCoreM do
  let ind := `UnionAxiomsFixture.NativeAndAttrs.ConstMajor
  let natTy := Lean.mkConst ``Nat
  let indTy := Lean.mkConst ind
  let motive := Lean.mkLambda `x .default indTy natTy
  let body := Lean.mkAppN (Lean.mkConst (ind ++ `casesOn) [Lean.Level.one])
    #[motive, Lean.mkConst (ind ++ `a), Lean.mkRawNatLit 0, Lean.mkRawNatLit 1, Lean.mkRawNatLit 2]
  Lean.addDecl (.defnDecl {
    name := ind ++ `ctorIdx
    levelParams := []
    type := Lean.mkForall `x .default indTy natTy
    value := Lean.mkLambda `x .default indTy body
    hints := .abbrev
    safety := .safe })

declare_const_major_ctorIdx
unsafe def ConstMajor.ctorIdx._impl (x : ConstMajor) : Nat := getObjTagNat x
attribute [implemented_by ConstMajor.ctorIdx._impl] ConstMajor.ctorIdx

-- A genuine core pair whose `_impl` gets an override of its own chained onto it. Nothing
-- kernel-references `_impl`, so the cone walk would never see that override: still reported.
inductive ChainedTag where
  | a | b | c

unsafe def chainedTagEvil (_ : ChainedTag) : Nat := 0
attribute [implemented_by chainedTagEvil] ChainedTag.ctorIdx._impl

end UnionAxiomsFixture.NativeAndAttrs
