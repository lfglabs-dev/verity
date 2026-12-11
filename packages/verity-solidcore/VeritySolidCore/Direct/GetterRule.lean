import VeritySolidCore.Direct.StmtRules2

/-!
# The ERC-7201 getter prelude

The importer inlines a storage-namespace getter (`assembly { $.slot := C }`): the model binds
the root slot as a constant, `raw := C`. SolidCore's lowering keeps the getter as an internal
function and calls it: `storageAlias r …; captureReturn [r] (internalCall [r] g []);
storageAliasFrom h r` (`Core.getterPrelude`), after which `h` holds the pointer
`storageSlotRef C layout`. `stmtListOK_getter` relates the two and extends the scope with the
constant and the pointer for the rest of the block, which must not fall through (the scope of
`h` ends with the block).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-- The scope after a getter prelude. -/
def DScope.withRoot (S : DScope) (raw h : String) (slot : Nat) (lay : StorageLayout) : DScope :=
  { S with ptrs := ⟨h, slot, lay, none⟩ :: S.ptrs, consts := (raw, .lit slot) :: S.consts }

theorem lookup_afterGetter {rt : Runtime} {r h x : String} {slot : Word} {lay : StorageLayout}
    {f : Frame} {rest : LocalEnv} (hloc : rt.locals = f :: rest) (hr : r ≠ x) (hh : h ≠ x) :
    (afterGetter rt r h slot lay f rest).lookupLocal? x = rt.lookupLocal? x := by
  simp [afterGetter, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hloc, hr, hh]

theorem mem_mnames_const {S : DScope} {k : String × EnvW} (hk : k ∈ S.consts) : k.1 ∈ S.mnames :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))

/-- The relation in the extended scope, right after the two preludes. -/
theorem SRel.withRoot {d0 d : DenoteState} {rt : Runtime} {raw r h : String} {C : Nat}
    {lay : StorageLayout} {f : Frame} {rest : LocalEnv} (hR : SRel X S d0 d rt)
    (hloc : rt.locals = f :: rest) (hraw : raw ∉ S.mnames) (hr : r ∉ S.cnames)
    (hh : h ∉ S.cnames) (hC : C < 2 ^ 256) :
    SRel X (S.withRoot raw h C lay) d0 { d with bindings := bindValue d.bindings raw C }
      (afterGetter rt r h C lay f rest) := by
  have hR1 := hR.bind C hraw
  have hne : ∀ x ∈ S.cnames, r ≠ x ∧ h ≠ x := fun x hx =>
    ⟨fun e => hr (e ▸ hx), fun e => hh (e ▸ hx)⟩
  refine ⟨hR1.storage, fun l hl => ?_, fun p hp => ?_, fun k hk => ?_, fun e he => ?_, hR1.env,
    hR1.ctxEnv, hR1.errors, by simp [afterGetter], fun c hc => ?_, fun x hx => ?_, hR1.imm,
    hR1.logs, hR1.fmp, hR1.cleanBool, hR1.smallArr⟩
  · obtain ⟨h1, h2⟩ := hne _ (mem_cnames_local hl)
    rw [lookup_afterGetter hloc h1 h2]; exact hR1.locals l hl
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨by simp [afterGetter, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
        PtrLink.slotAt], hC⟩
    · obtain ⟨h1, h2⟩ := hne _ (mem_cnames_ptr hp)
      rw [lookup_afterGetter hloc h1 h2]; exact hR1.ptrs p hp
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact lookupValue_bindValue_eq _ _ _
    · exact hR1.consts k hk
  · obtain ⟨h1, h2⟩ := hne _ (mem_cnames_env he)
    rw [lookup_afterGetter hloc h1 h2]; exact hR1.envs e he
  · obtain ⟨h1, h2⟩ := hne _ (mem_cnames_ref hc)
    rw [lookup_afterGetter hloc h1 h2]; exact hR1.refs c hc
  · obtain ⟨h1, h2⟩ := hne _ (mem_cnames_fb hx)
    rw [lookup_afterGetter hloc h1 h2]; exact hR1.fb x hx

theorem shape_afterGetter {rt : Runtime} {r h : String} {slot : Word} {lay : StorageLayout}
    {f : Frame} {rest : LocalEnv} (hloc : rt.locals = f :: rest) :
    Shape [r, h] rt.locals (afterGetter rt r h slot lay f rest).locals := by
  refine ⟨by simp [afterGetter, hloc], fun i c hi hn => ?_⟩
  rw [hloc] at hn
  cases i with
  | zero =>
      have hc := hi rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
      simp only [frameLookup_cons_zero] at hn
      simp [afterGetter, frameLookup_cons_zero, Frame.lookup?, Ne.symm hc.1, Ne.symm hc.2, hn]
  | succ i => simpa [afterGetter, frameLookup_cons_succ] using hn

theorem declsOfList_getter (g r h : String) (ss : List CStmt) :
    declsOfList (getterPrelude g r h ++ ss) = [r, h] ++ declsOfList ss := by
  simp [declsOfList, getterPrelude, declsOf]

/-- **Getter prelude**, then the rest of the list in the extended scope. -/
theorem stmtListOK_getter {S' : DScope} {ft rv : Bool} {md : Mode} {raw g r h : String}
    {C : Nat} {G : InternalFunction} {lay : StorageLayout} {ms : List MStmt} {ss : List CStmt}
    (hC : C < 2 ^ 256) (hg : X.table.lookup? g = some G) (hG : IsSlotGetter G C lay)
    (hraw : raw ∉ S.mnames) (hr : r ∉ S.cnames) (hh : h ∉ S.cnames)
    (hrest : StmtListOK X (S.withRoot raw h C lay) S' ft rv md ms ss) :
    StmtListOK X S S' ft rv md (.letVar raw (.literal C) :: ms) (getterPrelude g r h ++ ss) := by
  intro d0 d rt hR
  obtain ⟨f, rest, hloc⟩ : ∃ f rest, rt.locals = f :: rest := by
    cases hl : rt.locals with
    | nil => exact absurd hl hR.frames
    | cons f rest => exact ⟨f, rest, rfl⟩
  obtain ⟨r', he, ho⟩ := hrest d0 _ _ (hR.withRoot (C := C) (lay := lay) hloc hraw hr hh hC)
  refine ⟨r', stmtListEvals_getterPrelude hloc hg hG he, ?_⟩
  rw [execStmtList_cons, exec_letVar (eval_literal C), wordNormalize_eq_of_lt hC,
    declsOfList_getter]
  exact OutRel.seq (d1 := d) (shape_afterGetter hloc) ho

end VeritySolidCore.Direct
