-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemProd
import VscExt.CertW

/-!
# Memory-struct state relation and statement rules (`VscExt.MemStruct`)

Extends the byte-level judgment `StmtOKAE` with a flat value-field memory-struct scope `M`
(`MemLinkSpec`, `MemLinkAt`, `MRel`, `SRelM`, `OutRelM`, `StmtOKM`, `StmtListOKM`) and proves
soundness of:
* `StmtOKM.toStmtOKAE`: forgetting `M` when starting from `M = []` recovers `StmtOKAE` verbatim;
* `stmtOKM_liftW`: lifting ANY `StmtOKAE` (all v1–v6 `StW` rules) across live memory links via
  `frameS` (L1 + L2 + L3) and `asgL` (L4);
* `stmtOKM_memDecl_empty` / `stmtOKM_memDecl_zeros`: fresh flat struct declaration (unfrozen);
* `stmtOKM_memAlias_share` / `stmtOKM_memAlias_copy`: alias declaration (freezes BOTH names);
* `stmtOKM_memAssignAlias`: whole-struct alias assignment (freezes BOTH names);
* `stmtOKM_memLocalizeNoop`: `memoryLocalize` on an existing `memoryRef` link (no-op);
* `stmtOKM_memFieldRead`: read-hoisting `varDecl ty t (some (index (var x) (word i)))` (with
  optional `uintCleanup`) into `S.locals`;
* `stmtOKM_memFieldWrite`: in-place field write `assign (index (var x) (word i)) e`, ONLY on an
  UNFROZEN link (guaranteed disjoint from every other live link by `MRel`);
* container rules (`stmtOKM_block`, `stmtListOKM_nil`, `stmtListOKM_cons`, `stmtOKM_captureVoid`).
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## Declared names (including `memoryVarDecl`) -/

/-- SolidCore names declared in the current head frame, extending library `declsOf` with
    `memoryVarDecl`. -/
def declsOfM : CStmt → List String
  | .varDecl _ x _ => [x]
  | .memoryVarDecl _ x _ => [x]
  | .storageAlias x _ => [x]
  | .storageAliasFrom x _ => [x]
  | .storageAliasFromPath x _ _ => [x]
  | .ifElse _ t e => declsOfM t ++ declsOfM e
  | _ => []

def declsOfListM (ss : List CStmt) : List String := ss.flatMap declsOfM

theorem declsOf_sub_declsOfM : ∀ (s : CStmt) (x : String), x ∈ declsOf s → x ∈ declsOfM s
  | .ifElse _ t e, x, h => by
      simp only [declsOf, declsOfM, List.mem_append] at h ⊢
      exact h.imp (declsOf_sub_declsOfM t x) (declsOf_sub_declsOfM e x)
  | .varDecl _ _ _, _, h | .storageAlias _ _, _, h
  | .storageAliasFrom _ _, _, h | .storageAliasFromPath _ _ _, _, h => h
  | s, _, h => by
      cases s <;> simp [declsOf, declsOfM] at h ⊢
      · exact h
      · exact h
      · exact h
      · exact h
      · exact h.imp (declsOf_sub_declsOfM _ _) (declsOf_sub_declsOfM _ _)

/-! ## Memory-struct links and semantic relation (`MRel`, `SRelM`, `StmtOKM`) -/

/-- One scalar field of a flat memory struct: either constant 0 (`m = none`) or model local
    `some name`, with range bound `< 2 ^ bits`. -/
structure MemField where
  m : Option String
  bits : Nat
  deriving Repr

/-- The model word value of a `MemField`. -/
def MemField.val (d : DenoteState) (f : MemField) : Nat :=
  match f.m with
  | none => 0
  | some name => lookupValue d.bindings name

/-- A flat value-field memory-struct link in scope. -/
structure MemLinkSpec where
  c : String
  fields : List MemField
  frozen : Bool := false
  deriving Repr

def MemLinkSpec.mnames (l : MemLinkSpec) : List String := l.fields.filterMap (·.m)
def memCnames (M : List MemLinkSpec) : List String := M.map (·.c)
def memMnames (M : List MemLinkSpec) : List String := M.flatMap (·.mnames)
def memFind? (M : List MemLinkSpec) (c : String) : Option MemLinkSpec := M.find? (·.c == c)
def memFreeze (M : List MemLinkSpec) (c : String) : List MemLinkSpec :=
  M.map fun l => if l.c == c then { l with frozen := true } else l
def memReplace (M : List MemLinkSpec) (c : String) (l' : MemLinkSpec) : List MemLinkSpec :=
  M.map fun l => if l.c == c then l' else l
def memFilterC (M : List MemLinkSpec) (ds : List String) : List MemLinkSpec :=
  M.filter fun l => !ds.contains l.c

/-- Object-level agreement for one flat memory-struct link at memory id `id`. -/
def MemLinkAt (d : DenoteState) (rt : Runtime) (l : MemLinkSpec) (id : Nat) : Prop :=
  id < rt.nextMemory ∧
  rt.lookupLocal? l.c = some (.memoryRef id) ∧
  rt.loadMemory? id = some (.tuple (l.fields.map fun f => Value.word (f.val d))) ∧
  ∀ f ∈ l.fields, f.val d < 2 ^ f.bits ∧ f.bits ≤ 256

/-- **Semantic memory-struct scope invariant**:
    1. Distinct SolidCore local names (`Nodup`);
    2. Every link `l ∈ M` satisfies `MemLinkAt d rt l id`;
    3. **Unfrozen uniqueness (caller-side aliasing guard)**: if `l₁ ∈ M` is unfrozen (`frozen = false`),
       its memory object id is distinct from every other live link `l₂ ∈ M` (`l₁.c ≠ l₂.c`). -/
def MRel (M : List MemLinkSpec) (d : DenoteState) (rt : Runtime) : Prop :=
  (M.map (·.c)).Nodup ∧
  (∀ l ∈ M, ∃ id, MemLinkAt d rt l id) ∧
  (∀ l₁ ∈ M, ∀ l₂ ∈ M, ∀ id₁ id₂,
    l₁.c ≠ l₂.c → l₁.frozen = false →
    rt.lookupLocal? l₁.c = some (.memoryRef id₁) →
    rt.lookupLocal? l₂.c = some (.memoryRef id₂) → id₁ ≠ id₂)

/-- Byte-level state relation extended with flat memory-struct links `M`. -/
def SRelM (X : DCtx) (A : Adv) (gas cap : Nat) (noAlias sv : List String)
    (S : DScope) (M : List MemLinkSpec) (d0 d : DenoteState) (rt : Runtime) : Prop :=
  SRelEA X A gas cap noAlias sv S d0 d rt ∧ MRel M d rt

/-- Byte-level outcome relation extended with `MRel M'` on fall-through. -/
def OutRelM (X : DCtx) (A : Adv) (gas cap' : Nat) (keepE : Bool) (noAlias sv : List String)
    (S' : DScope) (M' : List MemLinkSpec) (d0 : DenoteState) (ds : List String)
    (ft rv : Bool) (md : Mode) (rt : Runtime) (o : StmtOutcome) (r : Result) : Prop :=
  OutRelEA X A gas cap' keepE noAlias sv S' d0 ds ft rv md rt o r ∧
  (match o, r with | .continue d', .normal rt' => MRel M' d' rt' | _, _ => True)

/-- Byte-level statement judgment with memory-struct scope `M → M'`. -/
def StmtOKM (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool)
    (cap cap' : Nat) (noAlias sv : List String) (S : DScope) (M : List MemLinkSpec)
    (S' : DScope) (M' : List MemLinkSpec) (ft rv : Bool) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (s : CStmt) : Prop :=
  ∀ d0 d rt, SRelM X A gas cap noAlias sv S M d0 d rt →
    ∃ r, StmtEvalsA ans X.table X.ctx rt s r ∧
      OutRelM X A gas cap' keepE noAlias sv S' M' d0 (declsOfM s) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

/-- Byte-level statement-list judgment with memory-struct scope `M → M'`. -/
def StmtListOKM (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool)
    (cap cap' : Nat) (noAlias sv : List String) (S : DScope) (M : List MemLinkSpec)
    (S' : DScope) (M' : List MemLinkSpec) (ft rv : Bool) (md : Mode)
    (ms : List VeritySolidCore.Direct.MStmt) (cs : List CStmt) : Prop :=
  ∀ d0 d rt, SRelM X A gas cap noAlias sv S M d0 d rt →
    ∃ r, StmtListEvalsA ans X.table X.ctx rt cs r ∧
      OutRelM X A gas cap' keepE noAlias sv S' M' d0 (declsOfListM cs) ft rv md rt
        (execStmtList X.oracle X.fields d ms) r

theorem MRel.nil (d : DenoteState) (rt : Runtime) : MRel [] d rt :=
  ⟨List.nodup_nil, nofun, nofun⟩

/-- **Top-level bridge to `StmtOKAE`**: starting from `M = []` on a statement with
    `declsOfM s = declsOf s` (e.g. any `.block` or `.captureReturn`), `StmtOKM` implies `StmtOKAE`
    with ZERO extra hypotheses. -/
theorem StmtOKM.toStmtOKAE {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String} {S S' : DScope} {M' : List MemLinkSpec}
    {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {s : CStmt}
    (hd : declsOfM s = declsOf s)
    (h : StmtOKM X A gas ans keepE cap cap' noAlias sv S [] S' M' ft rv md ms s) :
    StmtOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md ms s := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, _⟩ := h d0 d rt ⟨hR, MRel.nil d rt⟩
  exact ⟨r, hev, hd ▸ ho⟩

/-! ## `MRel` algebra and `SRelEA` helpers -/

theorem MRel.frame {M : List MemLinkSpec} {d d' : DenoteState} {rt rt' : Runtime}
    (hM : MRel M d rt) (hmf : MemFrame rt rt')
    (hlk : ∀ l ∈ M, rt'.lookupLocal? l.c = rt.lookupLocal? l.c)
    (hval : ∀ l ∈ M, ∀ f ∈ l.fields, f.val d' = f.val d) : MRel M d' rt' := by
  refine ⟨hM.1, fun l hl => ?_, fun l₁ h1 l₂ h2 id₁ id₂ hne hfr k1 k2 => ?_⟩
  · obtain ⟨id, hlt, hlu, hld, hb⟩ := hM.2.1 l hl
    refine ⟨id, Nat.lt_of_lt_of_le hlt hmf.1, (hlk l hl).trans hlu, (hmf.2 id hlt).trans ?_, ?_⟩
    · rw [hld]; congr 1; exact congrArg Value.tuple (List.map_congr_left fun f hf => by rw [hval l hl f hf])
    · intro f hf; rw [hval l hl f hf]; exact hb f hf
  · exact hM.2.2 l₁ h1 l₂ h2 id₁ id₂ hne hfr ((hlk l₁ h1).symm.trans k1) ((hlk l₂ h2).symm.trans k2)

theorem MRel.pushScope {M : List MemLinkSpec} {d : DenoteState} {rt : Runtime}
    (hM : MRel M d rt) : MRel M d rt.pushScope :=
  hM.frame (MemFrame.of_eq rfl rfl)
    (fun _ _ => by simp [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (fun _ _ _ _ => rfl)

theorem MRel.filter {M : List MemLinkSpec} {d : DenoteState} {rt : Runtime}
    (hM : MRel M d rt) (p : MemLinkSpec → Bool) : MRel (M.filter p) d rt := by
  refine ⟨?_, fun l hl => hM.2.1 l (List.mem_filter.mp hl).1,
    fun l₁ h1 l₂ h2 id₁ id₂ => hM.2.2 l₁ (List.mem_filter.mp h1).1 l₂ (List.mem_filter.mp h2).1 id₁ id₂⟩
  have hnd := hM.1; clear hM
  induction M with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.filter_cons]; split
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => hnd.1 (by
          obtain ⟨x, hx, he⟩ := List.mem_map.mp hm
          exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, he⟩), ih hnd.2⟩
      · exact ih hnd.2

theorem MRel.popScope {M : List MemLinkSpec} {d : DenoteState} {rt rt' : Runtime} {D : List String}
    (hM : MRel M d rt') (hsh : Shape D rt.pushScope.locals rt'.locals) :
    MRel (memFilterC M D) d rt'.popScope := by
  have hF := hM.filter (fun l => !D.contains l.c)
  refine hF.frame (MemFrame.of_eq rfl rfl) (fun l hl => ?_) (fun _ _ _ _ => rfl)
  have hnotD : l.c ∉ D := not_mem_of_contains_false (by simpa using (List.mem_filter.mp hl).2)
  have h0 : frameLookup rt'.locals 0 l.c = none :=
    hsh.2 0 l.c (fun _ => hnotD) (by simp [Runtime.pushScope, frameLookup, Frame.lookup?])
  cases hL : rt'.locals with
  | nil => simp [Runtime.popScope, Runtime.lookupLocal?, hL]
  | cons f rest =>
      rw [hL] at h0; simp only [frameLookup_cons_zero] at h0
      simp [Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, hL, h0]

theorem memField_val_of_not_asg {oracle : DenoteOracle} {fields : List Field} {d d' : DenoteState}
    {ms : List VeritySolidCore.Direct.MStmt} {M : List MemLinkSpec}
    (hx : execStmtList oracle fields d ms = .continue d')
    (hl4 : (memMnames M).all (fun m => !(asgL ms).contains m) = true) :
    ∀ l ∈ M, ∀ f ∈ l.fields, f.val d' = f.val d := by
  intro l hl f hf
  cases hm : f.m with
  | none => simp [MemField.val, hm]
  | some name =>
      simp only [MemField.val, hm]
      have hmem : name ∈ memMnames M :=
        List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hm⟩⟩
      have hna := List.all_eq_true.mp hl4 name hmem
      exact l4_field_kept hx (by simpa using hna)

theorem noAlias_declare_nonRef {noAlias : List String} {rt : Runtime} {x : String} {v : Value}
    (hv : NotStorageRefVal v) (h : NoStorageAliasIn (fun y => noAlias.contains y = true) rt.locals) :
    NoStorageAliasIn (fun y => noAlias.contains y = true) (rt.declareLocal x v).locals := by
  cases hl : rt.locals with
  | nil =>
      intro f hf kv hkv _; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      subst hf; simp at hkv; subst hkv; exact hv
  | cons f0 fs =>
      intro f hf kv hkv hx; simp [Runtime.declareLocal, LocalEnv.declare, hl] at hf
      rcases hf with rfl | hfs
      · rcases List.mem_cons.mp hkv with rfl | hkv'
        · exact hv
        · exact h f0 (hl ▸ List.mem_cons_self) kv hkv' hx
      · exact h f (hl ▸ List.mem_cons_of_mem _ hfs) kv hkv hx

theorem noAlias_assign_nonRef {noAlias : List String} {x : String} {v : Value}
    (hv : NotStorageRefVal v) :
    ∀ {L L' : LocalEnv}, LocalEnv.assign? L x v = some L' →
      NoStorageAliasIn (fun y => noAlias.contains y = true) L →
      NoStorageAliasIn (fun y => noAlias.contains y = true) L'
  | [], _, ha, _ => by simp [LocalEnv.assign?] at ha
  | f :: fs, _, ha, h => by
      simp only [LocalEnv.assign?] at ha
      cases hf : Frame.assign? f x v with
      | some f' =>
          simp only [hf] at ha; cases ha; intro g hg kv hkv hy
          rcases List.mem_cons.mp hg with rfl | hgs
          · exact frame_assign_na hv hf hkv (fun h0 => h f List.mem_cons_self kv h0 hy)
          · exact h g (List.mem_cons_of_mem _ hgs) kv hkv hy
      | none =>
          simp only [hf] at ha; split at ha <;> cases ha; rename_i L2 hL2
          intro g hg kv hkv hy; rcases List.mem_cons.mp hg with rfl | hgs
          · exact h _ List.mem_cons_self kv hkv hy
          · exact noAlias_assign_nonRef hv hL2 (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) g hgs kv hkv hy
where
  frame_assign_na {f f' : Frame} {kv : String × Value} (hv : NotStorageRefVal v)
      (hf : Frame.assign? f x v = some f') (hkv : kv ∈ f') (h0 : kv ∈ f → NotStorageRefVal kv.2) :
      NotStorageRefVal kv.2 := by
    induction f generalizing f' with
    | nil => simp [Frame.assign?] at hf
    | cons p rest ih =>
        simp only [Frame.assign?] at hf; split at hf
        · cases hf; rcases List.mem_cons.mp hkv with rfl | hr
          · exact hv
          · exact h0 (List.mem_cons_of_mem _ hr)
        · split at hf <;> cases hf; rename_i u hu
          rcases List.mem_cons.mp hkv with rfl | hr
          · exact h0 List.mem_cons_self
          · exact ih hu hr (fun hm => h0 (List.mem_cons_of_mem _ hm))

theorem sRelEA_bind_fresh {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias sv : List String}
    {S : DScope} {d0 d : DenoteState} {rt : Runtime} {x : String} {v : Nat}
    (hR : SRelEA X A gas cap noAlias sv S d0 d rt) (hxS : x ∉ S.mnames) (hxsv : x ∉ sv) :
    SRelEA X A gas cap noAlias sv S d0 { d with bindings := bindValue d.bindings x v } rt := by
  refine ⟨⟨hR.base.srel.bind v hxS, hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv,
    hR.base.gasEq, hR.base.coh, hR.base.fmp⟩, fun s hs => ?_, hR.naOK, hR.code256⟩
  have hne : s ≠ x := fun e => hxsv (e ▸ hs)
  simpa [lookupValue_bindValue_ne _ _ hne] using hR.svOK s hs

theorem sRelEA_relocal {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias sv : List String}
    {S : DScope} {d0 d : DenoteState} {rt rt' : Runtime}
    (hR : SRelEA X A gas cap noAlias sv S d0 d rt)
    (hlk : ∀ c ∈ S.cnames, rt'.lookupLocal? c = rt.lookupLocal? c)
    (hst : rt'.state = rt.state) (hne : rt'.locals ≠ [])
    (hna : NoStorageAliasIn (fun y => noAlias.contains y = true) rt'.locals) :
    SRelEA X A gas cap noAlias sv S d0 d rt' :=
  ⟨⟨hR.base.srel.relocal hlk hst hne, hst ▸ hR.base.wf, hst ▸ hR.base.wr, hst ▸ hR.base.seedCode,
    hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩, hR.svOK, hna, hR.code256⟩

/-! ## Rule 1: Lifting any v1–v6 `StmtOKAE` across live memory links (L1+L2+L3+L4) -/

/-- **L1+L2+L3+L4 frame lift**: any certified `StmtOKAE` statement whose SolidCore side passes
    `frameS` protecting `memCnames M ++ sp` (with `sp ⊆ S.ptrs`) and whose model side does not
    assign any live link's field local (`asgL ms`) lifts to `StmtOKM`, keeping `M` unchanged. -/
theorem stmtOKM_liftW {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv sp : List String} {S S' : DScope} {M : List MemLinkSpec}
    {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {cs : CStmt}
    (h : StmtOKAE X A gas ans keepE cap cap' noAlias sv S S' ft rv md ms cs)
    (hf : frameS X.table (memCnames M ++ sp) sp fuel cs = true)
    (hsp : ∀ y ∈ sp, y ∈ S.ptrs.map (·.c))
    (hl4 : (memMnames M).all (fun m => !(asgL ms).contains m) = true) :
    StmtOKM X A gas ans keepE cap cap' noAlias sv S M S' M ft rv md ms cs := by
  intro d0 d rt ⟨hR, hM⟩
  obtain ⟨r, hev, hO⟩ := h d0 d rt hR
  refine ⟨r, hev, ?_, ?_⟩
  · cases hm : execStmtList X.oracle X.fields d ms <;> rw [hm] at hO <;> cases r <;> try exact hO
    · exact ⟨⟨⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2.mono (declsOf_sub_declsOfM cs)⟩, hO.1.2⟩, hO.2⟩
    · cases md <;> try exact hO
      exact ⟨⟨⟨hO.1.1.1, hO.1.1.2.1, hO.1.1.2.2.1, hO.1.1.2.2.2.1, hO.1.1.2.2.2.2.1,
        hO.1.1.2.2.2.2.2.mono (declsOf_sub_declsOfM cs)⟩, hO.1.2⟩, hO.2⟩
  · cases hm : execStmtList X.oracle X.fields d ms <;> cases r <;> try trivial
    rename_i d' rt'
    have hI : SPInv sp rt := by
      intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hsp y hy)
      exact ⟨_, (hR.base.srel.ptrs p hp).1, rfl⟩
    have hK := frameS_kept_sp hf (fun y hy => List.mem_append_right _ hy) hI hR.base.srel.frames hev
    exact hM.frame hK.1
      (fun l hl => (hK.2.2 l.c (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))).lookup)
      (memField_val_of_not_asg hm hl4)

/-! ## Rule 2: Fresh flat struct declaration (`memDecl`) -/

theorem mRel_add_fresh {M : List MemLinkSpec} {d : DenoteState} {rt rt' : Runtime}
    {x : String} {fs : List MemField} (hM : MRel M d rt) (hx : x ∉ memCnames M)
    (hmf : MemFrame rt rt') (hlk : ∀ l ∈ M, rt'.lookupLocal? l.c = rt.lookupLocal? l.c)
    (hnew : MemLinkAt d rt' ⟨x, fs, false⟩ rt.nextMemory) :
    MRel (⟨x, fs, false⟩ :: M) d rt' := by
  have hM' := hM.frame hmf hlk (fun _ _ _ _ => rfl)
  refine ⟨List.nodup_cons.mpr ⟨hx, hM'.1⟩, fun l hl => ?_, fun l₁ h1 l₂ h2 id₁ id₂ hne hfr k1 k2 => ?_⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨rt.nextMemory, hnew⟩
    · exact hM'.2.1 l hl
  · rcases List.mem_cons.mp h1 with rfl | h1 <;> rcases List.mem_cons.mp h2 with rfl | h2
    · exact absurd rfl hne
    · obtain ⟨id₂', hlt₂, hlu₂, _⟩ := hM.2.1 l₂ h2
      have h1e : id₁ = rt.nextMemory := by rw [hnew.2.1] at k1; cases k1; rfl
      have h2e : id₂ = id₂' := by rw [(hlk l₂ h2).trans hlu₂] at k2; cases k2; rfl
      rw [h1e, h2e]; exact Nat.ne_of_gt hlt₂
    · obtain ⟨id₁', hlt₁, hlu₁, _⟩ := hM.2.1 l₁ h1
      have h1e : id₁ = id₁' := by rw [(hlk l₁ h1).trans hlu₁] at k1; cases k1; rfl
      have h2e : id₂ = rt.nextMemory := by rw [hnew.2.1] at k2; cases k2; rfl
      rw [h1e, h2e]; exact Nat.ne_of_lt hlt₁
    · exact hM'.2.2 l₁ h1 l₂ h2 id₁ id₂ hne hfr k1 k2

/-- **Fresh flat struct declaration (empty model slice, e.g. temporary return slot)**:
    `memoryVarDecl (.tuple ts) x none` allocates a fresh unfrozen object of zeros. -/
theorem stmtOKM_memDecl_empty {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {x : String} {bits : List Nat} (hwf : wordFlatTy ty = true)
    (hlen : bits.length = tupleArity ty) (hb256 : ∀ b ∈ bits, b ≤ 256)
    (hxS : x ∉ S.cnames) (hxM : x ∉ memCnames M) :
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (⟨x, bits.map (⟨none, ·⟩), false⟩ :: M) true false md []
      (.memoryVarDecl ty x none) := by
  cases hty : ty with
  | tuple ts =>
      rw [hty] at hwf hlen; simp only [tupleArity] at hlen
      intro d0 d rt ⟨hR, hM⟩
      obtain ⟨rt', hdecl, rfl⟩ := declareMemoryLocal_wordFlat (rt := rt) (x := x) hwf
      refine ⟨.normal _, ⟨1, fun m hm => by cases m with | zero => omega | succ _ => simp [Stmt.eval, hdecl]; rfl⟩, ?_⟩
      rw [execStmtList_nil]
      set rt1 := (rt.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1.declareLocal x (.memoryRef rt.nextMemory)
      have hmf : MemFrame rt rt1 := (MemFrame.alloc rt _).trans (MemFrame.of_eq (rt' := rt1) rfl rfl)
      have hlk : ∀ c, c ≠ x → rt1.lookupLocal? c = rt.lookupLocal? c := fun c hne => by
        simpa [rt1, Runtime.allocMemory, Runtime.declareLocal, Runtime.lookupLocal?] using lookup_declare_ne (L := rt.locals) (x := x) (c := c) hne
      have hR' : SRelEA X A gas cap noAlias sv S d0 d rt1 :=
        sRelEA_relocal (rt' := rt1) hR (fun c hc => hlk c (fun e => hxS (e ▸ hc))) rfl (declare_ne_nil _ _ _)
          (noAlias_declare_nonRef (v := .memoryRef rt.nextMemory) trivial hR.naOK)
      have hnew : MemLinkAt d rt1 ⟨x, bits.map (⟨none, ·⟩), false⟩ rt.nextMemory := by
        refine ⟨by simp [rt1, Runtime.declareLocal, Runtime.allocMemory], lookup_declare_self_val _ _ _, ?_, ?_⟩
        · change (rt.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1.loadMemory? rt.nextMemory = _
          rw [loadMemory?_allocMemory_same]
          congr 2; rw [← hlen, List.map_map]
          exact (List.ext_getElem (by simp) fun i hi _ => by simp [MemField.val]).symm
        · intro f hf; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hf
          exact ⟨by simp [MemField.val], hb256 b hb⟩
      exact ⟨⟨⟨⟨rfl, hR'.base.srel, Shape.declare (.memoryRef rt.nextMemory) List.mem_cons_self hR.base.srel.frames⟩, fun _ => hR'.base⟩,
          fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩,
        mRel_add_fresh hM hxM hmf (fun l hl => hlk l.c (fun e => hxM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) hnew⟩
  | _ => simp [wordFlatTy, hty] at hwf

private theorem exec_letZeros {oracle : DenoteOracle} {fields : List Field} :
    ∀ (fnames : List String) (d : DenoteState),
      ∃ d', execStmtList oracle fields d (fnames.map fun m => .letVar m (.literal 0)) = .continue d' ∧
        d'.world = d.world ∧ d'.errors = d.errors ∧ d'.immutable = d.immutable ∧
        d'.byteCallAdversary = d.byteCallAdversary ∧ d'.byteCallGas = d.byteCallGas ∧
        (∀ m ∈ fnames, lookupValue d'.bindings m = 0) ∧
        (∀ y, y ∉ fnames → lookupValue d'.bindings y = lookupValue d.bindings y)
  | [], d => ⟨d, execStmtList_nil _ _ _, rfl, rfl, rfl, rfl, rfl, nofun, fun _ _ => rfl⟩
  | m :: ms, d => by
      have h1 : execStmt oracle fields d (.letVar m (.literal 0)) =
          .continue { d with bindings := bindValue d.bindings m 0 } := by
        simp [Denote.execStmt, Denote.evalExpr, wordNormalize]
      obtain ⟨d', he, hw, herr, himm, hadv, hgas, h0, hne⟩ := exec_letZeros ms { d with bindings := bindValue d.bindings m 0 }
      refine ⟨d', by rw [List.map_cons, execStmtList_cons, h1]; exact he, hw, herr, himm, hadv, hgas, ?_, ?_⟩
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hy
        · by_cases hm : y ∈ ms
          · exact h0 y hm
          · rw [hne y hm, lookupValue_bindValue_eq]
        · exact h0 y hy
      · intro y hy; simp only [List.mem_cons, not_or] at hy
        rw [hne y hy.2]; dsimp only; exact lookupValue_bindValue_ne _ _ hy.1

private theorem sRelEA_of_exec_bindings {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias sv : List String}
    {S : DScope} {d0 d d' : DenoteState} {rt : Runtime}
    (hR : SRelEA X A gas cap noAlias sv S d0 d rt)
    (hw : d'.world = d.world) (herr : d'.errors = d.errors) (himm : d'.immutable = d.immutable)
    (hadv : d'.byteCallAdversary = d.byteCallAdversary) (hgas : d'.byteCallGas = d.byteCallGas)
    (hb : ∀ y, y ∈ S.mnames ∨ y ∈ sv → lookupValue d'.bindings y = lookupValue d.bindings y) :
    SRelEA X A gas cap noAlias sv S d0 d' rt := by
  have hs : SRel X S d0 d' rt := by
    refine ⟨hw ▸ hR.base.srel.storage, fun l hl => ?_, fun p hp => ?_, fun k hk => ?_,
      hR.base.srel.envs, ?_, hR.base.srel.ctxEnv, herr ▸ hR.base.srel.errors, hR.base.srel.frames,
      hR.base.srel.refs, hR.base.srel.fb, hR.base.srel.imm, hR.base.srel.logs.congr (by rw [hw]) rfl,
      fun fp hfp => by rw [hw]; exact hR.base.srel.fmp fp hfp,
      fun hc => by rw [hw]; exact hR.base.srel.cleanBool hc,
      fun s hs => by rw [hw]; exact hR.base.srel.smallArr s hs⟩
    · rw [hb l.m (Or.inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))]
      exact hR.base.srel.locals l hl
    · have hp' : p.slotAt d' = p.slotAt d := by
        unfold PtrLink.slotAt; cases hs : p.src with
        | none => rfl
        | some m => dsimp only; rw [hb m (Or.inl (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, hs⟩)))]
      rw [hp']; exact hR.base.srel.ptrs p hp
    · rw [hb k.1 (Or.inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, rfl⟩))))]
      exact hR.base.srel.consts k hk
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := hR.base.srel.env
      refine ⟨by rw [hw]; exact a1, by rw [hw]; exact a2, by rw [hw]; exact a3, by rw [hw]; exact a4,
        by rw [hw]; exact a5, by rw [hw]; exact a6, by rw [hw]; exact a7, by rw [hw]; exact a8,
        by rw [hw]; exact a9, by rw [himm]; exact a10⟩
  refine ⟨⟨hs, hR.base.wf, hw ▸ hR.base.wr, hw ▸ hR.base.seedCode, hadv ▸ hR.base.adv,
    hgas ▸ hR.base.gasEq, hw ▸ hR.base.coh, hw ▸ hR.base.fmp⟩, fun s hsv => ?_, hR.naOK, hw ▸ hR.code256⟩
  have h1 := hR.svOK s hsv; rw [hw, hb s (Or.inr hsv)]; exact h1

/-- **Fresh flat struct declaration (model initializes scalar fields to 0)**:
    `memoryVarDecl ty x none` vs `[letVar m_0 0, ..., letVar m_{k-1} 0]`. -/
theorem stmtOKM_memDecl_zeros {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {x : String} {fields : List (String × Nat)}
    (hwf : wordFlatTy ty = true) (hlen : fields.length = tupleArity ty)
    (hb256 : ∀ p ∈ fields, p.2 ≤ 256)
    (hxS : x ∉ S.cnames) (hxM : x ∉ memCnames M)
    (hfr : ∀ m ∈ fields.map (·.1), m ∉ S.mnames ∧ m ∉ memMnames M ∧ m ∉ sv) :
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (⟨x, fields.map (fun p => ⟨some p.1, p.2⟩), false⟩ :: M) true false md
      (fields.map fun p => .letVar p.1 (.literal 0)) (.memoryVarDecl ty x none) := by
  cases hty : ty with
  | tuple ts =>
      rw [hty] at hwf hlen; simp only [tupleArity] at hlen
      intro d0 d rt ⟨hR, hM⟩
      obtain ⟨rt', hdecl, rfl⟩ := declareMemoryLocal_wordFlat (rt := rt) (x := x) hwf
      obtain ⟨d', he, hw, herr, himm, hadv, hgas, h0, hne⟩ := exec_letZeros (oracle := X.oracle) (fields := X.fields) (fields.map (·.1)) d
      have he' : execStmtList X.oracle X.fields d (fields.map fun p => .letVar p.1 (.literal 0)) = .continue d' := by
        rw [List.map_map] at he; exact he
      refine ⟨.normal _, ⟨1, fun m hm => by cases m with | zero => omega | succ _ => simp [Stmt.eval, hdecl]; rfl⟩, ?_⟩
      rw [he']
      set rt1 := (rt.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1.declareLocal x (.memoryRef rt.nextMemory)
      have hmf : MemFrame rt rt1 := (MemFrame.alloc rt _).trans (MemFrame.of_eq (rt' := rt1) rfl rfl)
      have hlk : ∀ c, c ≠ x → rt1.lookupLocal? c = rt.lookupLocal? c := fun c hne' => by
        simpa [rt1, Runtime.allocMemory, Runtime.declareLocal, Runtime.lookupLocal?] using lookup_declare_ne (L := rt.locals) (x := x) (c := c) hne'
      have hRd := sRelEA_of_exec_bindings hR hw herr himm hadv hgas (fun w hw' => hne w fun hm =>
        hw'.elim (hfr w hm).1 (hfr w hm).2.2)
      have hR' := sRelEA_relocal (rt' := rt1) hRd (fun c hc => hlk c (fun e => hxS (e ▸ hc))) rfl (declare_ne_nil _ _ _)
        (noAlias_declare_nonRef (v := .memoryRef rt.nextMemory) trivial hR.naOK)
      have hMd : MRel M d' rt := hM.frame (MemFrame.refl rt) (fun _ _ => rfl) (fun l hl f hf => by
        cases hfm : f.m with
        | none => simp [MemField.val, hfm]
        | some nm =>
            simp only [MemField.val, hfm]
            exact hne nm fun hm => (hfr nm hm).2.1 (List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hfm⟩⟩))
      have hnew : MemLinkAt d' rt1 ⟨x, fields.map (fun p => ⟨some p.1, p.2⟩), false⟩ rt.nextMemory := by
        refine ⟨by simp [rt1, Runtime.declareLocal, Runtime.allocMemory], lookup_declare_self_val _ _ _, ?_, ?_⟩
        · change (rt.allocMemory (.tuple (List.replicate ts.length (.word 0)))).1.loadMemory? rt.nextMemory = _
          rw [loadMemory?_allocMemory_same]; congr 2; rw [← hlen, List.map_map]
          exact (List.ext_getElem (by simp) fun i hi _ => by
            simp [MemField.val, h0 (fields[i]'(by simpa using hi)).1 (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)]).symm
        · intro f hf; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
          exact ⟨by simp [MemField.val, h0 p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)], hb256 p hp⟩
      exact ⟨⟨⟨⟨rfl, hR'.base.srel, Shape.declare (.memoryRef rt.nextMemory) List.mem_cons_self hR.base.srel.frames⟩, fun _ => hR'.base⟩,
          fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩,
        mRel_add_fresh hMd hxM hmf (fun l hl => hlk l.c (fun e => hxM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) hnew⟩
  | _ => simp [wordFlatTy, hty] at hwf

/-! ## Rule 3: Alias declaration (freezes BOTH names) -/

private theorem memFreeze_mapC (M : List MemLinkSpec) (y : String) :
    (memFreeze M y).map (·.c) = M.map (·.c) := by
  simp only [memFreeze, List.map_map]; apply List.map_congr_left
  intro a _; dsimp only [Function.comp_apply]; split <;> rfl

private theorem mRel_freeze_add {M : List MemLinkSpec} {d : DenoteState} {rt : Runtime}
    {y z : String} {ly : MemLinkSpec} {fsz : List MemField} {id : Nat}
    (hM : MRel M d rt) (hly : ly ∈ M) (hlyc : ly.c = y) (hzM : z ∉ memCnames M)
    (hyid : rt.lookupLocal? y = some (.memoryRef id))
    (hnew : MemLinkAt d (rt.declareLocal z (.memoryRef id)) ⟨z, fsz, true⟩ id) :
    MRel (⟨z, fsz, true⟩ :: memFreeze M y) d (rt.declareLocal z (.memoryRef id)) := by
  have hlk : ∀ l ∈ M, (rt.declareLocal z (.memoryRef id)).lookupLocal? l.c = rt.lookupLocal? l.c :=
    fun l hl => lookup_declare_ne (fun e => hzM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))
  have hM' := hM.frame (MemFrame.of_eq (rt' := rt.declareLocal z (.memoryRef id)) rfl rfl) hlk (fun _ _ _ _ => rfl)
  have hmapC := memFreeze_mapC M y
  refine ⟨List.nodup_cons.mpr ⟨by rw [hmapC]; exact hzM, hmapC ▸ hM'.1⟩, fun l hl => ?_,
    fun l₁ h1 l₂ h2 id₁ id₂ hne hfr k1 k2 => ?_⟩
  · rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨id, hnew⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl; split
      · obtain ⟨ida, h1, h2, h3, h4⟩ := hM'.2.1 a ha; exact ⟨ida, h1, h2, h3, h4⟩
      · exact hM'.2.1 a ha
  · rcases List.mem_cons.mp h1 with rfl | h1
    · cases hfr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h1
      have hneay : a.c ≠ y := by
        intro he; have : (a.c == y) = true := beq_iff_eq.mpr he
        simp only [this, ↓reduceIte] at hfr; cases hfr
      have hfrA : a.frozen = false := by
        have : (a.c == y) = false := beq_eq_false_iff_ne.mpr hneay
        simpa [this] using hfr
      have haEq : (if a.c == y then { a with frozen := true } else a) = a := by
        simp [beq_eq_false_iff_ne.mpr hneay]
      rw [haEq] at k1
      rcases List.mem_cons.mp h2 with rfl | h2
      · have hid2 : id₂ = id := by rw [hnew.2.1] at k2; cases k2; rfl
        rw [hid2]
        exact hM'.2.2 a ha ly hly id₁ id (by rw [hlyc]; exact hneay) hfrA k1 ((hlk ly hly).trans (hlyc ▸ hyid))
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
        have hbc : (if b.c == y then { b with frozen := true } else b).c = b.c := by split <;> rfl
        rw [hbc] at k2; rw [haEq, hbc] at hne
        exact hM'.2.2 a ha b hb id₁ id₂ hne hfrA k1 k2

/-- **Alias declaration (share mode, empty model slice, e.g. argument temp `_ic_arg := s`)**:
    `memoryVarDecl ty z (some (.var y))` aliases `y`'s object and freezes BOTH `y` and `z`. -/
theorem stmtOKM_memAlias_share {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {y z : String} {ly : MemLinkSpec}
    (hly : ly ∈ M) (hlyc : ly.c = y) (hzS : z ∉ S.cnames) (hzM : z ∉ memCnames M) :
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (⟨z, ly.fields, true⟩ :: memFreeze M y) true false md []
      (.memoryVarDecl ty z (some (.var y))) := by
  intro d0 d rt ⟨hR, hM⟩
  obtain ⟨id, hlt, hlu, hld, hb⟩ := hM.2.1 ly hly
  rw [hlyc] at hlu
  have hev : StmtEvalsA ans X.table X.ctx rt (.memoryVarDecl ty z (some (.var y)))
      (.normal (rt.declareLocal z (.memoryRef id))) :=
    ⟨1, fun m hm => by
      cases m with | zero => omega | succ _ =>
        simp [Stmt.eval, Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel, Runtime.lookupMemoryRef?, hlu]; rfl⟩
  refine ⟨_, hev, ?_⟩
  rw [execStmtList_nil]
  have hR' := sRelEA_relocal (rt' := rt.declareLocal z (.memoryRef id)) hR
    (fun c hc => lookup_declare_ne (fun e => hzS (e ▸ hc))) rfl
    (declare_ne_nil _ _ _) (noAlias_declare_nonRef (v := .memoryRef id) trivial hR.naOK)
  have hnew : MemLinkAt d (rt.declareLocal z (.memoryRef id)) ⟨z, ly.fields, true⟩ id :=
    ⟨hlt, lookup_declare_self_val _ _ _, hld, hb⟩
  exact ⟨⟨⟨⟨rfl, hR'.base.srel, Shape.declare _ List.mem_cons_self hR.base.srel.frames⟩, fun _ => hR'.base⟩,
      fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩,
    mRel_freeze_add hM hly hlyc hzM hlu hnew⟩

/-- One model scalar copy `letVar dst (localVar src)` / `letVar dst (param src)` / `letVar dst (literal 0)`. -/
def fieldCopyStmt (dst : String) (f : MemField) : VeritySolidCore.Direct.MStmt :=
  match f.m with
  | none => .letVar dst (.literal 0)
  | some src => .letVar dst (.localVar src)

private theorem exec_fieldCopies {oracle : DenoteOracle} {fields : List Field} :
    ∀ (pairs : List (String × MemField)) (d : DenoteState),
      (pairs.map (·.1)).Nodup →
      (∀ p ∈ pairs, ∀ q ∈ pairs, p.2.m ≠ some q.1) →
      ∃ d', execStmtList oracle fields d (pairs.map fun p => fieldCopyStmt p.1 p.2) = .continue d' ∧
        d'.world = d.world ∧ d'.errors = d.errors ∧ d'.immutable = d.immutable ∧
        d'.byteCallAdversary = d.byteCallAdversary ∧ d'.byteCallGas = d.byteCallGas ∧
        (∀ p ∈ pairs, lookupValue d'.bindings p.1 = p.2.val d) ∧
        (∀ y, y ∉ pairs.map (·.1) → lookupValue d'.bindings y = lookupValue d.bindings y)
  | [], d, _, _ => ⟨d, execStmtList_nil _ _ _, rfl, rfl, rfl, rfl, rfl, nofun, fun _ _ => rfl⟩
  | (dst, f) :: ps, d, hnd, hdisj => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      have h1 : execStmt oracle fields d (fieldCopyStmt dst f) =
          .continue { d with bindings := bindValue d.bindings dst (f.val d) } := by
        cases hm : f.m <;> simp [fieldCopyStmt, MemField.val, hm, Denote.execStmt, Denote.evalExpr, wordNormalize]
      obtain ⟨d', he, hw, herr, himm, hadv, hgas, hval, hne⟩ :=
        exec_fieldCopies ps { d with bindings := bindValue d.bindings dst (f.val d) } hnd.2
          (fun p hp q hq => hdisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
      refine ⟨d', by rw [List.map_cons, execStmtList_cons, h1]; exact he, hw, herr, himm, hadv, hgas, ?_, ?_⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp
        · rw [hne dst hnd.1, lookupValue_bindValue_eq]
        · rw [hval p hp]
          cases hm : p.2.m with
          | none => simp [MemField.val, hm]
          | some src =>
              simp only [MemField.val, hm]
              have hns : src ≠ dst := fun e => hdisj p (List.mem_cons_of_mem _ hp) (dst, f) List.mem_cons_self (e ▸ hm)
              exact lookupValue_bindValue_ne _ _ hns
      · intro y hy; simp only [List.map_cons, List.mem_cons, not_or] at hy
        rw [hne y hy.2]; dsimp only; exact lookupValue_bindValue_ne _ _ hy.1

private theorem memLinkAt_alias_copy {d d' : DenoteState} {rt : Runtime}
    {z : String} {ly : MemLinkSpec} {znames : List String} {id : Nat}
    (hlen : znames.length = ly.fields.length)
    (hlt : id < rt.nextMemory)
    (hld : rt.loadMemory? id = some (.tuple (ly.fields.map fun f => .word (f.val d))))
    (hb : ∀ f ∈ ly.fields, f.val d < 2 ^ f.bits ∧ f.bits ≤ 256)
    (hval : ∀ p ∈ znames.zip ly.fields, lookupValue d'.bindings p.1 = p.2.val d) :
    let pairs := znames.zip ly.fields
    let zfs := pairs.map fun p => ⟨some p.1, p.2.bits⟩
    MemLinkAt d' (rt.declareLocal z (.memoryRef id)) ⟨z, zfs, true⟩ id := by
  intro pairs zfs
  refine ⟨hlt, lookup_declare_self_val _ _ _, ?_, ?_⟩
  · change rt.loadMemory? id = _
    rw [hld]; congr 2; rw [List.map_map]
    have hzip : (List.map (fun x => Value.word (MemField.val d' ⟨some x.1, x.2.bits⟩)) pairs) =
        pairs.map (fun x => Value.word (x.2.val d)) :=
      List.map_congr_left fun p hp => by simp [MemField.val, hval p hp]
    rw [show (fun x : String × MemField => Value.word (MemField.val d' ⟨some x.1, x.2.bits⟩)) =
      ((fun f => Value.word (MemField.val d' f)) ∘ fun p : String × MemField => ⟨some p.1, p.2.bits⟩) from rfl] at hzip
    rw [hzip, show (fun x : String × MemField => Value.word (x.2.val d)) =
      ((fun f => Value.word (f.val d)) ∘ Prod.snd) from rfl, ← List.map_map,
      List.map_snd_zip (Nat.le_of_eq hlen.symm)]
  · intro f hf; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    simp only [MemField.val, hval p hp]; exact hb p.2 (List.of_mem_zip hp).2

/-- **Alias declaration (copy mode, model copies fields to fresh scalar locals)**:
    `memoryVarDecl ty z (some (.var y))` vs field-wise scalar copies `z_i := y_i`; freezes BOTH `y` and `z`. -/
theorem stmtOKM_memAlias_copy {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {y z : String} {ly : MemLinkSpec} {znames : List String}
    (hly : ly ∈ M) (hlyc : ly.c = y) (hlen : znames.length = ly.fields.length)
    (hnd : znames.Nodup) (hzS : z ∉ S.cnames) (hzM : z ∉ memCnames M)
    (hfr : ∀ m ∈ znames, m ∉ S.mnames ∧ m ∉ memMnames M ∧ m ∉ sv) :
    let pairs := znames.zip ly.fields
    let zfs := pairs.map fun p => ⟨some p.1, p.2.bits⟩
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (⟨z, zfs, true⟩ :: memFreeze M y) true false md
      (pairs.map fun p => fieldCopyStmt p.1 p.2) (.memoryVarDecl ty z (some (.var y))) := by
  intro pairs zfs d0 d rt ⟨hR, hM⟩
  obtain ⟨id, hlt, hlu, hld, hb⟩ := hM.2.1 ly hly
  rw [hlyc] at hlu
  have hmap1 : pairs.map (·.1) = znames := List.map_fst_zip (Nat.le_of_eq hlen)
  have hdisj : ∀ p ∈ pairs, ∀ q ∈ pairs, p.2.m ≠ some q.1 := fun p hp q hq he => by
    have hq1 : q.1 ∈ znames := hmap1 ▸ List.mem_map.mpr ⟨q, hq, rfl⟩
    have hp2 : p.2 ∈ ly.fields := (List.of_mem_zip hp).2
    exact (hfr q.1 hq1).2.1 (List.mem_flatMap.mpr ⟨ly, hly, List.mem_filterMap.mpr ⟨p.2, hp2, he⟩⟩)
  obtain ⟨d', he, hw, herr, himm, hadv, hgas, hval, hne⟩ :=
    exec_fieldCopies (oracle := X.oracle) (fields := X.fields) pairs d (hmap1 ▸ hnd) hdisj
  have hev : StmtEvalsA ans X.table X.ctx rt (.memoryVarDecl ty z (some (.var y)))
      (.normal (rt.declareLocal z (.memoryRef id))) :=
    ⟨1, fun m hm => by
      cases m with | zero => omega | succ _ =>
        simp [Stmt.eval, Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel, Runtime.lookupMemoryRef?, hlu]; rfl⟩
  refine ⟨_, hev, ?_⟩
  rw [he]
  have hRd := sRelEA_of_exec_bindings hR hw herr himm hadv hgas (fun w hw' => hne w fun hm =>
    hw'.elim (hfr w (hmap1 ▸ hm)).1 (hfr w (hmap1 ▸ hm)).2.2)
  have hR' := sRelEA_relocal (rt' := rt.declareLocal z (.memoryRef id)) hRd
    (fun c hc => lookup_declare_ne (fun e => hzS (e ▸ hc))) rfl
    (declare_ne_nil _ _ _) (noAlias_declare_nonRef (v := .memoryRef id) trivial hR.naOK)
  have hMd : MRel M d' rt := hM.frame (MemFrame.refl rt) (fun _ _ => rfl) (fun l hl f hf => by
    cases hfm : f.m with
    | none => simp [MemField.val, hfm]
    | some nm =>
        simp only [MemField.val, hfm]
        exact hne nm fun hm => (hfr nm (hmap1 ▸ hm)).2.1 (List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hfm⟩⟩))
  have hnew := memLinkAt_alias_copy (z := z) hlen hlt hld hb hval
  exact ⟨⟨⟨⟨rfl, hR'.base.srel, Shape.declare _ List.mem_cons_self hR.base.srel.frames⟩, fun _ => hR'.base⟩,
      fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩,
    mRel_freeze_add hMd hly hlyc hzM hlu hnew⟩

/-! ## Rule 4: Whole-struct alias assignment (`z = y;`, freezes BOTH) and `memoryLocalize` no-op -/

private theorem frame_assign_some {f : Frame} {z : String} {v : Value}
    (h : Frame.lookup? f z = some v) (w : Value) : ∃ f', Frame.assign? f z w = some f' := by
  induction f with
  | nil => simp [Frame.lookup?] at h
  | cons p rest ih =>
      simp only [Frame.lookup?] at h; split at h
      · rename_i heq; exact ⟨(p.1, w) :: rest, by simp [Frame.assign?, heq]⟩
      · rename_i hne; obtain ⟨f', hf'⟩ := ih h; exact ⟨p :: f', by simp [Frame.assign?, hne, hf']⟩

private theorem env_assign_some {L : LocalEnv} {z : String} {v : Value}
    (h : LocalEnv.lookup? L z = some v) (w : Value) : ∃ L', LocalEnv.assign? L z w = some L' := by
  induction L with
  | nil => simp [LocalEnv.lookup?] at h
  | cons f rest ih =>
      simp only [LocalEnv.lookup?] at h
      cases hf : Frame.lookup? f z with
      | some v' => obtain ⟨f', hf'⟩ := frame_assign_some hf w; exact ⟨f' :: rest, by simp [LocalEnv.assign?, hf']⟩
      | none =>
          rw [hf] at h; obtain ⟨L', hL'⟩ := ih h
          have hfn : Frame.assign? f z w = none := by
            clear h ih L' hL'; induction f with
            | nil => rfl
            | cons p r ihf =>
                simp only [Frame.lookup?] at hf; split at hf
                · cases hf
                · rename_i hne; simp [Frame.assign?, hne, ihf hf]
          exact ⟨f :: L', by simp [LocalEnv.assign?, hfn, hL']⟩

private theorem lookup_frame_self {f f' : Frame} {z : String} {w : Value}
    (h : Frame.assign? f z w = some f') : Frame.lookup? f' z = some w := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at h
  | cons _ _ ih =>
      simp only [Frame.assign?] at h; split at h
      · rename_i heq; cases h; subst heq; simp [Frame.lookup?]
      · rename_i hne; split at h <;> cases h; rename_i u hu; simp [Frame.lookup?, hne, ih hu]

private theorem lookup_assign_of_some {L L' : LocalEnv} {z : String} {w : Value}
    (h : LocalEnv.assign? L z w = some L') : LocalEnv.lookup? L' z = some w := by
  induction L generalizing L' with
  | nil => simp [LocalEnv.assign?] at h
  | cons f _ ih =>
      simp only [LocalEnv.assign?] at h
      cases hf : Frame.assign? f z w with
      | some f' => simp only [hf] at h; cases h; simp [LocalEnv.lookup?, lookup_frame_self hf]
      | none =>
          simp only [hf] at h; split at h <;> cases h; rename_i u hu
          have hfn : Frame.lookup? f z = none := by
            clear hu ih; induction f with
            | nil => rfl
            | cons p r ihf =>
                simp only [Frame.assign?] at hf; split at hf
                · cases hf
                · rename_i hne; split at hf
                  · cases hf
                  · rename_i h0; simp [Frame.lookup?, hne, ihf h0]
          simp [LocalEnv.lookup?, hfn, ih hu]

theorem assignLocalRaw_of_lookup {rt : Runtime} {z : String} {v w : Value}
    (hz : rt.lookupLocal? z = some v) :
    ∃ rt', rt.assignLocalRaw? z w = some rt' ∧ rt'.lookupLocal? z = some w ∧
      (∀ c, c ≠ z → rt'.lookupLocal? c = rt.lookupLocal? c) ∧
      rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory ∧
      Shape [] rt.locals rt'.locals := by
  obtain ⟨L', hL'⟩ := env_assign_some hz w
  refine ⟨{ rt with locals := L' }, by simp [Runtime.assignLocalRaw?, hL'], ?_, ?_, rfl, rfl, rfl, Shape.assign hL'⟩
  · exact lookup_assign_of_some hL'
  · intro c hne; exact (env_assign_keeps hne.symm hL').lookup

private def assignAliasStep (y z : String) (ly b : MemLinkSpec) : MemLinkSpec :=
  let a := if b.c == y then { b with frozen := true } else b
  if a.c == z then { ly with c := z, frozen := true } else a

private theorem assignAliasStep_c (y z : String) (ly b : MemLinkSpec) :
    (assignAliasStep y z ly b).c = b.c := by
  unfold assignAliasStep
  by_cases h1 : b.c = y <;> by_cases h2 : b.c = z <;> simp_all [beq_iff_eq]

private theorem memReplace_memFreeze_eq (M : List MemLinkSpec) (y z : String) (ly : MemLinkSpec) :
    memReplace (memFreeze M y) z { ly with c := z, frozen := true } =
      M.map (assignAliasStep y z ly) := by
  simp [memReplace, memFreeze, assignAliasStep, List.map_map]

private theorem assignAliasStep_frozen_false {y z : String} {ly b : MemLinkSpec}
    (hfr : (assignAliasStep y z ly b).frozen = false) :
    b.c ≠ z ∧ b.c ≠ y ∧ b.frozen = false := by
  unfold assignAliasStep at hfr
  by_cases h1 : b.c = y <;> by_cases h2 : b.c = z <;> simp_all [beq_iff_eq]

private theorem mRel_assignAlias {M : List MemLinkSpec} {d : DenoteState} {rt rt' : Runtime}
    {y z : String} {ly : MemLinkSpec} {idy : Nat}
    (hM : MRel M d rt) (hly : ly ∈ M) (hlyc : ly.c = y)
    (hlty : idy < rt.nextMemory) (hluy : rt.lookupLocal? y = some (.memoryRef idy))
    (hldy : rt.loadMemory? idy = some (.tuple (ly.fields.map fun f => .word (f.val d))))
    (hby : ∀ f ∈ ly.fields, f.val d < 2 ^ f.bits ∧ f.bits ≤ 256)
    (hlookz : rt'.lookupLocal? z = some (.memoryRef idy))
    (hlooko : ∀ c, c ≠ z → rt'.lookupLocal? c = rt.lookupLocal? c)
    (hmem : rt'.memory = rt.memory) (hnext : rt'.nextMemory = rt.nextMemory) :
    MRel (memReplace (memFreeze M y) z { ly with c := z, frozen := true }) d rt' := by
  rw [memReplace_memFreeze_eq]
  have hmapC : (M.map (assignAliasStep y z ly)).map (·.c) = M.map (·.c) := by
    rw [List.map_map]; exact List.map_congr_left fun b _ => assignAliasStep_c y z ly b
  refine ⟨hmapC ▸ hM.1, fun l hl => ?_, fun l₁ h1 l₂ h2 id₁ id₂ hne12 hfr k1 k2 => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
    by_cases hbz : b.c = z
    · have hst : assignAliasStep y z ly b = { ly with c := z, frozen := true } := by
        unfold assignAliasStep; by_cases hby' : b.c = y <;> simp_all [beq_iff_eq]
      rw [hst]; exact ⟨idy, hnext ▸ hlty, hlookz, by simp only [Runtime.loadMemory?, hmem]; exact hldy, hby⟩
    · obtain ⟨idb, h1, h2, h3, h4⟩ := hM.2.1 b hb
      by_cases hby' : b.c = y
      · have hst : assignAliasStep y z ly b = { b with frozen := true } := by
          unfold assignAliasStep; simp_all [beq_iff_eq]
        rw [hst]; exact ⟨idb, hnext ▸ h1, (hlooko b.c hbz).trans h2, by simp only [Runtime.loadMemory?, hmem]; exact h3, h4⟩
      · have hst : assignAliasStep y z ly b = b := by
          unfold assignAliasStep; simp_all [beq_iff_eq]
        rw [hst]; exact ⟨idb, hnext ▸ h1, (hlooko b.c hbz).trans h2, by simp only [Runtime.loadMemory?, hmem]; exact h3, h4⟩
  · obtain ⟨b1, hb1, rfl⟩ := List.mem_map.mp h1; obtain ⟨b2, hb2, rfl⟩ := List.mem_map.mp h2
    rw [assignAliasStep_c, assignAliasStep_c] at hne12
    rw [assignAliasStep_c] at k1 k2
    obtain ⟨hb1z, hb1y, hfr1⟩ := assignAliasStep_frozen_false hfr
    have hk1 : rt.lookupLocal? b1.c = some (.memoryRef id₁) := (hlooko b1.c hb1z).symm.trans k1
    by_cases hb2z : b2.c = z
    · simp only [hb2z, hlookz, Option.some.injEq, Value.memoryRef.injEq] at k2; subst k2
      exact hM.2.2 b1 hb1 ly hly id₁ idy (hlyc.symm ▸ hb1y) hfr1 hk1 (hlyc ▸ hluy)
    · exact hM.2.2 b1 hb1 b2 hb2 id₁ id₂ hne12 hfr1 hk1 ((hlooko b2.c hb2z).symm.trans k2)

/-- **Whole-struct alias assignment (`z = y;`, empty model slice, e.g. `_sol_hoist_0 = _ret_0`)**:
    updates `z` to alias `y`'s object and freezes BOTH `z` and `y`. -/
theorem stmtOKM_memAssignAlias {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {y z : String} {ly lz : MemLinkSpec}
    (hly : ly ∈ M) (hlyc : ly.c = y) (hlz : lz ∈ M) (hlzc : lz.c = z)
    (_hne : z ≠ y) (hzS : z ∉ S.cnames) :
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (memReplace (memFreeze M y) z { ly with c := z, frozen := true }) true false md []
      (.assign (.var z) (.var y)) := by
  intro d0 d rt ⟨hR, hM⟩
  obtain ⟨idy, hlty, hluy, hldy, hby⟩ := hM.2.1 ly hly
  obtain ⟨idz, _, hluz, _, _⟩ := hM.2.1 lz hlz
  rw [hlyc] at hluy; rw [hlzc] at hluz
  obtain ⟨rt', hass, hlookz, hlooko, hst, hmem, hnext, hsh⟩ := assignLocalRaw_of_lookup (w := .memoryRef idy) hluz
  have hev : StmtEvalsA ans X.table X.ctx rt (.assign (.var z) (.var y)) (.normal rt') :=
    ⟨1, fun m hm => by
      cases m with | zero => omega | succ _ =>
        simp [Stmt.eval, Runtime.lookupMemoryRef?, hluz, hluy, hass]; rfl⟩
  refine ⟨_, hev, ?_⟩; rw [execStmtList_nil]
  have hna' : NoStorageAliasIn (fun w => noAlias.contains w = true) rt'.locals := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i L' hL'; exact noAlias_assign_nonRef (v := .memoryRef idy) trivial hL' hR.naOK
  have hR' := sRelEA_relocal hR (fun c hc => hlooko c (fun e => hzS (e ▸ hc))) hst
    (by unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass; rename_i hL'; exact assign_ne_nil hL') hna'
  have hM' := mRel_assignAlias hM hly hlyc hlty hluy hldy hby hlookz hlooko hmem hnext
  exact ⟨⟨⟨⟨rfl, hR'.base.srel, hsh⟩, fun _ => hR'.base⟩, fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩, hM'⟩

/-- **`memoryLocalize` on an already-linked `memoryRef` local is a no-op** (e.g. consumer parameter
    localization `memoryLocalize P2 "snapshot"`). -/
theorem stmtOKM_memLocalizeNoop {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {x : String} {lx : MemLinkSpec} (hlx : lx ∈ M) (hlxc : lx.c = x) :
    StmtOKM X A gas ans true cap cap noAlias sv S M S M true false md [] (.memoryLocalize ty x) := by
  intro d0 d rt ⟨hR, hM⟩
  obtain ⟨id, _, hlu, _, _⟩ := hM.2.1 lx hlx
  rw [hlxc] at hlu
  have hev : StmtEvalsA ans X.table X.ctx rt (.memoryLocalize ty x) (.normal rt) :=
    ⟨1, fun m hm => by
      cases m with | zero => omega | succ _ =>
        simp [Stmt.eval, localizeMemoryLocal_memRef hlu]; rfl⟩
  refine ⟨_, hev, ?_⟩; rw [execStmtList_nil]
  exact ⟨⟨⟨⟨rfl, hR.base.srel, ⟨rfl, fun _ _ _ h => h⟩⟩, fun _ => hR.base⟩,
    fun _ => ⟨hR.svOK, hR.naOK, hR.code256⟩⟩, hM⟩

/-! ## Rule 5: Read-hoisting a flat struct field into `S.locals` (`memFieldRead`) -/

private theorem listGet?_eq_getElem? {α : Type} : ∀ (xs : List α) (i : Nat), listGet? xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => listGet?_eq_getElem? rest i

theorem exprEvals_memFieldRead {ctx : Context} {rt : Runtime} {x : String} {id i : Nat}
    {ws : List Value} {w : Nat} (hx : rt.lookupLocal? x = some (.memoryRef id))
    (hld : rt.loadMemory? id = some (.tuple ws)) (hi : ws[i]? = some (.word w))
    (hi256 : i < 2 ^ 256) :
    ExprEvals ctx rt (.index (.var x) (.word i)) (.word w) rt := by
  intro f hf
  cases f with
  | zero => omega
  | succ f1 =>
      cases f1 with
      | zero => simp [Expr.orderFuel] at hf
      | succ f2 =>
          cases f2 with
          | zero => simp [Expr.orderFuel] at hf
          | succ f3 =>
              cases f3 with
              | zero => simp [Expr.orderFuel] at hf
              | succ f4 =>
                  have hnorm : SolidCore.Solidity.Shared.norm i = i := Nat.mod_eq_of_lt hi256
                  have hb : rt.lookupStorageBase? x = none := by unfold Runtime.lookupStorageBase?; rw [hx]
                  simp only [Expr.evalFuel, Expr.evalListFuel, Expr.hasStorageRoot, Expr.hasStorageRefRoot,
                    Bool.false_eq_true, ↓reduceIte, Option.isSome, hb, hx,
                    Runtime.derefMemoryValue, hld, Value.index?, Value.expectWord, Value.expectWordRaw,
                    normWord, hnorm, listGet?_eq_getElem?, hi, SolI.ofExcept,
                    liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
                    bind, Bind.bind, pure, Pure.pure, Except.bind,
                    EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure]

theorem exprEvals_memFieldRead_clean {ctx : Context} {rt : Runtime} {x : String} {id i b : Nat}
    {ws : List Value} {w : Nat} (hx : rt.lookupLocal? x = some (.memoryRef id))
    (hld : rt.loadMemory? id = some (.tuple ws)) (hi : ws[i]? = some (.word w))
    (hi256 : i < 2 ^ 256) (hw : w < 2 ^ b) (hb0 : 0 < b) (hb : b ≤ 256) :
    ExprEvals ctx rt (.castOp .uintCleanup b (.index (.var x) (.word i))) (.word w) rt := by
  intro f hf
  cases f with
  | zero => omega
  | succ f1 =>
      have hsub := exprEvals_memFieldRead (ctx := ctx) hx hld hi hi256 f1 (by simp [Expr.orderFuel] at hf ⊢; omega)
      have hw256 : w < 2 ^ 256 := Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) hb)
      have hcl : uintCleanup? ctx.checked b (.word w) = .ok (.word w) := by
        unfold uintCleanup? uintCast?
        have hnorm : SolidCore.Solidity.Shared.norm w = w := Nat.mod_eq_of_lt hw256
        have hmask : w % 2 ^ b = w := Nat.mod_eq_of_lt hw
        cases ctx.checked <;> simp [Value.forceAbiLazy, Value.asStorageWord?, hb0, hb, hnorm, hw, hmask, bind, Except.bind]
      rw [Expr.evalFuel]; dsimp only; rw [hsub]
      simp only [hcl, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
        bind, Bind.bind, pure, Pure.pure, EvmCompiler.Simulation.Interaction.bind,
        EvmCompiler.Simulation.Interaction.pure]

private theorem wordRetTy_coerce_word {ty : Ty} {w b : Nat} (hf : isWordRetTyB ty b = true) (hw : w < 2 ^ b) :
    ty.coerceValue? (.word w) = some (.word w) := by
  cases ty with
  | uint256 => simp [Ty.coerceValue?]
  | address => simp [Ty.coerceValue?]
  | bool =>
      have hle : b ≤ 1 := of_decide_eq_true hf
      have hlt : w < 2 := Nat.lt_of_lt_of_le hw (by simpa using Nat.pow_le_pow_right (by omega) hle)
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl
  | _ => simp [isWordRetTyB] at hf

/-- **Read-hoisting a flat struct field (`varDecl ty t (some ce)`, empty model slice)**:
    binds `t` in `S.locals` to the field's model local `fm` with width `fb`, where `ce` is either
    `index (var x) (word i)` or `castOp uintCleanup b (index (var x) (word i))` (`0 < b`, `fb ≤ b ≤ 256`). -/
theorem stmtOKM_memFieldRead {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {ty : Ty} {t x fm : String} {i fb : Nat} {cleanB : Option Nat} {lx : MemLinkSpec}
    (hlx : lx ∈ M) (hlxc : lx.c = x) (hfi : lx.fields[i]? = some ⟨some fm, fb⟩)
    (hi256 : i < 2 ^ 256) (hfit : isWordRetTyB ty fb = true)
    (hclean : match cleanB with | none => True | some b => 0 < b ∧ fb ≤ b ∧ b ≤ 256)
    (htS : t ∉ S.cnames) (htM : t ∉ memCnames M) :
    let ce := match cleanB with
      | none => Expr.index (.var x) (.word i)
      | some b => Expr.castOp .uintCleanup b (.index (.var x) (.word i))
    StmtOKM X A gas ans true cap cap noAlias sv S M
      (S.addLocal ⟨fm, t, fb, false⟩) M true false md [] (.varDecl ty t (some ce)) := by
  intro ce d0 d rt ⟨hR, hM⟩
  obtain ⟨id, hlt, hlu, hld, hb⟩ := hM.2.1 lx hlx
  rw [hlxc] at hlu
  have hfm := hb ⟨some fm, fb⟩ (List.mem_of_getElem? hfi)
  have hfm_lt : lookupValue d.bindings fm < 2 ^ fb := by simpa [MemField.val] using hfm.1
  have hget : (lx.fields.map fun f => Value.word (f.val d))[i]? = some (.word (lookupValue d.bindings fm)) := by
    simp [List.getElem?_map, hfi, MemField.val]
  have he : ExprEvals X.ctx rt ce (.word (lookupValue d.bindings fm)) rt := by
    cases cleanB with
    | none => exact exprEvals_memFieldRead hlu hld hget hi256
    | some b =>
        exact exprEvals_memFieldRead_clean hlu hld hget hi256
          (Nat.lt_of_lt_of_le hfm_lt (Nat.pow_le_pow_right (by omega) hclean.2.1)) hclean.1 hclean.2.2
  have hco := wordRetTy_coerce_word hfit hfm_lt
  have hev : StmtEvalsA ans X.table X.ctx rt (.varDecl ty t (some ce))
      (.normal (rt.declareLocal t (.word (lookupValue d.bindings fm)))) :=
    ⟨1, fun m hm => by
      cases m with | zero => omega | succ _ =>
        rw [Stmt.eval]; dsimp only
        have he1 : Expr.eval X.ctx rt ce = pure (.word (lookupValue d.bindings fm), rt) :=
          he (ce.orderFuel + 1) (Nat.lt_succ_self _)
        rw [he1, runAns_bind, runAns_caught_ok ans _ _ rfl]; dsimp only; rw [hco]; rfl⟩
  refine ⟨_, hev, ?_⟩; rw [execStmtList_nil]
  have hR1 := sRelEA_relocal (rt' := rt.declareLocal t (.word (lookupValue d.bindings fm))) hR
    (fun c hc => lookup_declare_ne (fun e => htS (e ▸ hc))) rfl
    (declare_ne_nil _ _ _) (noAlias_declare_nonRef (v := .word (lookupValue d.bindings fm)) trivial hR.naOK)
  have hR' : SRelEA X A gas cap noAlias sv (S.addLocal ⟨fm, t, fb, false⟩) d0 d
      (rt.declareLocal t (.word (lookupValue d.bindings fm))) :=
    ⟨⟨hR1.base.srel.addLocal (by simpa [LocalLink.val, Runtime.declareLocal, Runtime.lookupLocal?] using lookup_declare_self_val rt.locals t (.word (lookupValue d.bindings fm))) hfm_lt,
      hR1.base.wf, hR1.base.wr, hR1.base.seedCode, hR1.base.adv, hR1.base.gasEq, hR1.base.coh, hR1.base.fmp⟩,
      hR1.svOK, hR1.naOK, hR1.code256⟩
  have hM' := hM.frame (MemFrame.of_eq (rt' := rt.declareLocal t (.word (lookupValue d.bindings fm))) rfl rfl)
    (fun l hl => lookup_declare_ne (fun e => htM (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)))
    (fun _ _ _ _ => rfl)
  exact ⟨⟨⟨⟨rfl, hR'.base.srel, Shape.declare _ List.mem_cons_self hR.base.srel.frames⟩, fun _ => hR'.base⟩,
    fun _ => ⟨hR'.svOK, hR'.naOK, hR'.code256⟩⟩, hM'⟩

/-! ## Rule 6: In-place field write on an UNFROZEN link (`memFieldWrite`) -/

/-- Expression forms for which `evalMemoryRefPreserving` delegates directly to `Expr.eval`
    (assuming a bare `.var y` does not hold a `memoryRef`). -/
def isDirectWordExpr (S : DScope) : CExpr → Bool
  | .var y => S.locals.any (·.c == y) || S.envs.any (·.1 == y)
  | .ternary _ _ _ | .index _ _ => false
  | _ => true

private theorem lookupMemoryRef_none_of_direct {X : DCtx} {S : DScope} {d0 d : DenoteState}
    {rt : Runtime} {y : String} (hS : SRel X S d0 d rt)
    (hy : (S.locals.any (·.c == y) || S.envs.any (·.1 == y)) = true) :
    rt.lookupMemoryRef? y = none := by
  unfold Runtime.lookupMemoryRef?
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hy
  rcases hy with ⟨l, hl, rfl⟩ | ⟨e, he, rfl⟩
  · obtain ⟨hlu, _⟩ := hS.locals l hl; rw [hlu]; cases hfb : l.fb32 <;> simp [LocalLink.val, hfb]
  · rw [hS.envs e he]

private theorem evalMemRef_of_eval_word {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {e : CExpr} {w : Nat} (hS : SRel X S d0 d rt) (hd : isDirectWordExpr S e = true)
    (he : ExprEvals X.ctx rt e (.word w) rt) :
    Expr.evalMemoryRefPreserving X.ctx rt e = pure (.word w, rt) := by
  have hev : Expr.evalFuel (e.orderFuel + 1) X.ctx rt e = pure (.word w, rt) :=
    he (e.orderFuel + 1) (Nat.lt_succ_self _)
  unfold Expr.evalMemoryRefPreserving Expr.memoryRefOrValue
  cases e with
  | var y =>
      simp only [isDirectWordExpr] at hd
      have hnr := lookupMemoryRef_none_of_direct hS hd
      simp only [Expr.memoryRefOrValueFuel, hnr, hev]; rfl
  | ternary _ _ _ | index _ _ => simp [isDirectWordExpr] at hd
  | _ => simp only [Expr.memoryRefOrValueFuel, hev]; rfl

private theorem evalMemRef_of_revert {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {e : CExpr} {rd : RevertData} (hS : SRel X S d0 d rt) (hd : isDirectWordExpr S e = true)
    (he : ExprReverts X.ctx rt e rd) :
    Expr.evalMemoryRefPreserving X.ctx rt e = throw (SolidityFailure.revert rd) := by
  have hrev : Expr.evalFuel (e.orderFuel + 1) X.ctx rt e = throw (SolidityFailure.revert rd) :=
    he (e.orderFuel + 1) (Nat.lt_succ_self _)
  unfold Expr.evalMemoryRefPreserving Expr.memoryRefOrValue
  cases e with
  | var y =>
      simp only [isDirectWordExpr] at hd
      have hnr := lookupMemoryRef_none_of_direct hS hd
      simp only [Expr.memoryRefOrValueFuel, hnr, hrev]; rfl
  | ternary _ _ _ | index _ _ => simp [isDirectWordExpr] at hd
  | _ => simp only [Expr.memoryRefOrValueFuel, hrev]; rfl

private theorem listUpdateAt?_eq_set {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), i < xs.length → listUpdateAt? xs i v = some (xs.set i v)
  | [], _, _, hi => by cases hi
  | _ :: _, 0, _, _ => rfl
  | head :: rest, i + 1, v, hi => by
      change (match listUpdateAt? rest i v with | some u => some (head :: u) | none => none) =
        some (head :: rest.set i v)
      rw [listUpdateAt?_eq_set rest i v (Nat.lt_of_succ_lt_succ hi)]

private theorem list_map_set_word :
    ∀ (ws : List Nat) (i w : Nat), (ws.map Value.word).set i (.word w) = (ws.set i w).map Value.word
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: rest, i + 1, w => by simp only [List.map_cons, List.set_cons_succ, list_map_set_word rest i w]

private theorem assignCell_write_words {ctx : Context} {rt : Runtime} {id i w : Nat}
    {ws : List Nat} (hld : rt.loadMemory? id = some (.tuple (ws.map Value.word)))
    (hi : i < ws.length) (hi256 : i < 2 ^ 256) :
    let u := { rt with memory := MemoryMap.insertLoop rt.memory id (.tuple ((ws.set i w).map Value.word)) }
    (ResolvedLValue.valueIndex (.memoryCell id) i).write ctx rt (.word w) = .ok u := by
  intro u
  have hnorm : SolidCore.Solidity.Shared.norm i = i := Nat.mod_eq_of_lt hi256
  have hupd : listUpdateAt? (ws.map Value.word) i (.word w) = some ((ws.set i w).map Value.word) := by
    rw [listUpdateAt?_eq_set _ _ _ (by simpa using hi), list_map_set_word]
  simp only [ResolvedLValue.write, ResolvedLValue.writeContainer, ResolvedLValue.read,
    ResolvedLValue.readRaw, Runtime.derefMemoryValue, hld, Runtime.memoryStoreValue,
    Value.isMemoryObject, Bool.false_eq_true, ↓reduceIte, Value.setIndex?, hnorm, hupd,
    Runtime.storeMemory?, storedValue_tuple_words, bind, Except.bind]
  rfl

private theorem assignCell_eval_word {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {ans : Answerer} {x : String} {id i w : Nat} {e : CExpr} {ws : List Nat}
    (hS : SRel X S d0 d rt) (hd : isDirectWordExpr S e = true)
    (hx : rt.lookupLocal? x = some (.memoryRef id))
    (hld : rt.loadMemory? id = some (.tuple (ws.map Value.word)))
    (hi : i < ws.length) (hi256 : i < 2 ^ 256) (he : ExprEvals X.ctx rt e (.word w) rt) :
    let u := { rt with memory := MemoryMap.insertLoop rt.memory id (.tuple ((ws.set i w).map Value.word)) }
    StmtEvalsA ans X.table X.ctx rt (.assign (.index (.var x) (.word i)) e) (.normal u) := by
  intro u
  have hnorm : SolidCore.Solidity.Shared.norm i = i := Nat.mod_eq_of_lt hi256
  have hb : rt.lookupStorageBase? x = none := by unfold Runtime.lookupStorageBase?; rw [hx]
  have hrhs : (if (LValue.index (.var x) (.word i)).wantsMemoryRefRhs rt = true
      then Expr.evalMemoryRefPreserving X.ctx rt e else Expr.eval X.ctx rt e) = pure (.word w, rt) := by
    split
    · exact evalMemRef_of_eval_word hS hd he
    · exact he (e.orderFuel + 1) (Nat.lt_succ_self _)
  have hres : (LValue.index (.var x) (.word i)).resolveWithRuntime X.ctx rt =
      pure (.valueIndex (.memoryCell id) i, rt) := by
    simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.orderFuel,
      Expr.resolveLValueFuel, Expr.evalFuel, hb, hx, Value.expectWord, Value.expectWordRaw,
      normWord, hnorm, ResolvedLValue.readRaw, SolI.ofExcept,
      liftM, monadLift, MonadLift.monadLift, MonadLiftT.monadLift,
      bind, Bind.bind, pure, Pure.pure, Except.bind,
      EvmCompiler.Simulation.Interaction.bind, EvmCompiler.Simulation.Interaction.pure]
  have hwr := assignCell_write_words (ctx := X.ctx) (w := w) hld hi hi256
  refine ⟨1, fun m hm => ?_⟩
  cases m with
  | zero => omega
  | succ _ =>
      rw [Stmt.eval]; dsimp only; rw [hrhs, runAns_bind, runAns_caught_ok ans _ _ rfl]; dsimp only
      rw [hres, runAns_bind, runAns_caught_ok ans _ _ rfl]; dsimp only
      simp only [ResolvedLValue.asStoragePath?, hwr, ite_self]; rfl

private theorem assignCell_eval_revert {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {ans : Answerer} {x : String} {i : Nat} {e : CExpr} {rd : RevertData}
    (hS : SRel X S d0 d rt) (hd : isDirectWordExpr S e = true) (he : ExprReverts X.ctx rt e rd) :
    StmtEvalsA ans X.table X.ctx rt (.assign (.index (.var x) (.word i)) e) (.reverted rt rd) := by
  have hrhs : (if (LValue.index (.var x) (.word i)).wantsMemoryRefRhs rt = true
      then Expr.evalMemoryRefPreserving X.ctx rt e else Expr.eval X.ctx rt e) =
      throw (SolidityFailure.revert rd) := by
    split
    · exact evalMemRef_of_revert hS hd he
    · exact he (e.orderFuel + 1) (Nat.lt_succ_self _)
  refine ⟨1, fun m hm => ?_⟩
  cases m with
  | zero => omega
  | succ _ =>
      rw [Stmt.eval]; dsimp only; rw [hrhs]; rfl

private theorem list_set_map_field {d d' : DenoteState} {m' : String} {b : Nat} :
    ∀ {fs : List MemField} {i : Nat}, i < fs.length →
      (∀ j (hj : j < fs.length), j ≠ i → (fs[j]'hj).val d' = (fs[j]'hj).val d) →
      ((fs.map (MemField.val d)).set i (lookupValue d'.bindings m')).map Value.word =
        (fs.set i ⟨some m', b⟩).map (fun f => Value.word (f.val d'))
  | [], _, hi, _ => by cases hi
  | f :: fs, 0, _, hne => by
      simp only [List.map_cons, List.set, MemField.val]
      congr 1; rw [List.map_map]; apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, Function.comp_apply]
        exact congrArg Value.word (hne (j + 1) (Nat.succ_lt_succ (by simpa using hj1)) (Nat.succ_ne_zero j)).symm
  | f :: fs, i + 1, hi, hne => by
      simp only [List.map_cons, List.set]
      have h0 : f.val d' = f.val d := hne 0 (Nat.zero_lt_succ _) (Nat.zero_ne_add_one i)
      rw [h0]; congr 1
      exact list_set_map_field (Nat.lt_of_succ_lt_succ hi)
        (fun j hj hji => hne (j + 1) (Nat.succ_lt_succ hj) (by omega))

private theorem nodup_mem_eq_of_c {M : List MemLinkSpec} {a b : MemLinkSpec}
    (hnd : (M.map (·.c)).Nodup) (ha : a ∈ M) (hb : b ∈ M) (hc : a.c = b.c) : a = b := by
  induction M with
  | nil => cases ha
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hb', hc.symm⟩) hnd.1
      · exact absurd (List.mem_map.mpr ⟨a, ha', hc⟩) hnd.1
      · exact ih hnd.2 ha' hb'

private theorem memReplace_c_eq {x : String} {lx' a : MemLinkSpec} (hc : lx'.c = x) :
    (if a.c == x then lx' else a).c = a.c := by
  split
  · rename_i he; simp only [beq_iff_eq] at he; exact hc.trans he.symm
  · rfl

private theorem mRel_fieldWrite_update {M : List MemLinkSpec} {d d' : DenoteState} {rt : Runtime}
    {x m' : String} {id i b : Nat} {lx : MemLinkSpec}
    (hM : MRel M d rt) (hlx : lx ∈ M) (hlxc : lx.c = x) (hfr : lx.frozen = false)
    (hid : rt.lookupLocal? x = some (.memoryRef id)) (hi : i < lx.fields.length)
    (hmb : lookupValue d'.bindings m' < 2 ^ b) (hb256 : b ≤ 256)
    (hother : ∀ l ∈ M, l.c ≠ x → ∀ f ∈ l.fields, f.val d' = f.val d)
    (hsame : ∀ j (hj : j < lx.fields.length), j ≠ i → (lx.fields[j]'hj).val d' = (lx.fields[j]'hj).val d) :
    let u := { rt with memory := MemoryMap.insertLoop rt.memory id (.tuple (((lx.fields.map (MemField.val d)).set i (lookupValue d'.bindings m')).map Value.word)) }
    MRel (memReplace M x { lx with fields := lx.fields.set i ⟨some m', b⟩ }) d' u := by
  intro u
  set lx' : MemLinkSpec := { lx with fields := lx.fields.set i ⟨some m', b⟩ }
  have hmapC : (memReplace M x lx').map (·.c) = M.map (·.c) := by
    rw [memReplace, List.map_map]; exact List.map_congr_left fun a _ => memReplace_c_eq hlxc
  refine ⟨hmapC ▸ hM.1, fun l hl => ?_, fun l₁ h1 l₂ h2 id₁ id₂ hne12 hfr1 k1 k2 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl; split
    · obtain ⟨id', hlt', hlu', _, hba⟩ := hM.2.1 lx hlx
      have hid' : id' = id := by rw [hlxc] at hlu'; rw [hid] at hlu'; cases hlu'; rfl
      refine ⟨id, hid' ▸ hlt', by simpa [u, Runtime.lookupLocal?, lx', hlxc] using hid, ?_, ?_⟩
      · have hldu : u.loadMemory? id = some (.tuple (((lx.fields.map (MemField.val d)).set i (lookupValue d'.bindings m')).map Value.word)) := by
          simp [u, Runtime.loadMemory?, MemoryMap.lookup?, MemoryMap.insertLoop]
        rw [hldu]; exact congrArg (some ∘ Value.tuple) (list_set_map_field hi hsame)
      · intro f hf; obtain ⟨j, hj, hfj⟩ := List.getElem_of_mem hf
        have hj' : j < lx.fields.length := by simpa [lx'] using hj
        by_cases hji : j = i
        · subst hji; simp only [lx', List.getElem_set_self hj] at hfj; subst hfj
          exact ⟨by simpa [MemField.val] using hmb, hb256⟩
        · simp only [lx', List.getElem_set_ne (Ne.symm hji) hj] at hfj; subst hfj
          rw [hsame j hj' hji]; exact hba _ (List.getElem_mem hj')
    · rename_i hne; simp only [beq_iff_eq] at hne
      obtain ⟨ida, hlt, hlu, hld, hba⟩ := hM.2.1 a ha
      have hidne : ida ≠ id := fun e => hM.2.2 lx hlx a ha id ida (hlxc.symm ▸ Ne.symm hne) hfr (hlxc ▸ hid) hlu e.symm
      refine ⟨ida, hlt, hlu, ?_, fun f hf => by rw [hother a ha hne f hf]; exact hba f hf⟩
      have hld' : u.loadMemory? ida = rt.loadMemory? ida := by
        simp [u, Runtime.loadMemory?, MemoryMap.lookup?, MemoryMap.insertLoop, Std.HashMap.getElem?_insert,
          beq_iff_eq, Ne.symm hidne]
      rw [hld', hld]; congr 1; exact congrArg Value.tuple (List.map_congr_left fun f hf => by rw [hother a ha hne f hf])
  · obtain ⟨a1, ha1, rfl⟩ := List.mem_map.mp h1; obtain ⟨a2, ha2, rfl⟩ := List.mem_map.mp h2
    have h1f : (if a1.c == x then lx' else a1).frozen = a1.frozen := by
      split
      · rename_i he; simp only [beq_iff_eq] at he; rw [nodup_mem_eq_of_c hM.1 ha1 hlx (he.trans hlxc.symm)]
      · rfl
    have hlx'c : lx'.c = x := hlxc
    rw [memReplace_c_eq hlx'c, memReplace_c_eq hlx'c] at hne12
    rw [memReplace_c_eq hlx'c] at k1; rw [memReplace_c_eq hlx'c] at k2; rw [h1f] at hfr1
    exact hM.2.2 a1 ha1 a2 ha2 id₁ id₂ hne12 hfr1 k1 k2

private theorem not_mem_asg_other_fields {M : List MemLinkSpec} {d d' : DenoteState}
    {oracle : DenoteOracle} {fields : List Field} {ms : List VeritySolidCore.Direct.MStmt}
    {x : String} {i : Nat} {lx : MemLinkSpec} (hlx : lx ∈ M) (_hlxc : lx.c = x)
    (he : execStmtList oracle fields d ms = .continue d')
    (hl4 : ∀ l ∈ M, ∀ j (hj : j < l.fields.length), (l.c = x → j ≠ i) →
      ∀ nm, (l.fields[j]'hj).m = some nm → nm ∉ asgL ms) :
    (∀ l ∈ M, l.c ≠ x → ∀ f ∈ l.fields, f.val d' = f.val d) ∧
    (∀ j (hj : j < lx.fields.length), j ≠ i → (lx.fields[j]'hj).val d' = (lx.fields[j]'hj).val d) := by
  constructor
  · intro l hl hne f hf; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
    cases hfm : (l.fields[j]'hj).m with
    | none => simp [MemField.val, hfm]
    | some nm =>
        simp only [MemField.val, hfm]
        exact execStmtList_preserves_unwritten_binding
          (by rw [← asgL_eq]; exact hl4 l hl j hj (fun e => absurd e hne) nm hfm) he
  · intro j hj hji
    cases hfm : (lx.fields[j]'hj).m with
    | none => simp [MemField.val, hfm]
    | some nm =>
        simp only [MemField.val, hfm]
        exact execStmtList_preserves_unwritten_binding
          (by rw [← asgL_eq]; exact hl4 lx hlx j hj (fun _ => hji) nm hfm) he

/-- **In-place field write on an UNFROZEN link (`assign (index (var x) (word i)) e`)**:
    REQUIRES `lx.frozen = false` (rejects Program A!). Updates field `i` of `lx` to `(some m', b)`.
    Because `lx.frozen = false`, `MRel` guarantees `lx`'s object id is disjoint from every other
    live link in `M`. -/
theorem stmtOKM_memFieldWrite {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {x m' : String} {i b : Nat} {nr isAssign : Bool} {lx : MemLinkSpec}
    {pre : List VeritySolidCore.Direct.MStmt} {em : VeritySolidCore.Direct.MExpr} {e : CExpr}
    (hlx : lx ∈ M) (hlxc : lx.c = x) (hfr : lx.frozen = false)
    (hi : i < lx.fields.length) (hi256 : i < 2 ^ 256) (hb256 : b ≤ 256)
    (hd : isDirectWordExpr S e = true) (he : ExprOK X S pre em e b nr)
    (hnsm : noStateMutMStmts pre = true)
    (hsv : ∀ s ∈ sv, s ∉ asgL (pre ++ [if isAssign then (.assignVar m' em : VeritySolidCore.Direct.MStmt) else .letVar m' em]))
    (hmS : m' ∉ S.mnames)
    (hl4 : ∀ l ∈ M, ∀ j (hj : j < l.fields.length), (l.c = x → j ≠ i) →
      ∀ nm, (l.fields[j]'hj).m = some nm →
        nm ∉ asgL (pre ++ [if isAssign then (.assignVar m' em : VeritySolidCore.Direct.MStmt) else .letVar m' em])) :
    let bindS : VeritySolidCore.Direct.MStmt := if isAssign then .assignVar m' em else .letVar m' em
    StmtOKM X A gas ans true cap cap noAlias sv S M
      S (memReplace M x { lx with fields := lx.fields.set i ⟨some m', b⟩ }) true false md
      (pre ++ [bindS]) (.assign (.index (.var x) (.word i)) e) := by
  intro bindS d0 d rt ⟨hR, hM⟩
  obtain ⟨id, _, hlu, hld, _⟩ := hM.2.1 lx hlx; rw [hlxc] at hlu
  rcases he d0 d rt hR.base.srel with ⟨d1, hpre, hS1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hpre, hcrev, hrag⟩
  · have hbind : execStmtList X.oracle X.fields d (pre ++ [bindS]) =
        .continue { d1 with bindings := bindValue d1.bindings m' v } := by
      rw [Proofs.ModularCalls.execStmtList_append, hpre]; dsimp only
      cases isAssign <;> simp [bindS, Denote.execStmtList, Denote.execStmt, hev]
    set d2 := { d1 with bindings := bindValue d1.bindings m' v }
    have hns := execStmtList_noStateMut pre hnsm hR.base.coh hpre
    have hS2 : SRel X S d0 d2 rt := hS1.bind v hmS
    have hld' : rt.loadMemory? id = some (.tuple ((lx.fields.map (MemField.val d)).map Value.word)) := by rw [List.map_map]; exact hld
    set u := { rt with memory := MemoryMap.insertLoop rt.memory id (.tuple (((lx.fields.map (MemField.val d)).set i v).map Value.word)) }
    have hEv := assignCell_eval_word (ans := ans) hR.base.srel hd hlu hld' (by simpa using hi) hi256 hce
    have hveq : lookupValue d2.bindings m' = v := lookupValue_bindValue_eq d1.bindings m' v
    obtain ⟨hother, hsame⟩ := not_mem_asg_other_fields hlx hlxc hbind hl4
    refine ⟨_, hEv, ?_⟩; rw [hbind]
    have hR2 : SRelEA X A gas cap noAlias sv S d0 d2 u :=
      let ⟨hws, hwc⟩ := hR.base.wr
      ⟨⟨hS2.relocal (rt' := u) (fun _ _ => rfl) rfl hS2.frames, hR.base.wf,
        ⟨fun s hs => by simpa [d2, u, hns.1] using hws s hs, fun a ha => by simpa [d2, u, hns.2.1] using hwc a ha⟩,
        fun h0 a ha => by simpa [d2, hns.2.1] using hR.base.seedCode h0 a ha, hns.2.2.1.trans hR.base.adv,
        hns.2.2.2.1.trans hR.base.gasEq, hns.2.2.2.2.1, hns.2.2.2.2.2 ▸ hR.base.fmp⟩,
       fun s hs => by simpa [SelfVarsOK, d2, execStmtList_preserves_unwritten_binding (by rw [← asgL_eq]; exact hsv s hs) hbind, hS1.env.this.trans hR.base.srel.env.this.symm] using hR.svOK s hs,
       hR.naOK, fun a => by simpa [d2, hns.2.1] using hR.code256 a⟩
    have hM2 := mRel_fieldWrite_update hM hlx hlxc hfr hlu hi (hveq ▸ hvb) hb256 hother hsame
    exact ⟨⟨⟨⟨rfl, hR2.base.srel, ⟨rfl, fun _ _ _ h => h⟩⟩, fun _ => hR2.base⟩,
      fun _ => ⟨hR2.svOK, hR2.naOK, hR2.code256⟩⟩, hveq ▸ hM2⟩
  · have hrev : execStmtList X.oracle X.fields d (pre ++ [bindS]) = .revertWithData bytes := by
      rw [Proofs.ModularCalls.execStmtList_append, hpre]
    refine ⟨_, assignCell_eval_revert (ans := ans) hR.base.srel hd hcrev, ?_⟩
    rw [hrev]; exact ⟨⟨⟨hrag, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩

/-! ## Container rules (`block`, `nil`, `cons`, `captureVoid`) -/

theorem stmtListOKM_nil {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {noAlias sv : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode} :
    StmtListOKM X A gas ans true cap cap noAlias sv S M S M true false md [] [] := by
  intro d0 d rt ⟨hR, hM⟩
  refine ⟨.normal rt, stmtListEvalsA_nil ans X.table X.ctx rt, ?_, hM⟩
  rw [execStmtList_nil]
  exact ⟨⟨⟨rfl, hR.base.srel, ⟨rfl, fun _ _ _ h => h⟩⟩, fun _ => hR.base⟩,
    fun _ => ⟨hR.svOK, hR.naOK, hR.code256⟩⟩

theorem stmtListOKM_cons {X : DCtx} {A : Adv} {gas cap1 cap2 cap3 : Nat} {ans : Answerer}
    {keepE2 ft2 rv2 : Bool} {noAlias sv : List String}
    {S1 S2 S3 : DScope} {M1 M2 M3 : List MemLinkSpec} {md : Mode}
    {ms1 ms2 : List VeritySolidCore.Direct.MStmt} {s : CStmt} {ss : List CStmt}
    (hmd : ModeOK md rv2)
    (h1 : StmtOKM X A gas ans true cap1 cap2 noAlias sv S1 M1 S2 M2 true false md ms1 s)
    (h2 : StmtListOKM X A gas ans keepE2 cap2 cap3 noAlias sv S2 M2 S3 M3 ft2 rv2 md ms2 ss) :
    StmtListOKM X A gas ans keepE2 cap1 cap3 noAlias sv S1 M1 S3 M3 ft2 rv2 md (ms1 ++ ms2) (s :: ss) := by
  intro d0 d rt hRM
  obtain ⟨r1, hev1, hO1, hM1⟩ := h1 d0 d rt hRM
  rw [Proofs.ModularCalls.execStmtList_append]
  cases hm1 : execStmtList X.oracle X.fields d ms1 with
  | «continue» d1 =>
      rw [hm1] at hO1 hM1; dsimp only
      cases r1 with
      | normal rt1 =>
          obtain ⟨hsv1, hna1, hc1⟩ := hO1.2 rfl
          obtain ⟨r2, hev2, hO2, hM2⟩ := h2 d0 d1 rt1 ⟨⟨hO1.1.2 rfl, hsv1, hna1, hc1⟩, hM1⟩
          refine ⟨r2, stmtListEvalsA_cons_normal hev1 hev2, ?_, hM2⟩
          cases hm2 : execStmtList X.oracle X.fields d1 ms2 <;> rw [hm2] at hO2 <;> cases r2 <;> try exact hO2
          · exact ⟨⟨⟨hO2.1.1.1, hO2.1.1.2.1, hO1.1.1.2.2.trans hO2.1.1.2.2⟩, hO2.1.2⟩, hO2.2⟩
          · cases md with
            | calleePtr r' m' lay => exact absurd rfl (hmd r' m' lay)
            | _ => exact hO2
      | returned _ _ =>
          cases md with
          | entry _ => cases hO1.1.1
          | callee _ => exact absurd hO1.1.1.1 (by decide)
          | calleePtr _ _ _ => exact absurd hO1.1.1.1 (by decide)
      | broke _ | continued _ | reverted _ _ | selfdestructed _ => cases hO1.1.1
  | stop _ =>
      rw [hm1] at hO1; cases r1 <;> (try cases hO1.1.1)
      refine ⟨_, stmtListEvalsA_cons_abrupt hev1 (fun _ h => by cases h), ?_, trivial⟩
      exact ⟨⟨hO1.1.1, fun _ => trivial⟩, fun _ => trivial⟩
  | revertWithData _ =>
      rw [hm1] at hO1; cases r1 <;> (try cases hO1.1.1)
      refine ⟨_, stmtListEvalsA_cons_abrupt hev1 (fun _ h => by cases h), ?_, trivial⟩
      exact ⟨⟨hO1.1.1, fun _ => trivial⟩, fun _ => trivial⟩
  | «return» _ _ | revert => rw [hm1] at hO1; cases r1 <;> cases hO1.1.1

theorem noAlias_pushScope {noAlias : List String} {rt : Runtime}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) rt.pushScope.locals := by
  intro f hf kv hkv hx; simp only [Runtime.pushScope, List.mem_cons] at hf
  rcases hf with rfl | hfs
  · cases hkv
  · exact h f hfs kv hkv hx

private theorem noAlias_popScopeM {noAlias : List String} {rt : Runtime}
    (h : NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals) :
    NoStorageAliasIn (fun x => noAlias.contains x = true) rt.popScope.locals := by
  cases hl : rt.locals with
  | nil => simp [Runtime.popScope, hl]; intro _ hf; cases hf
  | cons _ fs =>
      intro f hf kv hkv hx; simp only [Runtime.popScope, hl] at hf
      exact h f (hl ▸ List.mem_cons_of_mem _ hf) kv hkv hx

private theorem sRelEA_popBlock {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias sv : List String}
    {S' : DScope} {d0 d : DenoteState} {rt rt' : Runtime} {D : List String}
    (hR : SRelEA X A gas cap noAlias sv S' d0 d rt') (hsh : Shape D rt.pushScope.locals rt'.locals)
    (hfr : rt.locals ≠ []) :
    SRelEA X A gas cap noAlias sv (S'.filterC D) d0 d rt'.popScope ∧ Shape [] rt.locals rt'.popScope.locals := by
  obtain ⟨hE, hsh'⟩ := hR.base.popScope hsh (DScope.filterC_le S' D) (DScope.filterC_fresh S' D) hfr
  exact ⟨⟨hE, hR.svOK, noAlias_popScopeM hR.naOK, hR.code256⟩, hsh'⟩

/-- **Block rule for `StmtOKM`**: pushes scope, runs body, pops scope, and filters both `S'` and `M'`
    by `declsOfListM ss`. -/
theorem stmtOKM_block {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias sv : List String}
    {S S' : DScope} {M M' : List MemLinkSpec} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {ss : List CStmt}
    (hmd : ModeOK md rv)
    (h : StmtListOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft rv md ms ss) :
    StmtOKM X A gas ans keepE cap cap' noAlias sv S M
      (S'.filterC (declsOfListM ss)) (memFilterC M' (declsOfListM ss)) ft rv md ms (.block ss) := by
  intro d0 d rt ⟨hR, hM⟩
  have hpush : SRelM X A gas cap noAlias sv S M d0 d rt.pushScope :=
    ⟨⟨hR.base.pushScope, hR.svOK, noAlias_pushScope hR.naOK, hR.code256⟩, hM.pushScope⟩
  obtain ⟨r, hev, hO, hM'⟩ := h d0 d rt.pushScope hpush
  refine ⟨r.mapRuntime Runtime.popScope, stmtEvalsA_block hev, ?_⟩
  cases hm : execStmtList X.oracle X.fields d ms with
  | «continue» d' =>
      rw [hm] at hO hM'
      cases r with
      | normal rt' =>
          have hsh := hO.1.1.2.2
          have hpopM := MRel.popScope hM' hsh
          have hpopS := hO.1.1.2.1.popBlock hsh (DScope.filterC_le S' _) (DScope.filterC_fresh S' _) hR.base.srel.frames
          refine ⟨⟨⟨⟨hO.1.1.1, hpopS.1, hpopS.2⟩, fun hke => ?_⟩, fun hke => ?_⟩, hpopM⟩
          · obtain ⟨hsv, hna, hc⟩ := hO.2 hke
            exact (sRelEA_popBlock ⟨hO.1.2 hke, hsv, hna, hc⟩ hsh hR.base.srel.frames).1.base
          · obtain ⟨hsv, hna, hc⟩ := hO.2 hke
            have hEA := (sRelEA_popBlock ⟨hO.1.2 hke, hsv, hna, hc⟩ hsh hR.base.srel.frames).1
            exact ⟨hEA.svOK, hEA.naOK, hEA.code256⟩
      | returned rt' vs =>
          cases md with
          | entry _ => cases hO.1.1
          | callee _ =>
              refine ⟨⟨⟨hO.1.1, fun hk => ?_⟩, fun hk => hO.2 hk⟩, trivial⟩
              have h := hO.1.2 hk; exact ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩
          | calleePtr r' m' lay => exact absurd rfl (hmd r' m' lay)
      | _ => cases hO.1.1
  | stop _ =>
      rw [hm] at hO; cases r <;> (try cases hO.1.1)
      exact ⟨hO, trivial⟩
  | revertWithData _ =>
      rw [hm] at hO; cases r <;> (try cases hO.1.1)
      exact ⟨hO, trivial⟩
  | «return» _ _ | revert => rw [hm] at hO; cases r <;> cases hO.1.1

/-- **`captureReturn outs body` with void body (`rv = false`, no declarations in `body`)**. -/
theorem stmtOKM_captureVoid {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias sv outs : List String}
    {S S' : DScope} {M M' : List MemLinkSpec} {md : Mode}
    {ms : List VeritySolidCore.Direct.MStmt} {body : CStmt}
    (h : StmtOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft false (.callee []) ms body)
    (hD : declsOfM body = []) :
    StmtOKM X A gas ans keepE cap cap' noAlias sv S M S' M' ft false md ms (.captureReturn outs body) := by
  intro d0 d rt hRM
  obtain ⟨r, hev, hO, hM'⟩ := h d0 d rt hRM
  have hev' : StmtEvalsA ans X.table X.ctx rt (.captureReturn outs body) r := by
    obtain ⟨n, hn⟩ := hev; refine ⟨n + 1, fun m hm => ?_⟩
    cases m with
    | zero => omega
    | succ k =>
        rw [Stmt.eval, runAns_bind, hn k (by omega)]
        cases r with
        | returned _ _ =>
            cases hm' : execStmtList X.oracle X.fields d ms <;> rw [hm'] at hO
            · exact absurd hO.1.1.1 (by decide)
            all_goals exact absurd hO.1.1 (by simp [OutRel])
        | _ => rfl
  refine ⟨r, hev', ?_, hM'⟩
  cases hm' : execStmtList X.oracle X.fields d ms <;> rw [hm'] at hO <;> cases r <;> try exact hO
  · rw [hD] at hO; exact hO
  · exact absurd hO.1.1.1 (by decide)
  · cases hO.1.1

end VscExt

