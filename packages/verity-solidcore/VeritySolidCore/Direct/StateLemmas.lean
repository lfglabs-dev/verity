import VeritySolidCore.Direct.Judgments

/-!
# The direct state relation under the model's administrative steps

`SRel` survives what a model prelude does besides computing values: binding a fresh
temporary, writing scratch memory. On the SolidCore side it depends on the runtime only
through its locals and its state, so scopes pushed and popped around a block keep it.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core

theorem find_filter_ne (b : Env) {x y : String} (h : y ≠ x) :
    (b.filter (fun e => e.1 != x)).find? (fun e => e.1 == y) = b.find? (fun e => e.1 == y) := by
  induction b with
  | nil => rfl
  | cons e es ih =>
      by_cases hx : e.1 = x
      · have hy : (x == y) = false := by simp [Ne.symm h]
        simp [hx, hy, ih]
      · by_cases hy : e.1 = y
        · have hyx : ¬ y = x := h
          simp [hy, hyx]
        · simp [hx, hy, ih]

theorem lookupValue_bindValue_eq (b : Env) (x : String) (v : Nat) :
    lookupValue (bindValue b x v) x = v := by
  simp [lookupValue, bindValue]

theorem lookupValue_bindValue_ne (b : Env) {x y : String} (v : Nat) (h : y ≠ x) :
    lookupValue (bindValue b x v) y = lookupValue b y := by
  have h1 : ((x, v).1 == y) = false := by simpa using Ne.symm h
  simp only [lookupValue, bindValue, List.find?_cons, h1, find_filter_ne b h]

theorem immutables_storeSlot (st : State) (s v : Word) :
    (st.storeSlot s v).immutables = st.immutables := rfl

theorem immutables_storeFieldWord (st : State) (f : StorageField) (v : Word) :
    (st.storeFieldWord f v).immutables = st.immutables := by
  unfold State.storeFieldWord State.storeFieldSlot
  split <;> split <;> rfl

theorem events_storeSlot (st : State) (s v : Word) :
    (st.storeSlot s v).events = st.events := rfl

theorem events_storeFieldWord (st : State) (f : StorageField) (v : Word) :
    (st.storeFieldWord f v).events = st.events := by
  unfold State.storeFieldWord State.storeFieldSlot
  split <;> split <;> rfl

theorem mem_cnames_local {S : DScope} {l : LocalLink} (hl : l ∈ S.locals) : l.c ∈ S.cnames :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))

theorem mem_cnames_ptr {S : DScope} {p : PtrLink} (hp : p ∈ S.ptrs) : p.c ∈ S.cnames :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem mem_cnames_env {S : DScope} {e : String × EnvW} (he : e ∈ S.envs) : e.1 ∈ S.cnames :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))

theorem mem_cnames_ref {S : DScope} {c : String} (hc : c ∈ S.refs) : c ∈ S.cnames :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))

theorem mem_cnames_fb {S : DScope} {x : String × Nat × Nat} (hx : x ∈ S.fb) : x.1 ∈ S.cnames :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨x, hx, rfl⟩)))

/-- Binding a model name the scope does not constrain keeps the relation. -/
theorem SRel.bind {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime} {x : String}
    (v : Nat) (h : SRel X S d0 d rt) (hx : x ∉ S.mnames) :
    SRel X S d0 { d with bindings := bindValue d.bindings x v } rt := by
  have hl : ∀ l ∈ S.locals, l.m ≠ x := fun l hl he =>
    hx (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, he⟩)))
  have hk : ∀ k ∈ S.consts, k.1 ≠ x := fun k hk he =>
    hx (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, hk, he⟩)))
  have hp : ∀ p ∈ S.ptrs, p.src ≠ some x := fun p hp he =>
    hx (List.mem_append_right _ (List.mem_filterMap.mpr ⟨p, hp, he⟩))
  refine ⟨h.storage, fun l hm => ?_, fun p hm => ?_, fun k hm => ?_, h.envs, ?_, h.ctxEnv,
    h.errors, h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  · rw [lookupValue_bindValue_ne _ _ (hl l hm)]; exact h.locals l hm
  · have hs : p.slotAt { d with bindings := bindValue d.bindings x v } = p.slotAt d := by
      unfold PtrLink.slotAt
      cases hq : p.src with
      | none => rfl
      | some m =>
          have hne : m ≠ x := fun e => hp p hm (by rw [hq, e])
          dsimp only
          rw [lookupValue_bindValue_ne _ _ hne]
    rw [hs]; exact h.ptrs p hm
  · rw [lookupValue_bindValue_ne _ _ (hk k hm)]; exact h.consts k hm
  · obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := h.env
    exact ⟨a, b, c, e, f, g, i, j, k, m⟩

/-- A memory write disjoint from `[64, 96)` keeps the relation. -/
theorem SRel.mstore {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (o v : Nat) (h : SRel X S d0 d rt) (ho : 64 + 32 ≤ o ∨ o + 32 ≤ 64) :
    SRel X S d0 { d with world := d.world.writePhysicalMemoryValue o v } rt := by
  obtain ⟨a, b, c, e, f, g, i, j, k, m⟩ := h.env
  refine ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, ⟨a, b, c, e, f, g, i, j, k, m⟩,
    h.ctxEnv, h.errors, h.frames, h.refs, h.fb, h.imm, h.logs, fun fp hfp => ?_, h.cleanBool, h.smallArr⟩
  obtain ⟨hm64, hcoh⟩ := h.fmp fp hfp
  refine ⟨?_, Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryWord_coherent _ _ _⟩
  rw [Verity.ContractState.writePhysicalMemoryValue,
    Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryWord_outside _ _ _ _ hcoh ho]
  exact hm64

/-- The relation reads the runtime through its locals and its state only. -/
theorem SRel.congr_rt {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt rt' : Runtime}
    (h : SRel X S d0 d rt) (hl : rt'.locals = rt.locals) (hs : rt'.state = rt.state) :
    SRel X S d0 d rt' := by
  refine ⟨?_, fun l hm => ?_, fun p hm => ?_, h.consts, fun e hm => ?_, h.env, h.ctxEnv,
    h.errors, hl ▸ h.frames, fun c hm => ?_, fun x hm => ?_, hs ▸ h.imm,
    h.logs.congr rfl (by rw [hs]), h.fmp, h.cleanBool, h.smallArr⟩
  · rw [hs]; exact h.storage
  · simpa [Runtime.lookupLocal?, hl] using h.locals l hm
  · simpa [Runtime.lookupLocal?, hl] using h.ptrs p hm
  · simpa [Runtime.lookupLocal?, hl] using h.envs e hm
  · simpa [Runtime.lookupLocal?, hl] using h.refs c hm
  · simpa [Runtime.lookupLocal?, hl] using h.fb x hm

theorem SRel.pushScope {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X S d0 d rt) : SRel X S d0 d rt.pushScope := by
  refine ⟨h.storage, fun l hm => ?_, fun p hm => ?_, h.consts, fun e hm => ?_, h.env, h.ctxEnv,
    h.errors, by simp [Runtime.pushScope], fun c hm => ?_, fun x hm => ?_, h.imm, h.logs, h.fmp,
    h.cleanBool, h.smallArr⟩
  · simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using
      h.locals l hm
  · simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using
      h.ptrs p hm
  · simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using
      h.envs e hm
  · simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using
      h.refs c hm
  · simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using
      h.fb x hm

/-- The value of a word-linked local. -/
theorem SRel.local_eval {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X S d0 d rt) {l : LocalLink} (hl : l ∈ S.locals) (hf : l.fb32 = false) :
    ExprEvals X.ctx rt (Expr.var l.c) (Value.word (lookupValue d.bindings l.m)) rt := by
  have h1 := (h.locals l hl).1
  simp only [LocalLink.val, hf, Bool.false_eq_true, ↓reduceIte] at h1
  exact exprEvals_var_word h1

/-- The value of a `bytes32`-linked local. -/
theorem SRel.local_eval_fb32 {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X S d0 d rt) {l : LocalLink} (hl : l ∈ S.locals) (hf : l.fb32 = true) :
    ExprEvals X.ctx rt (Expr.var l.c) (Value.fixedBytes 32 (lookupValue d.bindings l.m)) rt := by
  have h1 := (h.locals l hl).1
  simp only [LocalLink.val, hf, ↓reduceIte] at h1
  exact exprEvals_var_fb h1

/-- The storage base of a pointer local. -/
theorem SRel.ptr_base {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X S d0 d rt) {p : PtrLink} (hp : p ∈ S.ptrs) :
    rt.lookupStorageBase? p.c = some (StorageBase.slot (p.slotAt d) p.layout) := by
  simp [Runtime.lookupStorageBase?, h.ptrs p hp]

/-- Two relations on the same runtime agree on a pointer's slot. -/
theorem SRel.slotAt_eq {X : DCtx} {S S' : DScope} {d0 d d0' d' : DenoteState} {rt : Runtime}
    {p : PtrLink} (h : SRel X S d0 d rt) (h' : SRel X S' d0' d' rt) (hp : p ∈ S.ptrs)
    (hp' : p ∈ S'.ptrs) : p.slotAt d = p.slotAt d' := by
  have e := (h.ptrs p hp).1.symm.trans (h'.ptrs p hp').1
  simp only [Option.some.injEq, Value.storageSlotRef.injEq] at e
  exact e.1

/-! ## Scopes -/

/-- A smaller scope constrains less. -/
theorem SRel.mono {X : DCtx} {S S' : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X S' d0 d rt) (hle : S.Le S') : SRel X S d0 d rt :=
  ⟨h.storage, fun l hl => h.locals l (hle.locals l hl), fun p hp => h.ptrs p (hle.ptrs p hp),
    fun k hk => h.consts k (hle.consts k hk), fun e he => h.envs e (hle.envs e he), h.env,
    h.ctxEnv, h.errors, h.frames, fun c hc => h.refs c (hle.refs c hc),
    fun x hx => h.fb x (hle.fb x hx), h.imm, h.logs, fun fp hfp => h.fmp fp (hle.fmp fp hfp),
    h.cleanBool, fun s hs => h.smallArr s (hle.smallArr s hs)⟩

theorem DScope.Le.refl (S : DScope) : S.Le S :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h⟩

theorem DScope.Le.trans {S1 S2 S3 : DScope} (h1 : S1.Le S2) (h2 : S2.Le S3) : S1.Le S3 :=
  ⟨fun l h => h2.locals l (h1.locals l h), fun p h => h2.ptrs p (h1.ptrs p h),
    fun k h => h2.consts k (h1.consts k h), fun e h => h2.envs e (h1.envs e h),
    fun c h => h2.refs c (h1.refs c h), fun x h => h2.fb x (h1.fb x h),
    fun fp h => h2.fmp fp (h1.fmp fp h), fun s h => h2.smallArr s (h1.smallArr s h)⟩

/-! ## Frame shapes -/

theorem Shape.refl (D : List String) (L : LocalEnv) : Shape D L L :=
  ⟨rfl, fun _ _ _ h => h⟩

theorem Shape.mono {D D' : List String} {L L' : LocalEnv} (h : Shape D L L')
    (hD : ∀ c ∈ D, c ∈ D') : Shape D' L L' :=
  ⟨h.1, fun i c hi hn => h.2 i c (fun h0 hc => hi h0 (hD c hc)) hn⟩

theorem Shape.trans {D1 D2 : List String} {L1 L2 L3 : LocalEnv} (h1 : Shape D1 L1 L2)
    (h2 : Shape D2 L2 L3) : Shape (D1 ++ D2) L1 L3 :=
  ⟨h2.1.trans h1.1, fun i c hi hn =>
    h2.2 i c (fun h0 hc => hi h0 (List.mem_append_right _ hc))
      (h1.2 i c (fun h0 hc => hi h0 (List.mem_append_left _ hc)) hn)⟩

theorem frameLookup_cons_zero (f : Frame) (L : LocalEnv) (c : String) :
    frameLookup (f :: L) 0 c = Frame.lookup? f c := rfl

theorem frameLookup_cons_succ (f : Frame) (L : LocalEnv) (i : Nat) (c : String) :
    frameLookup (f :: L) (i + 1) c = frameLookup L i c := rfl

/-- Declaring `x` in the head frame. -/
theorem Shape.declare {D : List String} {L : LocalEnv} {x : String} (v : Value)
    (hx : x ∈ D) (hL : L ≠ []) : Shape D L (LocalEnv.declare L x v) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons f L =>
      refine ⟨rfl, fun i c hi hn => ?_⟩
      cases i with
      | zero =>
          have hc : c ≠ x := fun h => hi rfl (h ▸ hx)
          simp only [LocalEnv.declare, frameLookup_cons_zero, Frame.lookup?] at hn ⊢
          simp [Ne.symm hc, hn]
      | succ i => simpa [LocalEnv.declare, frameLookup_cons_succ] using hn

theorem frame_assign_none {f f' : Frame} {x : String} {v : Value}
    (h : Frame.assign? f x v = some f') (c : String) :
    Frame.lookup? f c = none → Frame.lookup? f' c = none := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at h
  | cons p f ih =>
      obtain ⟨n, w⟩ := p
      simp only [Frame.assign?] at h
      split at h
      · rename_i hn
        cases h
        simp only [Frame.lookup?]
        split
        · simp
        · exact id
      · split at h
        · rename_i g hg
          cases h
          simp only [Frame.lookup?]
          split
          · simp
          · exact ih hg
        · cases h

/-- An assignment keeps the shape. -/
theorem Shape.assign {D : List String} : ∀ {L L' : LocalEnv} {x : String} {v : Value},
    LocalEnv.assign? L x v = some L' → Shape D L L'
  | [], _, _, _, h => by simp [LocalEnv.assign?] at h
  | f :: L, L', x, v, h => by
      simp only [LocalEnv.assign?] at h
      split at h
      · rename_i f' hf
        cases h
        refine ⟨rfl, fun i c _ hn => ?_⟩
        cases i with
        | zero => exact frame_assign_none hf c hn
        | succ i => exact hn
      · split at h
        · rename_i L2 hL2
          cases h
          have ih := Shape.assign (D := []) hL2
          refine ⟨by simp [ih.1], fun i c _ hn => ?_⟩
          cases i with
          | zero => exact hn
          | succ i => exact ih.2 i c (by simp) hn
        · cases h

end VeritySolidCore.Direct
