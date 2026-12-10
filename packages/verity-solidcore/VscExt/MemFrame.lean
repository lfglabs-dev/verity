-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemPure

/-!
# SolidCore memory and local-binding frame definitions (`VscExt.MemFrame`)

Provides the semantic invariants and syntactic checker for memory-frame L1–L3:
* `MemFrame rt rt'`: existing memory objects (`id < rt.nextMemory`) are unchanged and `nextMemory`
  only grows;
* `KeepsX x L L'` (L3): frame-wise binding preservation of a protected local `x` across blocks and
  calls;
* `StoreKeeps rt r` / `assignWrite_keeps` (L1): every SolidCore storage / delete / storage-array
  writer keeps memory and locals unchanged;
* `frameS table P sp k s`: the combined structural checker (storage writes, storage-pointer writes,
  pure external calls with checked success bodies, recursive internal calls, memory declarations
  and alias declarations, protected names `P`).
-/

namespace VscExt

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

/-! ## Memory frame relation (`MemFrame`) -/

/-- `rt'` keeps every existing memory object of `rt`; new objects may be allocated. -/
def MemFrame (rt rt' : Runtime) : Prop :=
  rt.nextMemory ≤ rt'.nextMemory ∧ ∀ id, id < rt.nextMemory → rt'.loadMemory? id = rt.loadMemory? id

theorem MemFrame.refl (rt : Runtime) : MemFrame rt rt := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem MemFrame.trans {a b c : Runtime} (h1 : MemFrame a b) (h2 : MemFrame b c) : MemFrame a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun id h => (h2.2 id (Nat.lt_of_lt_of_le h h1.1)).trans (h1.2 id h)⟩

theorem MemFrame.of_eq {rt rt' : Runtime} (hm : rt'.memory = rt.memory)
    (hn : rt'.nextMemory = rt.nextMemory) : MemFrame rt rt' :=
  ⟨Nat.le_of_eq hn.symm, fun _ _ => by simp [Runtime.loadMemory?, hm]⟩

theorem MemFrame.alloc (rt : Runtime) (v : Value) : MemFrame rt (rt.allocMemory v).1 :=
  ⟨by rw [nextMemory_allocMemory]; exact Nat.le_succ _,
   fun id h => loadMemory?_allocMemory_other rt v (Nat.ne_of_lt h)⟩

mutual
theorem MemFrame.storedValue : ∀ (rt : Runtime) (v : Value), MemFrame rt (rt.memoryStoredValue v).1
  | rt, .fixedArray vs => by simpa [Runtime.memoryStoredValue] using MemFrame.storedValues rt vs
  | rt, .dynamicArray vs => by simpa [Runtime.memoryStoredValue] using MemFrame.storedValues rt vs
  | rt, .tuple vs => by simpa [Runtime.memoryStoredValue] using MemFrame.storedValues rt vs
  | rt, .word _ | rt, .fixedBytes _ _ | rt, .int _ | rt, .bytes _ | rt, .externalFunction _ _
  | rt, .internalFunction _ | rt, .storageRef _ | rt, .storageSlotRef _ _ | rt, .memoryRef _
  | rt, .abiLazy _ _ => by simp only [Runtime.memoryStoredValue]; exact MemFrame.refl rt

theorem MemFrame.storedValues : ∀ (rt : Runtime) (vs : List Value), MemFrame rt (rt.memoryStoredValues vs).1
  | rt, [] => by simp [Runtime.memoryStoredValues]; exact MemFrame.refl rt
  | rt, v :: vs => by
      simp only [Runtime.memoryStoredValues]
      split
      · exact ((MemFrame.storedValue rt v).trans (MemFrame.alloc _ _)).trans (MemFrame.storedValues _ vs)
      · exact MemFrame.storedValues rt vs
end

theorem MemFrame.assignRaw {rt rt' : Runtime} {x : String} {v : Value}
    (h : rt.assignLocalRaw? x v = some rt') : MemFrame rt rt' := by
  unfold Runtime.assignLocalRaw? at h; split at h <;> cases h; exact MemFrame.of_eq rfl rfl

theorem MemFrame.assignLocal {rt rt' : Runtime} {x : String} {v : Value}
    (h : rt.assignLocal? x v = some rt') : MemFrame rt rt' := by
  unfold Runtime.assignLocal? at h
  split at h
  · split at h
    · exact MemFrame.assignRaw h
    · split at h; swap; · cases h
      exact ((MemFrame.storedValue rt v).trans (MemFrame.alloc _ _)).trans (MemFrame.assignRaw h)
  · split at h; swap; · cases h
    split at h <;> cases h; exact MemFrame.of_eq rfl rfl
  · cases h

theorem MemFrame.assignStorageRef {rt rt' : Runtime} {x : String} {v : Value}
    (h : rt.assignStorageRefValue? x v = some rt') : MemFrame rt rt' := by
  unfold Runtime.assignStorageRefValue? at h
  split at h <;> try cases h
  all_goals (split at h <;> cases h; exact MemFrame.of_eq rfl rfl)

theorem MemFrame.assignNamedRef : ∀ {rt rt' : Runtime} {xs : List String} {vs : List Value},
    rt.assignNamedValuesRef? xs vs = some rt' → MemFrame rt rt'
  | _, _, [], [], h => by simp [Runtime.assignNamedValuesRef?] at h; subst h; exact MemFrame.refl _
  | _, _, _ :: _, _ :: _, h => by
      simp only [Runtime.assignNamedValuesRef?] at h
      split at h; swap; · cases h
      rename_i u hu
      refine MemFrame.trans ?_ (MemFrame.assignNamedRef h)
      unfold Runtime.assignLocalRefAware? at hu
      split at hu
      · exact MemFrame.assignStorageRef hu
      · exact MemFrame.assignStorageRef hu
      · exact MemFrame.assignLocal hu
  | _, _, [], _ :: _, h => by simp [Runtime.assignNamedValuesRef?] at h
  | _, _, _ :: _, [], h => by simp [Runtime.assignNamedValuesRef?] at h

theorem MemFrame.assignNamed : ∀ {rt rt' : Runtime} {xs : List String} {vs : List Value},
    rt.assignNamedValues? xs vs = some rt' → MemFrame rt rt'
  | _, _, [], [], h => by simp [Runtime.assignNamedValues?] at h; subst h; exact MemFrame.refl _
  | _, _, _ :: _, _ :: _, h => by
      simp only [Runtime.assignNamedValues?] at h
      split at h; swap; · cases h
      rename_i u hu
      exact (MemFrame.assignLocal hu).trans (MemFrame.assignNamed h)
  | _, _, [], _ :: _, h => by simp [Runtime.assignNamedValues?] at h
  | _, _, _ :: _, [], h => by simp [Runtime.assignNamedValues?] at h

/-! ## Frame-wise local preservation (`KeepsX`, L3) -/

/-- The binding of `x` in frame `i`. -/
def frameAt (L : LocalEnv) (i : Nat) (x : String) : Option Value := L[i]?.bind (Frame.lookup? · x)

/-- Same number of frames, and every frame binds `x` as before. -/
def KeepsX (x : String) (L L' : LocalEnv) : Prop :=
  L'.length = L.length ∧ ∀ i, frameAt L' i x = frameAt L i x

theorem KeepsX.refl (x : String) (L : LocalEnv) : KeepsX x L L := ⟨rfl, fun _ => rfl⟩

theorem KeepsX.trans {x : String} {a b c : LocalEnv} (h1 : KeepsX x a b) (h2 : KeepsX x b c) :
    KeepsX x a c := ⟨h2.1.trans h1.1, fun i => (h2.2 i).trans (h1.2 i)⟩

theorem KeepsX.lookup {x : String} : ∀ {L L' : LocalEnv}, KeepsX x L L' →
    LocalEnv.lookup? L' x = LocalEnv.lookup? L x
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [KeepsX] at h
  | _ :: _, [], h => by simp [KeepsX] at h
  | f :: L, f' :: L', h => by
      have h0 : Frame.lookup? f' x = Frame.lookup? f x := by simpa [frameAt] using h.2 0
      have hr : KeepsX x L L' := ⟨by simpa using h.1, fun i => by simpa [frameAt] using h.2 (i + 1)⟩
      simp only [LocalEnv.lookup?, h0, hr.lookup]

theorem KeepsX.popAny {x : String} {f : Frame} {L L'' : LocalEnv} (h : KeepsX x (f :: L) L'') :
    KeepsX x L (L''.drop 1) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  have := h.2 (i + 1)
  simp only [frameAt, List.getElem?_drop] at this ⊢
  rw [Nat.add_comm]; simpa using this

theorem frame_assign_keeps {x y : String} {v : Value} (hne : y ≠ x) :
    ∀ {f f' : Frame}, Frame.assign? f y v = some f' → Frame.lookup? f' x = Frame.lookup? f x
  | [], _, h => by simp [Frame.assign?] at h
  | (_, _) :: _, _, h => by
      simp only [Frame.assign?] at h
      split at h
      · rename_i hn; cases h; subst hn; simp [Frame.lookup?, hne]
      · split at h <;> cases h
        rename_i u hu
        simp only [Frame.lookup?]; split
        · rfl
        · exact frame_assign_keeps hne hu

theorem env_assign_keeps {x y : String} {v : Value} (hne : y ≠ x) :
    ∀ {L L' : LocalEnv}, LocalEnv.assign? L y v = some L' → KeepsX x L L'
  | [], _, h => by simp [LocalEnv.assign?] at h
  | _ :: _, _, h => by
      simp only [LocalEnv.assign?] at h
      split at h
      · rename_i u hu; cases h
        refine ⟨rfl, fun i => ?_⟩
        cases i with
        | zero => simpa [frameAt] using frame_assign_keeps hne hu
        | succ _ => rfl
      · split at h <;> cases h
        rename_i u hu
        have hr := env_assign_keeps hne hu
        refine ⟨by simp [hr.1], fun i => ?_⟩
        cases i with
        | zero => rfl
        | succ i => simpa [frameAt] using hr.2 i

theorem declareLocal_keeps {rt : Runtime} {x y : String} {v : Value} (hne : y ≠ x) (hL : rt.locals ≠ []) :
    KeepsX x rt.locals (rt.declareLocal y v).locals := by
  cases h : rt.locals with
  | nil => exact absurd h hL
  | cons f L =>
      refine ⟨by simp [Runtime.declareLocal, LocalEnv.declare, h], fun i => ?_⟩
      cases i with
      | zero => simp [frameAt, Runtime.declareLocal, LocalEnv.declare, Frame.lookup?, hne, h]
      | succ _ => simp [frameAt, Runtime.declareLocal, LocalEnv.declare, h]

mutual
theorem storedValue_locals : ∀ (rt : Runtime) (v : Value), (rt.memoryStoredValue v).1.locals = rt.locals
  | rt, .fixedArray vs => by simpa [Runtime.memoryStoredValue] using storedValues_locals rt vs
  | rt, .dynamicArray vs => by simpa [Runtime.memoryStoredValue] using storedValues_locals rt vs
  | rt, .tuple vs => by simpa [Runtime.memoryStoredValue] using storedValues_locals rt vs
  | _, .word _ | _, .fixedBytes _ _ | _, .int _ | _, .bytes _ | _, .externalFunction _ _
  | _, .internalFunction _ | _, .storageRef _ | _, .storageSlotRef _ _ | _, .memoryRef _
  | _, .abiLazy _ _ => by simp only [Runtime.memoryStoredValue]

theorem storedValues_locals : ∀ (rt : Runtime) (vs : List Value), (rt.memoryStoredValues vs).1.locals = rt.locals
  | _, [] => by simp [Runtime.memoryStoredValues]
  | rt, _ :: vs => by
      simp only [Runtime.memoryStoredValues]
      split
      · rw [storedValues_locals]; simp [Runtime.allocMemory, storedValue_locals]
      · exact storedValues_locals rt vs
end

theorem assignRaw_keeps {rt rt' : Runtime} {x y : String} {v : Value} (hne : y ≠ x)
    (h : rt.assignLocalRaw? y v = some rt') : KeepsX x rt.locals rt'.locals := by
  unfold Runtime.assignLocalRaw? at h; split at h <;> cases h
  rename_i u hu; exact env_assign_keeps hne hu

theorem assignLocal_keeps {rt rt' : Runtime} {x y : String} {v : Value} (hne : y ≠ x)
    (h : rt.assignLocal? y v = some rt') : KeepsX x rt.locals rt'.locals := by
  unfold Runtime.assignLocal? at h
  split at h
  · split at h
    · exact assignRaw_keeps hne h
    · split at h; swap; · cases h
      have := assignRaw_keeps hne h
      simpa [Runtime.allocMemory, storedValue_locals] using this
  · split at h; swap; · cases h
    split at h <;> cases h
    rename_i u hu; exact env_assign_keeps hne hu
  · cases h

theorem assignStorageRef_keeps {rt rt' : Runtime} {x y : String} {v : Value} (hne : y ≠ x)
    (h : rt.assignStorageRefValue? y v = some rt') : KeepsX x rt.locals rt'.locals := by
  unfold Runtime.assignStorageRefValue? at h
  split at h <;> try cases h
  all_goals (split at h <;> cases h; rename_i u hu; exact env_assign_keeps hne hu)

theorem assignNamedRef_keeps {x : String} : ∀ {rt rt' : Runtime} {ys : List String} {vs : List Value},
    x ∉ ys → rt.assignNamedValuesRef? ys vs = some rt' → KeepsX x rt.locals rt'.locals
  | _, _, [], [], _, h => by simp [Runtime.assignNamedValuesRef?] at h; subst h; exact KeepsX.refl _ _
  | _, _, y :: _, _ :: _, hx, h => by
      simp only [List.mem_cons, not_or] at hx
      simp only [Runtime.assignNamedValuesRef?] at h
      split at h; swap; · cases h
      rename_i u hu
      refine KeepsX.trans ?_ (assignNamedRef_keeps hx.2 h)
      have hne : y ≠ x := fun e => hx.1 e.symm
      unfold Runtime.assignLocalRefAware? at hu
      split at hu
      · exact assignStorageRef_keeps hne hu
      · exact assignStorageRef_keeps hne hu
      · exact assignLocal_keeps hne hu
  | _, _, [], _ :: _, _, h => by simp [Runtime.assignNamedValuesRef?] at h
  | _, _, _ :: _, [], _, h => by simp [Runtime.assignNamedValuesRef?] at h

theorem assignNamed_keeps {x : String} : ∀ {rt rt' : Runtime} {ys : List String} {vs : List Value},
    x ∉ ys → rt.assignNamedValues? ys vs = some rt' → KeepsX x rt.locals rt'.locals
  | _, _, [], [], _, h => by simp [Runtime.assignNamedValues?] at h; subst h; exact KeepsX.refl _ _
  | _, _, _ :: _, _ :: _, hx, h => by
      simp only [List.mem_cons, not_or] at hx
      simp only [Runtime.assignNamedValues?] at h
      split at h; swap; · cases h
      rename_i u hu
      exact (assignLocal_keeps (fun e => hx.1 e.symm) hu).trans (assignNamed_keeps hx.2 h)
  | _, _, [], _ :: _, _, h => by simp [Runtime.assignNamedValues?] at h
  | _, _, _ :: _, [], _, h => by simp [Runtime.assignNamedValues?] at h

theorem not_mem_of_contains_false {l : List String} {x : String} (h : l.contains x = false) : x ∉ l :=
  fun hm => by rw [List.contains_iff_mem.mpr hm] at h; cases h

/-! ## Storage and event writers keep memory and locals (`StoreKeeps`, L1) -/

/-- `r` keeps `rt`'s memory map, allocation pointer, and local environment. -/
def StoreKeeps (rt r : Runtime) : Prop :=
  r.memory = rt.memory ∧ r.nextMemory = rt.nextMemory ∧ r.locals = rt.locals

theorem storeStorageField_keeps {ctx : Context} {rt r : Runtime} {n : String} {v : Value}
    (h : rt.storeStorageField ctx n v = .ok r) : StoreKeeps rt r := by
  unfold Runtime.storeStorageField at h; simp only [bind, Except.bind] at h
  repeat' (first | (split at h) | (injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩) | (cases h))

theorem storeStorageFieldWithDeepClear_keeps {ctx : Context} {rt r : Runtime} {n : String} {v : Value}
    {se : Bool} (h : rt.storeStorageFieldWithDeepClear ctx n v se = .ok r) : StoreKeeps rt r := by
  unfold Runtime.storeStorageFieldWithDeepClear at h; simp only [bind, Except.bind] at h
  repeat' (first | (split at h) | (injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩) | (cases h) | (exact storeStorageField_keeps h))

theorem storeStorageIndex_keeps {ctx : Context} {rt r : Runtime} {n : String} {i v : Value}
    (h : rt.storeStorageIndex ctx n i v = .ok r) : StoreKeeps rt r := by
  unfold Runtime.storeStorageIndex at h; simp only [bind, Except.bind] at h
  repeat' (first | (split at h) | (injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩) | (cases h))

theorem storeStorageIndexWithDeepClear_keeps {ctx : Context} {rt r : Runtime} {n : String} {i v : Value}
    (h : rt.storeStorageIndexWithDeepClear ctx n i v = .ok r) : StoreKeeps rt r := by
  unfold Runtime.storeStorageIndexWithDeepClear at h; simp only [bind, Except.bind] at h
  repeat' (first | (split at h) | (injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩) | (cases h))

theorem storeStorageBasePathWithDeepClear_keeps {ctx : Context} {rt r : Runtime} {b : StorageBase}
    {is : List Value} {v : Value} {se : Bool}
    (h : rt.storeStorageBasePathWithDeepClear ctx b is v se = .ok r) : StoreKeeps rt r := by
  unfold Runtime.storeStorageBasePathWithDeepClear at h; simp only [bind, Except.bind] at h
  repeat' (first | (split at h) | (injection h with h; subst h; exact ⟨rfl, rfl, rfl⟩) | (cases h))

theorem storeStoragePathWithDeepClear_keeps {ctx : Context} {rt r : Runtime} {n : String}
    {is : List Value} {v : Value} (h : rt.storeStoragePathWithDeepClear ctx n is v = .ok r) : StoreKeeps rt r :=
  storeStorageBasePathWithDeepClear_keeps h

theorem emitEvent_keeps {ctx : Context} {rt u : Runtime} {nm : String} {vs : List Value}
    (h : rt.emitEvent ctx nm vs = .ok u) : StoreKeeps rt u := by
  unfold Runtime.emitEvent at h
  repeat' (first | (split at h) | (cases h; exact ⟨rfl, rfl, rfl⟩) | (cases h) | (dsimp only at h))

/-- Storage targets of an assignment. -/
def isStorageT : ResolvedLValue → Bool
  | .storageField _ | .storageIndex _ _ | .storagePath _ _ | .storageSlotPath _ _ _ => true
  | _ => false

theorem write_keeps {ctx : Context} {rt r : Runtime} {t : ResolvedLValue} {v : Value}
    (ht : isStorageT t = true) (h : t.write ctx rt v = .ok r) : StoreKeeps rt r := by
  cases t <;> simp [isStorageT] at ht <;> simp only [ResolvedLValue.write] at h
  · exact storeStorageFieldWithDeepClear_keeps h
  · exact storeStorageIndexWithDeepClear_keeps h
  · exact storeStoragePathWithDeepClear_keeps h
  · exact storeStorageBasePathWithDeepClear_keeps h

/-- The write step of `Stmt.assign` (matching SolidCore's `writeAssigned` `stored` branch). -/
def assignStore (ctx : Context) (storageSource : Bool) (resolved : ResolvedLValue) (value : Value)
    (rt : Runtime) : Except RevertData Runtime :=
  if storageSource then
    match resolved with
    | ResolvedLValue.storageField name =>
        Runtime.storeStorageFieldWithDeepClear ctx rt name value (signExtend := false)
    | _ =>
        match resolved.asStoragePath? with
        | some (base, indexes) => rt.storeStorageBasePathWithDeepClear ctx base indexes value (signExtend := false)
        | none => resolved.write ctx rt value
  else resolved.write ctx rt value

/-- **L1 (storage write step):** writing to any storage target or storage pointer keeps memory and locals. -/
theorem assignWrite_keeps {ctx : Context} {ss : Bool} {t : ResolvedLValue} {v : Value} {rt r : Runtime}
    (ht : isStorageT t = true) (h : assignStore ctx ss t v rt = .ok r) : StoreKeeps rt r := by
  unfold assignStore at h
  cases ss
  · exact write_keeps ht h
  · cases t <;> simp [isStorageT] at ht <;> simp only [ResolvedLValue.asStoragePath?] at h
    · exact storeStorageFieldWithDeepClear_keeps h
    all_goals exact storeStorageBasePathWithDeepClear_keeps h

/-! ## Combined invariant `Kept` and the frame checker `frameS` -/

/-- `rt'` keeps every existing memory object of `rt`, the number of frames, and every frame's binding
    of every protected name in `P`. -/
def Kept (P : List String) (rt rt' : Runtime) : Prop :=
  MemFrame rt rt' ∧ rt'.locals.length = rt.locals.length ∧ ∀ x ∈ P, KeepsX x rt.locals rt'.locals

theorem Kept.refl (P : List String) (rt : Runtime) : Kept P rt rt :=
  ⟨MemFrame.refl rt, rfl, fun x _ => KeepsX.refl x _⟩

theorem Kept.trans {P : List String} {a b c : Runtime} (h1 : Kept P a b) (h2 : Kept P b c) : Kept P a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, fun x hx => (h1.2.2 x hx).trans (h2.2.2 x hx)⟩

theorem Kept.mono {P Q : List String} {a b : Runtime} (h : Kept Q a b) (hPQ : ∀ x ∈ P, x ∈ Q) : Kept P a b :=
  ⟨h.1, h.2.1, fun x hx => h.2.2 x (hPQ x hx)⟩

theorem Kept.of_eq {P : List String} {rt rt' : Runtime} (hm : rt'.memory = rt.memory)
    (hn : rt'.nextMemory = rt.nextMemory) (hl : rt'.locals = rt.locals) : Kept P rt rt' :=
  ⟨MemFrame.of_eq hm hn, by rw [hl], fun x _ => by rw [hl]; exact KeepsX.refl x _⟩

theorem Kept.of_keeps {P : List String} {rt rt' : Runtime} (h : StoreKeeps rt rt') : Kept P rt rt' :=
  Kept.of_eq h.1 h.2.1 h.2.2

theorem Kept.ne_nil {P : List String} {rt rt1 : Runtime} (h : Kept P rt rt1) (hL : rt.locals ≠ []) :
    rt1.locals ≠ [] := by
  intro h0; apply hL; have := h.2.1; rw [h0] at this; exact List.eq_nil_of_length_eq_zero this.symm

theorem Kept.restore {P : List String} {rt rt1 : Runtime} (h : MemFrame rt rt1) :
    Kept P rt { rt1 with locals := rt.locals } :=
  ⟨h.trans (MemFrame.of_eq rfl rfl), rfl, fun x _ => KeepsX.refl x _⟩

/-- Results whose runtime satisfies `Kept P rt` (reverts and self-destructs are unconstrained). -/
def ResF (P : List String) (rt : Runtime) : Result → Prop
  | .normal rt' => Kept P rt rt'
  | .returned rt' _ => Kept P rt rt'
  | .broke rt' => Kept P rt rt'
  | .continued rt' => Kept P rt rt'
  | .reverted _ _ => True
  | .selfdestructed _ => True

theorem ResF.trans {P : List String} {rt rt1 : Runtime} {r : Result} (h1 : Kept P rt rt1)
    (h2 : ResF P rt1 r) : ResF P rt r := by
  cases r <;> simp only [ResF] at h2 ⊢ <;> first | trivial | exact h1.trans h2

theorem ResF.mono {P Q : List String} {rt : Runtime} {r : Result} (h : ResF Q rt r)
    (hPQ : ∀ x ∈ P, x ∈ Q) : ResF P rt r := by
  cases r <;> simp only [ResF] at h ⊢ <;> first | trivial | exact Kept.mono h hPQ

theorem ResF.popAny {P : List String} {rt : Runtime} {f : Frame} {r : Result}
    (h : ResF P { rt with locals := f :: rt.locals } r) : ResF P rt (r.mapRuntime Runtime.popScope) := by
  cases r <;> simp only [ResF, Result.mapRuntime] at h ⊢ <;> first | trivial |
    exact ⟨(MemFrame.of_eq rfl rfl).trans (h.1.trans (MemFrame.of_eq rfl rfl)),
      by simp [Runtime.popScope, h.2.1], fun x hx => KeepsX.popAny (h.2.2 x hx)⟩

/-- Storage-pointer values. -/
def isSPtr : Value → Bool
  | .storageRef _ | .storageSlotRef _ _ => true
  | _ => false

/-- Every name of `sp` holds a storage pointer. -/
def SPInv (sp : List String) (rt : Runtime) : Prop :=
  ∀ y ∈ sp, ∃ v, rt.lookupLocal? y = some v ∧ isSPtr v = true

theorem SPInv.nil (rt : Runtime) : SPInv [] rt := fun _ h => by cases h

theorem SPInv.of_kept {P sp : List String} {rt rt' : Runtime} (h : SPInv sp rt) (hk : Kept P rt rt')
    (hsp : ∀ y ∈ sp, y ∈ P) : SPInv sp rt' := by
  intro y hy; obtain ⟨v, hv, hs⟩ := h y hy
  exact ⟨v, ((hk.2.2 y (hsp y hy)).lookup).trans hv, hs⟩

theorem SPInv.push {sp : List String} {rt : Runtime} (h : SPInv sp rt) : SPInv sp rt.pushScope := by
  intro y hy; simpa [Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] using h y hy

/-! ## Local-environment lengths and `Kept` step lemmas -/

theorem assign?_length : ∀ {L L' : LocalEnv} {y : String} {v : Value},
    LocalEnv.assign? L y v = some L' → L'.length = L.length
  | [], _, _, _, h => by simp [LocalEnv.assign?] at h
  | _ :: _, _, _, _, h => by
      simp only [LocalEnv.assign?] at h
      split at h
      · cases h; rfl
      · split at h <;> cases h; rename_i u hu; simp [assign?_length hu]

theorem declare_length {L : LocalEnv} {y : String} {v : Value} (hL : L ≠ []) :
    (LocalEnv.declare L y v).length = L.length := by
  cases L with | nil => exact absurd rfl hL | cons _ _ => simp [LocalEnv.declare]

theorem assignRaw_length {rt rt' : Runtime} {y : String} {v : Value}
    (h : rt.assignLocalRaw? y v = some rt') : rt'.locals.length = rt.locals.length := by
  unfold Runtime.assignLocalRaw? at h; split at h <;> cases h; rename_i u hu; exact assign?_length hu

theorem assignLocal_length {rt rt' : Runtime} {y : String} {v : Value}
    (h : rt.assignLocal? y v = some rt') : rt'.locals.length = rt.locals.length := by
  unfold Runtime.assignLocal? at h
  split at h
  · split at h
    · exact assignRaw_length h
    · split at h; swap; · cases h
      have := assignRaw_length h; simpa [Runtime.allocMemory, storedValue_locals] using this
  · split at h; swap; · cases h
    split at h <;> cases h; rename_i u hu; exact assign?_length hu
  · cases h

theorem assignStorageRef_length {rt rt' : Runtime} {y : String} {v : Value}
    (h : rt.assignStorageRefValue? y v = some rt') : rt'.locals.length = rt.locals.length := by
  unfold Runtime.assignStorageRefValue? at h
  split at h <;> try cases h
  all_goals (split at h <;> cases h; rename_i u hu; exact assign?_length hu)

theorem assignNamedRef_length : ∀ {rt rt' : Runtime} {ys : List String} {vs : List Value},
    rt.assignNamedValuesRef? ys vs = some rt' → rt'.locals.length = rt.locals.length
  | _, _, [], [], h => by simp [Runtime.assignNamedValuesRef?] at h; subst h; rfl
  | _, _, _ :: _, _ :: _, h => by
      simp only [Runtime.assignNamedValuesRef?] at h
      split at h; swap; · cases h
      rename_i u hu; rw [assignNamedRef_length h]
      unfold Runtime.assignLocalRefAware? at hu
      split at hu
      · exact assignStorageRef_length hu
      · exact assignStorageRef_length hu
      · exact assignLocal_length hu
  | _, _, [], _ :: _, h => by simp [Runtime.assignNamedValuesRef?] at h
  | _, _, _ :: _, [], h => by simp [Runtime.assignNamedValuesRef?] at h

theorem assignNamed_length : ∀ {rt rt' : Runtime} {ys : List String} {vs : List Value},
    rt.assignNamedValues? ys vs = some rt' → rt'.locals.length = rt.locals.length
  | _, _, [], [], h => by simp [Runtime.assignNamedValues?] at h; subst h; rfl
  | _, _, _ :: _, _ :: _, h => by
      simp only [Runtime.assignNamedValues?] at h
      split at h; swap; · cases h
      rename_i u hu; rw [assignNamed_length h]; exact assignLocal_length hu
  | _, _, [], _ :: _, h => by simp [Runtime.assignNamedValues?] at h
  | _, _, _ :: _, [], h => by simp [Runtime.assignNamedValues?] at h

def outsOK (P : List String) (outs : List String) : Bool := outs.all fun o => !P.contains o

theorem kept_declare {P : List String} {rt : Runtime} {y : String} {v : Value} (hy : y ∉ P)
    (hL : rt.locals ≠ []) : Kept P rt (rt.declareLocal y v) :=
  ⟨MemFrame.of_eq rfl rfl, declare_length hL,
   fun x hx => declareLocal_keeps (fun e => hy (by rw [e]; exact hx)) hL⟩

theorem kept_assignRaw {P : List String} {rt rt' : Runtime} {y : String} {v : Value} (hy : y ∉ P)
    (h : rt.assignLocalRaw? y v = some rt') : Kept P rt rt' :=
  ⟨MemFrame.assignRaw h, assignRaw_length h, fun x hx => assignRaw_keeps (fun e => hy (by rw [e]; exact hx)) h⟩

theorem kept_assignLocal {P : List String} {rt rt' : Runtime} {y : String} {v : Value} (hy : y ∉ P)
    (h : rt.assignLocal? y v = some rt') : Kept P rt rt' :=
  ⟨MemFrame.assignLocal h, assignLocal_length h, fun x hx => assignLocal_keeps (fun e => hy (by rw [e]; exact hx)) h⟩

theorem kept_assignStorageRef {P : List String} {rt rt' : Runtime} {y : String} {v : Value} (hy : y ∉ P)
    (h : rt.assignStorageRefValue? y v = some rt') : Kept P rt rt' :=
  ⟨MemFrame.assignStorageRef h, assignStorageRef_length h,
   fun x hx => assignStorageRef_keeps (fun e => hy (by rw [e]; exact hx)) h⟩

theorem kept_assignNamedRef {P : List String} {rt rt' : Runtime} {ys : List String} {vs : List Value}
    (hy : outsOK P ys = true) (h : rt.assignNamedValuesRef? ys vs = some rt') : Kept P rt rt' := by
  refine ⟨MemFrame.assignNamedRef h, assignNamedRef_length h, fun x hx => assignNamedRef_keeps ?_ h⟩
  intro hm; simp only [outsOK, List.all_eq_true] at hy
  have := hy x hm; simp at this; exact this hx

theorem kept_assignNamed {P : List String} {rt rt' : Runtime} {ys : List String} {vs : List Value}
    (hy : outsOK P ys = true) (h : rt.assignNamedValues? ys vs = some rt') : Kept P rt rt' := by
  refine ⟨MemFrame.assignNamed h, assignNamed_length h, fun x hx => assignNamed_keeps ?_ h⟩
  intro hm; simp only [outsOK, List.all_eq_true] at hy
  have := hy x hm; simp at this; exact this hx

theorem kept_storedAlloc {P : List String} (rt : Runtime) (v : Value) :
    Kept P rt ((rt.memoryStoredValue v).1.allocMemory (rt.memoryStoredValue v).2).1 := by
  refine ⟨(MemFrame.storedValue rt v).trans (MemFrame.alloc _ _), ?_, fun x _ => ?_⟩
  · simp [Runtime.allocMemory, storedValue_locals]
  · have hl : ((rt.memoryStoredValue v).1.allocMemory (rt.memoryStoredValue v).2).1.locals = rt.locals := by
      simp [Runtime.allocMemory, storedValue_locals]
    rw [hl]; exact KeepsX.refl x _

theorem kept_declareMemoryLocal {P : List String} {rt u : Runtime} {ty : Ty} {y : String} {v : Value}
    (hy : y ∉ P) (hL : rt.locals ≠ []) (hu : rt.declareMemoryLocal ty y v = some u) : Kept P rt u := by
  unfold Runtime.declareMemoryLocal at hu
  cases hc : ty.coerceValue? v with
  | none => simp [hc] at hu
  | some cv =>
      simp only [hc, Option.bind_eq_bind, Option.bind, Option.some.injEq] at hu; subst hu
      have hL' : ((rt.memoryStoredValue cv).1.allocMemory (rt.memoryStoredValue cv).2).1.locals ≠ [] := by
        simp [Runtime.allocMemory, storedValue_locals, hL]
      exact (kept_storedAlloc rt cv).trans (kept_declare hy hL')

/-! ## The structural frame checker `frameS` -/

/-- The name a storage-alias declaration binds (it holds a storage pointer afterwards). -/
def aliasDecl? : CStmt → Option String
  | .storageAliasFrom y _ => some y
  | _ => none

/-- A statement list, threading storage-pointer names declared at this level. -/
def frameLWith (f : List String → List String → CStmt → Bool) : List String → List String → List CStmt → Bool
  | _, _, [] => true
  | P, sp, s :: ss =>
      f P sp s &&
      match aliasDecl? s with
      | some y => frameLWith f (y :: P) (y :: sp) ss
      | none => frameLWith f P sp ss

/-- **The frame checker** (structural in fuel `k`; default-deny). -/
def frameS (table : FunctionTable) : List String → List String → Nat → CStmt → Bool
  | _, _, 0, _ => false
  | _, _, _ + 1, .skip => true
  | P, _, _ + 1, .varDecl _ y none => !P.contains y
  | P, _, _ + 1, .varDecl _ y (some e) => !P.contains y && pureE e
  | P, _, _ + 1, .memoryVarDecl _ y none => !P.contains y
  | P, _, _ + 1, .memoryVarDecl _ y (some e) => !P.contains y && pureE e
  | P, _, _ + 1, .memoryLocalize _ y => !P.contains y
  | _, _, _ + 1, .requireCustom c _ es => pureE c && es.all pureE
  | _, _, _ + 1, .revert _ es => es.all pureE
  | _, _, _ + 1, .emitEvent _ es => es.all pureE
  | _, _, _ + 1, .returnValues es => es.all pureE
  | P, _, _ + 1, .storageAlias y _ => !P.contains y
  | P, _, _ + 1, .storageAliasFrom y _ => !P.contains y
  | P, _, _ + 1, .storageAliasAssignFrom y _ => !P.contains y
  | P, _, _ + 1, .storageAliasAssignSlot y _ _ => !P.contains y
  | P, _, _ + 1, .storageAliasPath y _ idxs => !P.contains y && idxs.all pureE
  | P, _, _ + 1, .storageAliasFromPath y _ idxs => !P.contains y && idxs.all pureE
  | P, _, _ + 1, .storageAliasAssignFromPath y _ idxs => !P.contains y && idxs.all pureE
  | P, _, _ + 1, .assign (.var x) e => !P.contains x && pureE e
  | _, _, _ + 1, .assign (.storage _) e => pureE e
  | _, sp, _ + 1, .assign (.index (.var y) (.word _)) e => sp.contains y && pureE e
  | P, sp, k + 1, .block ss => frameLWith (fun P' sp' s => frameS table P' sp' k s) P sp ss
  | P, sp, k + 1, .unchecked b => frameS table P sp k b
  | P, sp, k + 1, .ifElse c t e => pureE c && frameS table P sp k t && frameS table P sp k e
  | P, sp, k + 1, .captureReturn outs body => outsOK P outs && frameS table P sp k body
  | P, _, k + 1, .internalCall outs fn args =>
      outsOK P outs && args.all noStateMutExprE &&
      match table.lookup? fn with
      | some G => frameS table [] [] k G.body
      | none => false
  | P, _, k + 1, .tryExternalCall _ t cd v none _ _ _ _ body cl =>
      pureE t && pureE cd && pureE v && cl.isEmpty && frameS table P [] k body
  | _, _, _ + 1, _ => false

end VscExt
