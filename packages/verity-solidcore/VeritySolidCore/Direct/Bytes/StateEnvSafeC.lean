import VeritySolidCore.Direct.Bytes.NoStateMutC
import VeritySolidCore.Direct.Bytes.MutSafeRulesE

/-!
# Computable SolidCore `StateEnvStep` checker (`StateEnvSafeC`)

Proves that any request-free SolidCore statement/list passing `stateEnvSafeCStmtE`
(allowing storage writes, packed RMWs, event emissions, local writes, branches,
reverts, and internal calls up to fuel 12) preserves `StateEnvStep` (`StorageMap.WF`,
`envWorld?`, and `worldMutatedSinceAdoption` monotonicity).
Wires directly into `MutSafeRulesE.stmtOK_to_mutOKA` / `stmtListOK_to_mutOKA`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-! ## Basic `Except` & `StateEnvStep` helpers -/

private theorem except_bind_ok {α β : Type} {e : Except RevertData α}
    {f : α → Except RevertData β} {b : β}
    (h : (e >>= f) = Except.ok b) : ∃ a, e = Except.ok a ∧ f a = Except.ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem stateEnvStep_storeTransientSlot {s : State} (hWF : StorageMap.WF s.storage)
    (slot val : Word) : StateEnvStep s (s.storeTransientSlot slot val) :=
  ⟨hWF, rfl, Or.inl rfl⟩

private theorem stateEnvStep_storeImmutable {s : State} (hWF : StorageMap.WF s.storage)
    (name : String) (v : Value) : StateEnvStep s (s.storeImmutable name v) :=
  ⟨hWF, rfl, Or.inr ⟨rfl, rfl⟩⟩

private theorem stateEnvStep_storeFieldSlot {s : State} (hWF : StorageMap.WF s.storage)
    (f : StorageField) (v : Word) : StateEnvStep s (s.storeFieldSlot f v) := by
  unfold State.storeFieldSlot; split_ifs
  · exact stateEnvStep_storeTransientSlot hWF _ _
  · exact stateEnvStep_storeSlot hWF _ _

private theorem stateEnvStep_storeFieldWord {s : State} (hWF : StorageMap.WF s.storage)
    (f : StorageField) (v : Word) : StateEnvStep s (s.storeFieldWord f v) := by
  unfold State.storeFieldWord; split_ifs <;> exact stateEnvStep_storeFieldSlot hWF _ _

private theorem foldlM_stateEnvStep {α : Type} (xs : List α)
    (f : State → α → Except RevertData State)
    (hf : ∀ s a s', StorageMap.WF s.storage → f s a = Except.ok s' → StateEnvStep s s') :
    ∀ {s s' : State}, StorageMap.WF s.storage → xs.foldlM f s = Except.ok s' → StateEnvStep s s' := by
  induction xs with
  | nil => intro s s' hWF h; cases h; exact StateEnvStep.refl hWF
  | cons a xs ih =>
      intro s s' hWF h
      rw [List.foldlM_cons] at h
      obtain ⟨s1, h1, h2⟩ := except_bind_ok h
      have h12 := hf s a s1 hWF h1
      exact h12.trans (ih h12.1 h2)

private theorem foldlM_stateEnvStep_pair {α β : Type} (xs : List α)
    (f : State × β → α → Except RevertData (State × β))
    (hf : ∀ s b a s' b', StorageMap.WF s.storage → f (s, b) a = Except.ok (s', b') → StateEnvStep s s') :
    ∀ {s s' : State} {b b' : β}, StorageMap.WF s.storage →
      xs.foldlM f (s, b) = Except.ok (s', b') → StateEnvStep s s' := by
  induction xs with
  | nil => intro s s' b b' hWF h; cases h; exact StateEnvStep.refl hWF
  | cons a xs ih =>
      intro s s' b b' hWF h
      rw [List.foldlM_cons] at h
      obtain ⟨p, h1, h2⟩ := except_bind_ok h
      have h12 := hf s b a p.1 p.2 hWF h1
      exact h12.trans (ih h12.1 h2)

private theorem stateEnvStep_storeStorageBytesLongSlotsFuel :
    ∀ (fuel : Nat) (s : State) (slot : Word) (chunkIdx : Nat) (bytes : List Byte),
      StorageMap.WF s.storage →
      StateEnvStep s (State.storeStorageBytesLongSlotsFuel fuel s slot chunkIdx bytes)
  | 0, s, _, _, _, hWF => StateEnvStep.refl hWF
  | _ + 1, s, _, _, [], hWF => StateEnvStep.refl hWF
  | n + 1, s, slot, chunkIdx, b :: bs, hWF => by
      simp only [State.storeStorageBytesLongSlotsFuel]
      have h1 := stateEnvStep_storeSlot hWF (storageBytesLongDataSlot slot chunkIdx)
        (bytesToWordBE (bytesPrefixRightPadded wordBytes (b :: bs)))
      exact h1.trans (stateEnvStep_storeStorageBytesLongSlotsFuel n _ slot (chunkIdx + 1) _ h1.1)

private theorem stateEnvStep_clearStorageBytesLongSlotsFuel :
    ∀ (fuel : Nat) (s : State) (slot : Word) (chunkIdx : Nat),
      StorageMap.WF s.storage →
      StateEnvStep s (State.clearStorageBytesLongSlotsFuel fuel s slot chunkIdx)
  | 0, s, _, _, hWF => StateEnvStep.refl hWF
  | n + 1, s, slot, chunkIdx, hWF => by
      simp only [State.clearStorageBytesLongSlotsFuel]
      have h1 := stateEnvStep_storeSlot hWF (storageBytesLongDataSlot slot chunkIdx) 0
      exact h1.trans (stateEnvStep_clearStorageBytesLongSlotsFuel n _ slot (chunkIdx + 1) h1.1)

private theorem stateEnvStep_storeStorageBytesAt {s : State} (hWF : StorageMap.WF s.storage)
    (slot : Word) (bs : List Byte) :
    StateEnvStep s (State.storeStorageBytesAt s slot bs) := by
  unfold State.storeStorageBytesAt State.clearStorageBytesLongSlots State.storeStorageBytesLongSlots
  dsimp only
  let bs' := bs.map normByte
  have hw : StateEnvStep s (if bs'.length ≤ 31 then
      s.storeSlot slot (storageBytesShortWord bs')
    else (State.storeStorageBytesLongSlotsFuel (bs'.length + 1) s slot 0 bs').storeSlot
      slot (storageBytesLongHeader bs'.length)) := by
    split_ifs
    · exact stateEnvStep_storeSlot hWF _ _
    · have h1 := stateEnvStep_storeStorageBytesLongSlotsFuel (bs'.length + 1) s slot 0 bs' hWF
      exact h1.trans (stateEnvStep_storeSlot h1.1 _ _)
  exact hw.trans (stateEnvStep_clearStorageBytesLongSlotsFuel _ _ slot _ hw.1)

private theorem stateEnvStep_deleteStorageBytesAt {s s' : State} (hWF : StorageMap.WF s.storage)
    (slot : Word) (h : State.deleteStorageBytesAt s slot = Except.ok s') : StateEnvStep s s' := by
  unfold State.deleteStorageBytesAt at h
  obtain ⟨_, _, h2⟩ := except_bind_ok h; cases h2
  exact stateEnvStep_storeStorageBytesAt hWF slot []

private theorem stateEnvStep_storeStorageByteAt {s s' : State} (hWF : StorageMap.WF s.storage)
    (slot key word : Word) (h : State.storeStorageByteAt s slot key word = Except.ok s') :
    StateEnvStep s s' := by
  unfold State.storeStorageByteAt at h
  obtain ⟨_, _, h2⟩ := except_bind_ok h; cases h2
  exact stateEnvStep_storeSlot hWF _ _

private theorem stateEnvStep_storeWideSigned {signExt : Bool} {s s' : State} {slot : Word}
    {el : StorageLayout} {v : Value} (hWF : StorageMap.WF s.storage)
    (h : State.storeWideSignedArrayCopyElement? s slot el v signExt = some (Except.ok s')) :
    StateEnvStep s s' := by
  unfold State.storeWideSignedArrayCopyElement? at h
  split at h <;> (try cases h)
  split_ifs at h
  all_goals
    injection h with hok
    obtain ⟨_, _, h2⟩ := except_bind_ok hok; cases h2; exact stateEnvStep_storeSlot hWF _ _

private theorem clearDepth_arrayElem {i : Nat} {el l : StorageLayout} {off : Nat}
    (h : StorageLayout.arrayElementOffsetAndLayout? i el = some (off, l)) :
    l.clearDepth = el.clearDepth := by
  cases el with
  | packedScalar _ w _ _ =>
      simp only [StorageLayout.arrayElementOffsetAndLayout?] at h
      split_ifs at h <;> cases h; rfl
  | _ => simp [StorageLayout.arrayElementOffsetAndLayout?] at h; cases h.2; rfl

private theorem clearDepth_fixedSlot {slot idx : Word} {el l : StorageLayout} {es : Word}
    (h : fixedArrayLayoutStorageSlotAndLayout? slot idx el = some (es, l)) :
    l.clearDepth = el.clearDepth := by
  unfold fixedArrayLayoutStorageSlotAndLayout? at h
  cases ha : StorageLayout.arrayElementOffsetAndLayout? (SolidCore.Solidity.Shared.norm idx) el with
  | none => simp [ha, Bind.bind, Option.bind] at h
  | some p => simp [ha, Bind.bind, Option.bind] at h; cases h.2; exact clearDepth_arrayElem ha

private theorem clearDepth_dynSlot {slot idx : Word} {el l : StorageLayout} {es : Word}
    (h : dynamicArrayLayoutStorageSlotAndLayout? slot idx el = some (es, l)) :
    l.clearDepth = el.clearDepth := by
  unfold dynamicArrayLayoutStorageSlotAndLayout? at h
  cases ha : StorageLayout.arrayElementOffsetAndLayout? (SolidCore.Solidity.Shared.norm idx) el with
  | none => simp [ha, Bind.bind, Option.bind] at h
  | some p => simp [ha, Bind.bind, Option.bind] at h; cases h.2; exact clearDepth_arrayElem ha

mutual
private theorem stateEnvStep_storeStorageLayoutAt {s s' : State} {slot : Word} :
    ∀ (layout : StorageLayout) {v : Value}, StorageMap.WF s.storage →
      State.storeStorageLayoutAt s slot layout v = Except.ok s' → StateEnvStep s s'
  | .scalar _, _, hWF, h | .packedScalar _ _ _ _, _, hWF, h => by
      unfold State.storeStorageLayoutAt at h
      obtain ⟨_, _, h2⟩ := except_bind_ok h; cases h2; exact stateEnvStep_storeSlot hWF _ _
  | .struct layouts, _, hWF, h => by
      unfold State.storeStorageLayoutAt at h
      split at h; swap; cases h
      exact stateEnvStep_storeStructSlots layouts hWF h
  | .bytes, _, hWF, h | .string, _, hWF, h => by
      unfold State.storeStorageLayoutAt at h
      split at h; swap; cases h
      cases h; exact stateEnvStep_storeStorageBytesAt hWF _ _
  | .fixedArray _ el, _, hWF, h => by
      unfold State.storeStorageLayoutAt at h
      split at h; swap; cases h
      split_ifs at h
      exact stateEnvStep_storeFixedArrayLayoutSlots el _ hWF h
  | .dynamicArray el, _, hWF, h => by
      unfold State.storeStorageLayoutAt at h
      split at h
      · obtain ⟨s1, h1, h2⟩ := except_bind_ok h; cases h2
        have hs1 := stateEnvStep_storeDynamicArrayLayoutSlots el _ hWF h1
        exact hs1.trans (stateEnvStep_storeSlot hs1.1 _ _)
      · obtain ⟨s1, h1, h2⟩ := except_bind_ok h; cases h2
        have hs1 := stateEnvStep_storeDynamicArrayLayoutSlots el _ hWF h1
        exact hs1.trans (stateEnvStep_storeSlot hs1.1 _ _)
      · cases h
  | .mapping _ _, _, _, h => by unfold State.storeStorageLayoutAt at h; cases h
termination_by layout => (layout.clearDepth, 0)
decreasing_by
  all_goals (simp_wf; exact Prod.Lex.left _ _ (Nat.lt_succ_self _))

private theorem stateEnvStep_storeStructSlots {s s' : State} {slot : Word}
    {cursor : StorageLayoutCursor} : ∀ (layouts : List StorageLayout) {vs : List Value},
    StorageMap.WF s.storage →
    State.storeStructSlots s slot cursor layouts vs = Except.ok s' → StateEnvStep s s'
  | [], vs, hWF, h => by cases vs <;> simp [State.storeStructSlots] at h; subst h; exact StateEnvStep.refl hWF
  | l :: ls, [], _, h => by simp [State.storeStructSlots] at h
  | l :: ls, v :: vs, hWF, h => by
      unfold State.storeStructSlots at h
      obtain ⟨s1, h1, h2⟩ := except_bind_ok h
      have hs1 := stateEnvStep_storeStorageLayoutAt l hWF h1
      exact hs1.trans (stateEnvStep_storeStructSlots ls hs1.1 h2)
termination_by layouts => (StorageLayouts.clearDepth layouts, layouts.length + 1)
decreasing_by
  · simp_wf
    have hle : l.clearDepth ≤ StorageLayouts.clearDepth (l :: ls) := Nat.le_max_left _ _
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · simp_wf
    have hle : StorageLayouts.clearDepth ls ≤ StorageLayouts.clearDepth (l :: ls) := Nat.le_max_right _ _
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (Nat.lt_succ_self _)

private theorem stateEnvStep_storeFixedArrayLayoutSlots {s s' : State} {slot : Word}
    (el : StorageLayout) {idx : Nat} : ∀ (vs : List Value), StorageMap.WF s.storage →
    State.storeFixedArrayLayoutSlots s slot el idx vs = Except.ok s' → StateEnvStep s s'
  | [], hWF, h => by simp [State.storeFixedArrayLayoutSlots] at h; subst h; exact StateEnvStep.refl hWF
  | v :: vs, hWF, h => by
      unfold State.storeFixedArrayLayoutSlots at h; dsimp only at h
      cases hfp : fixedArrayLayoutStorageSlotAndLayout? slot idx el with
      | none => simp only [hfp, Bind.bind, Except.bind] at h; cases h
      | some pair =>
          obtain ⟨es, el'⟩ := pair
          simp only [hfp, Bind.bind, Except.bind] at h
          have hcd := clearDepth_fixedSlot hfp
          split at h
          · rename_i _ hws; obtain ⟨s1, h1, h2⟩ := except_bind_ok h
            have hs1 := stateEnvStep_storeWideSigned hWF (by rw [hws, h1])
            exact hs1.trans (stateEnvStep_storeFixedArrayLayoutSlots el vs hs1.1 h2)
          · obtain ⟨s1, h1, h2⟩ := except_bind_ok h
            have hs1 := stateEnvStep_storeStorageLayoutAt el' hWF h1
            exact hs1.trans (stateEnvStep_storeFixedArrayLayoutSlots el vs hs1.1 h2)
termination_by vs => (el.clearDepth, vs.length + 1)
decreasing_by
  · simp_wf; exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · simp_wf; rw [hcd]; exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · simp_wf; exact Prod.Lex.right _ (Nat.lt_succ_self _)

private theorem stateEnvStep_storeDynamicArrayLayoutSlots {s s' : State} {slot : Word}
    (el : StorageLayout) {idx : Nat} : ∀ (vs : List Value), StorageMap.WF s.storage →
    State.storeDynamicArrayLayoutSlots s slot el idx vs = Except.ok s' → StateEnvStep s s'
  | [], hWF, h => by simp [State.storeDynamicArrayLayoutSlots] at h; subst h; exact StateEnvStep.refl hWF
  | v :: vs, hWF, h => by
      unfold State.storeDynamicArrayLayoutSlots at h; dsimp only at h
      cases hfp : dynamicArrayLayoutStorageSlotAndLayout? slot idx el with
      | none => simp only [hfp, Bind.bind, Except.bind] at h; cases h
      | some pair =>
          obtain ⟨es, el'⟩ := pair
          simp only [hfp, Bind.bind, Except.bind] at h
          have hcd := clearDepth_dynSlot hfp
          split at h
          · rename_i _ hws; obtain ⟨s1, h1, h2⟩ := except_bind_ok h
            have hs1 := stateEnvStep_storeWideSigned hWF (by rw [hws, h1])
            exact hs1.trans (stateEnvStep_storeDynamicArrayLayoutSlots el vs hs1.1 h2)
          · obtain ⟨s1, h1, h2⟩ := except_bind_ok h
            have hs1 := stateEnvStep_storeStorageLayoutAt el' hWF h1
            exact hs1.trans (stateEnvStep_storeDynamicArrayLayoutSlots el vs hs1.1 h2)
termination_by vs => (el.clearDepth, vs.length + 1)
decreasing_by
  · simp_wf; exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · simp_wf; rw [hcd]; exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · simp_wf; exact Prod.Lex.right _ (Nat.lt_succ_self _)
end

private theorem stateEnvStep_clearLayoutSpanSlots :
    ∀ (rem off : Nat) (s : State) (slot : Word), StorageMap.WF s.storage →
      StateEnvStep s (State.clearLayoutSpanSlots s slot off rem)
  | 0, _, s, _, hWF => StateEnvStep.refl hWF
  | n + 1, off, s, slot, hWF => by
      simp only [State.clearLayoutSpanSlots]
      have h1 := stateEnvStep_storeSlot hWF (normWord (SolidCore.Solidity.Shared.norm slot + off)) 0
      exact h1.trans (stateEnvStep_clearLayoutSpanSlots n (off + 1) _ slot h1.1)

private theorem stateEnvStep_clearWideSigned {s s' : State} {slot : Word} {el : StorageLayout}
    (hWF : StorageMap.WF s.storage) (h : State.clearWideSignedArrayElement? s slot el = some s') :
    StateEnvStep s s' := by
  unfold State.clearWideSignedArrayElement? at h
  cases el <;> (try cases h)
  split at h <;> (try cases h)
  split_ifs at h <;> cases h
  exact stateEnvStep_storeSlot hWF _ _

mutual
private theorem stateEnvStep_clearStorageLayoutAt {s s' : State} {slot : Word}
    {layout : StorageLayout} (hWF : StorageMap.WF s.storage)
    (h : State.clearStorageLayoutAt s slot layout = Except.ok s') : StateEnvStep s s' := by
  unfold State.clearStorageLayoutAt at h
  cases layout with
  | scalar ty | packedScalar _ _ _ ty =>
      obtain ⟨_, _, h2⟩ := except_bind_ok h; cases h2; exact stateEnvStep_storeSlot hWF _ _
  | struct ls => exact stateEnvStep_clearStructLayoutSlots hWF h
  | bytes | string => exact stateEnvStep_deleteStorageBytesAt hWF slot h
  | dynamicArray _ => cases h; exact stateEnvStep_storeSlot hWF _ _
  | mapping _ _ => cases h; exact StateEnvStep.refl hWF
  | fixedArray _ _ => cases h; exact stateEnvStep_clearLayoutSpanSlots _ 0 s slot hWF

private theorem stateEnvStep_clearStructLayoutSlots {s s' : State} {slot : Word}
    {cur : StorageLayoutCursor} {ls : List StorageLayout} (hWF : StorageMap.WF s.storage)
    (h : State.clearStructLayoutSlots s slot cur ls = Except.ok s') : StateEnvStep s s' := by
  cases ls with
  | nil => simp [State.clearStructLayoutSlots] at h; subst h; exact StateEnvStep.refl hWF
  | cons l ls =>
      unfold State.clearStructLayoutSlots at h
      obtain ⟨s1, h1, h2⟩ := except_bind_ok h
      have hs1 := stateEnvStep_clearStorageLayoutAt hWF h1
      exact hs1.trans (stateEnvStep_clearStructLayoutSlots hs1.1 h2)
end

private theorem stateEnvStep_clearStorageLayoutAtFuel :
    ∀ (fuel : Nat) {s s' : State} {slot : Word} {layout : StorageLayout},
      StorageMap.WF s.storage →
      State.clearStorageLayoutAtFuel fuel s slot layout = Except.ok s' → StateEnvStep s s'
  | 0, _, _, _, _, hWF, h => stateEnvStep_clearStorageLayoutAt hWF h
  | fuel + 1, s, s', slot, layout, hWF, h => by
      unfold State.clearStorageLayoutAtFuel at h
      cases layout with
      | scalar ty | packedScalar _ _ _ ty =>
          obtain ⟨_, _, h2⟩ := except_bind_ok h; cases h2; exact stateEnvStep_storeSlot hWF _ _
      | bytes | string => exact stateEnvStep_deleteStorageBytesAt hWF slot h
      | mapping _ _ => cases h; exact StateEnvStep.refl hWF
      | struct ls =>
          obtain ⟨p, h1, h2⟩ := except_bind_ok h; cases h2
          refine foldlM_stateEnvStep_pair ls _ (fun st cur l st' cur' hw hl => ?_) hWF h1
          obtain ⟨s2, hc, hok⟩ := except_bind_ok hl; cases hok
          exact stateEnvStep_clearStorageLayoutAtFuel fuel hw hc
      | fixedArray sz el =>
          refine foldlM_stateEnvStep (List.range sz) _ (fun st i st' hw hi => ?_) hWF h
          dsimp only at hi; split at hi; swap; cases hi
          dsimp only [Bind.bind, Except.bind] at hi
          split at hi
          · cases hi; exact stateEnvStep_clearWideSigned hw (by assumption)
          · split at hi <;> cases hi; exact stateEnvStep_clearStorageLayoutAtFuel fuel hw (by assumption)
      | dynamicArray el =>
          obtain ⟨s1, h1, h2⟩ := except_bind_ok h; cases h2
          have hs1 : StateEnvStep s s1 := by
            refine foldlM_stateEnvStep (List.range _) _ (fun st i st' hw hi => ?_) hWF h1
            dsimp only at hi; split at hi; swap; cases hi
            dsimp only [Bind.bind, Except.bind] at hi
            split at hi
            · cases hi; exact stateEnvStep_clearWideSigned hw (by assumption)
            · split at hi <;> cases hi; exact stateEnvStep_clearStorageLayoutAtFuel fuel hw (by assumption)
          exact hs1.trans (stateEnvStep_storeSlot hs1.1 _ _)

private theorem stateEnvStep_clearDynamicArrayLayoutTail {s s' : State} {slot : Word}
    {el : StorageLayout} {start count : Nat} (hWF : StorageMap.WF s.storage)
    (h : State.clearDynamicArrayLayoutTail s slot el start count = Except.ok s') :
    StateEnvStep s s' := by
  unfold State.clearDynamicArrayLayoutTail at h
  refine foldlM_stateEnvStep (List.range count) _ (fun st i st' hw hi => ?_) hWF h
  dsimp only at hi; split at hi; swap; cases hi
  dsimp only [Bind.bind, Except.bind] at hi
  exact stateEnvStep_clearStorageLayoutAtFuel _ hw hi

private theorem stateEnvStep_storeWithDeepClear_dynArray_tail {signExt : Bool} {fuel : Nat}
    {s1 s' : State} {slot : Word} {el : StorageLayout} {vs : List Value} {oldLength : Nat}
    (ih : ∀ {st st' : State} {sl : Word} {l : StorageLayout} {v : Value},
      StorageMap.WF st.storage →
      State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel st sl l v = Except.ok st' →
      StateEnvStep st st')
    (hWF : StorageMap.WF s1.storage)
    (h : (do
      let s2 ← ((List.range vs.length).zip vs).foldlM (fun st pair => do
        let (es, el') ← match dynamicArrayLayoutStorageSlotAndLayout? slot pair.1 el with
          | some p => Except.ok p | none => Except.error RevertData.typeMismatch
        match State.storeWideSignedArrayCopyElement? st es el' pair.2 (signExtend := signExt) with
        | some stored => stored
        | none => State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel st es el' pair.2) s1
      let s3 ← if vs.length < oldLength then
        State.clearDynamicArrayLayoutTail s2 slot el vs.length (oldLength - vs.length)
        else Except.ok s2
      Except.ok (s3.storeSlot slot vs.length)) = Except.ok s') :
    StateEnvStep s1 s' := by
  obtain ⟨s2, h2, hrest2⟩ := except_bind_ok h
  have hs2 : StateEnvStep s1 s2 := by
    refine foldlM_stateEnvStep _ _ (fun st pair st' hw hi => ?_) hWF h2
    dsimp only at hi; split at hi; swap; cases hi
    dsimp only [Bind.bind, Except.bind] at hi
    split at hi
    · rename_i _ hws; exact stateEnvStep_storeWideSigned hw (by rw [hws, hi])
    · exact ih hw hi
  dsimp only at hrest2
  split_ifs at hrest2
  · obtain ⟨s3, h3, h4⟩ := except_bind_ok hrest2; cases h4
    have hs3 := stateEnvStep_clearDynamicArrayLayoutTail hs2.1 h3
    exact (hs2.trans hs3).trans (stateEnvStep_storeSlot hs3.1 _ _)
  · dsimp only [Bind.bind, Except.bind] at hrest2; cases hrest2
    exact hs2.trans (stateEnvStep_storeSlot hs2.1 _ _)

private theorem stateEnvStep_storeWithDeepClear_dynArray {signExt : Bool} {fuel : Nat}
    {s s' : State} {slot : Word} {el : StorageLayout} {vs : List Value}
    (ih : ∀ {st st' : State} {sl : Word} {l : StorageLayout} {v : Value},
      StorageMap.WF st.storage →
      State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel st sl l v = Except.ok st' →
      StateEnvStep st st')
    (hWF : StorageMap.WF s.storage)
    (h : (do
      let oldLength := SolidCore.Solidity.Shared.norm (s.loadSlot slot)
      let s1 ← match el with
        | StorageLayout.packedScalar _ _ _ _ =>
            (List.range vs.length).foldlM (fun st i => do
              let (es, _) ← match dynamicArrayLayoutStorageSlotAndLayout? slot i el with
                | some p => Except.ok p | none => Except.error RevertData.typeMismatch
              Except.ok (st.storeSlot es 0)) s
        | _ => Except.ok s
      let s2 ← ((List.range vs.length).zip vs).foldlM (fun st pair => do
        let (es, el') ← match dynamicArrayLayoutStorageSlotAndLayout? slot pair.1 el with
          | some p => Except.ok p | none => Except.error RevertData.typeMismatch
        match State.storeWideSignedArrayCopyElement? st es el' pair.2 (signExtend := signExt) with
        | some stored => stored
        | none => State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel st es el' pair.2) s1
      let s3 ← if vs.length < oldLength then
        State.clearDynamicArrayLayoutTail s2 slot el vs.length (oldLength - vs.length)
        else Except.ok s2
      Except.ok (s3.storeSlot slot vs.length)) = Except.ok s') :
    StateEnvStep s s' := by
  have h1s : ∃ s1, StateEnvStep s s1 ∧
      (do
        let s2 ← ((List.range vs.length).zip vs).foldlM (fun st pair => do
          let (es, el') ← match dynamicArrayLayoutStorageSlotAndLayout? slot pair.1 el with
            | some p => Except.ok p | none => Except.error RevertData.typeMismatch
          match State.storeWideSignedArrayCopyElement? st es el' pair.2 (signExtend := signExt) with
          | some stored => stored
          | none => State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel st es el' pair.2) s1
        let s3 ← if vs.length < SolidCore.Solidity.Shared.norm (s.loadSlot slot) then
          State.clearDynamicArrayLayoutTail s2 slot el vs.length (SolidCore.Solidity.Shared.norm (s.loadSlot slot) - vs.length)
          else Except.ok s2
        Except.ok (s3.storeSlot slot vs.length)) = Except.ok s' := by
    cases el with
    | packedScalar _ _ _ _ =>
        obtain ⟨s1, h1, hrest1⟩ := except_bind_ok h
        exact ⟨s1, foldlM_stateEnvStep (List.range vs.length) _ (fun st i st' hw hi => by dsimp only at hi; split at hi; swap; cases hi; cases hi; exact stateEnvStep_storeSlot hw _ _) hWF h1, hrest1⟩
    | _ => obtain ⟨s1, h1, hrest1⟩ := except_bind_ok h; cases h1; exact ⟨s, StateEnvStep.refl hWF, hrest1⟩
  obtain ⟨s1, hs1, hrest⟩ := h1s; exact hs1.trans (stateEnvStep_storeWithDeepClear_dynArray_tail ih hs1.1 hrest)

private theorem stateEnvStep_storeStorageLayoutAtWithDeepClearFuelMode (signExt : Bool) :
    ∀ (fuel : Nat) {s s' : State} {slot : Word} {layout : StorageLayout} {v : Value},
      StorageMap.WF s.storage →
      State.storeStorageLayoutAtWithDeepClearFuelMode signExt fuel s slot layout v = Except.ok s' →
      StateEnvStep s s'
  | 0, _, _, _, _, _, hWF, h => stateEnvStep_storeStorageLayoutAt _ hWF h
  | fuel + 1, s, s', slot, layout, v, hWF, h => by
      have ih := @stateEnvStep_storeStorageLayoutAtWithDeepClearFuelMode signExt fuel
      unfold State.storeStorageLayoutAtWithDeepClearFuelMode at h
      split at h
      · split_ifs at h
        obtain ⟨p, h1, h2⟩ := except_bind_ok h; cases h2
        refine foldlM_stateEnvStep_pair _ _ (fun st cur pair st' cur' hw hl => ?_) hWF h1
        obtain ⟨s2, hc, hok⟩ := except_bind_ok hl; cases hok
        exact ih hw hc
      · dsimp only at h; split_ifs at h
        all_goals
          refine foldlM_stateEnvStep _ _ (fun st pair st' hw hi => ?_) hWF h
          split at hi; swap; cases hi
          dsimp only [Bind.bind, Except.bind] at hi
          split at hi
          · rename_i _ hws; exact stateEnvStep_storeWideSigned hw (by rw [hws, hi])
          · exact ih hw hi
      · exact stateEnvStep_storeWithDeepClear_dynArray ih hWF h
      · exact stateEnvStep_storeWithDeepClear_dynArray ih hWF h
      · exact stateEnvStep_storeStorageLayoutAt _ hWF h

private theorem stateEnvStep_storeStorageLayoutAtWithDeepClear {s s' : State} {slot : Word}
    {layout : StorageLayout} {v : Value} {signExt : Bool} (hWF : StorageMap.WF s.storage)
    (h : State.storeStorageLayoutAtWithDeepClear s slot layout v signExt = Except.ok s') :
    StateEnvStep s s' :=
  stateEnvStep_storeStorageLayoutAtWithDeepClearFuelMode signExt _ hWF h

/-! ## `Runtime` storage/event/lvalue write lemmas preserving `StateEnvStep` -/

private theorem stateEnvStep_storeStorageField {ctx : Context} {rt rt' : Runtime}
    {name : String} {v : Value} (hWF : StorageMap.WF rt.state.storage)
    (h : rt.storeStorageField ctx name v = Except.ok rt') : StateEnvStep rt.state rt'.state := by
  unfold Runtime.storeStorageField at h; dsimp only at h
  cases hf : ctx.storageField? name with
  | none => simp only [hf, Bind.bind, Except.bind] at h; cases h
  | some field =>
      simp only [hf, Bind.bind, Except.bind] at h
      obtain ⟨mv, _, h2⟩ := except_bind_ok h
      cases hl : field.layout? with
      | none =>
          simp only [hl] at h2; obtain ⟨_, _, h3⟩ := except_bind_ok h2; cases h3
          exact stateEnvStep_storeFieldWord hWF field _
      | some lay =>
          simp only [hl] at h2; cases lay with
          | dynamicArray _ | struct _ | fixedArray _ _ | packedScalar _ _ _ _ =>
              obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3
              exact stateEnvStep_storeStorageLayoutAt _ hWF hs
          | bytes | string =>
              cases mv <;> (try cases h2); exact stateEnvStep_storeStorageBytesAt hWF _ _
          | mapping _ _ => cases h2
          | scalar _ =>
              obtain ⟨_, _, h3⟩ := except_bind_ok h2; cases h3
              exact stateEnvStep_storeFieldWord hWF field _

private theorem stateEnvStep_storeStorageFieldWithDeepClear {ctx : Context} {rt rt' : Runtime}
    {name : String} {v : Value} {signExt : Bool} (hWF : StorageMap.WF rt.state.storage)
    (h : rt.storeStorageFieldWithDeepClear ctx name v signExt = Except.ok rt') :
    StateEnvStep rt.state rt'.state := by
  unfold Runtime.storeStorageFieldWithDeepClear at h; dsimp only at h
  split at h; swap; cases h
  dsimp only [Bind.bind, Except.bind] at h
  obtain ⟨mv, _, h2⟩ := except_bind_ok h
  split at h2
  · obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
  · obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
  · obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
  · obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
  · exact stateEnvStep_storeStorageField hWF h2

private theorem stateEnvStep_storeStorageBasePathWithDeepClear {ctx : Context} {rt rt' : Runtime}
    {base : StorageBase} {idxs : List Value} {v : Value} {signExt : Bool}
    (hWF : StorageMap.WF rt.state.storage)
    (h : rt.storeStorageBasePathWithDeepClear ctx base idxs v signExt = Except.ok rt') :
    StateEnvStep rt.state rt'.state := by
  unfold Runtime.storeStorageBasePathWithDeepClear at h
  obtain ⟨mv, _, h1⟩ := except_bind_ok h
  obtain ⟨p, _, h2⟩ := except_bind_ok h1
  obtain ⟨_, hs, h3⟩ := except_bind_ok h2; cases h3
  exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs

private theorem stateEnvStep_storeStorageIndexWithDeepClear {ctx : Context} {rt rt' : Runtime}
    {name : String} {idx v : Value} (hWF : StorageMap.WF rt.state.storage)
    (h : rt.storeStorageIndexWithDeepClear ctx name idx v = Except.ok rt') :
    StateEnvStep rt.state rt'.state := by
  unfold Runtime.storeStorageIndexWithDeepClear at h; dsimp only at h
  cases hf : ctx.storageField? name with
  | none => simp only [hf, Bind.bind, Except.bind] at h; cases h
  | some field =>
      simp only [hf, Bind.bind, Except.bind] at h
      obtain ⟨mv, _, h2⟩ := except_bind_ok h
      split at h2
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2; obtain ⟨_, hs, h4⟩ := except_bind_ok h3; cases h4
        exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2; obtain ⟨_, _, h4⟩ := except_bind_ok h3
        obtain ⟨_, hs, h5⟩ := except_bind_ok h4; cases h5; exact stateEnvStep_storeStorageByteAt hWF _ _ _ hs
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2; obtain ⟨_, _, h4⟩ := except_bind_ok h3
        obtain ⟨_, hs, h5⟩ := except_bind_ok h4; cases h5; exact stateEnvStep_storeStorageByteAt hWF _ _ _ hs
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2
        split_ifs at h3
        split at h3
        · obtain ⟨_, hs, h5⟩ := except_bind_ok h3; cases h5; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
        · cases h3
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2
        split_ifs at h3
        split at h3
        · obtain ⟨_, hs, h5⟩ := except_bind_ok h3; cases h5; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
        · cases h3
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2
        split at h3
        · obtain ⟨_, hs, h5⟩ := except_bind_ok h3; cases h5; exact stateEnvStep_storeStorageLayoutAtWithDeepClear hWF hs
        · cases h3
      · cases h2
      · cases h2
      · obtain ⟨_, _, h3⟩ := except_bind_ok h2; obtain ⟨_, _, h4⟩ := except_bind_ok h3; cases h4
        exact stateEnvStep_storeSlot hWF _ _

private theorem stateEnvStep_storeImmutableField {ctx : Context} {rt rt' : Runtime}
    {name : String} {v : Value} (hWF : StorageMap.WF rt.state.storage)
    (h : rt.storeImmutableField ctx name v = Except.ok rt') : StateEnvStep rt.state rt'.state := by
  unfold Runtime.storeImmutableField at h
  split_ifs at h; · cases h
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  cases hf : ctx.immutableField? name with
  | none => simp only [hf] at h; cases h
  | some field =>
      simp only [hf] at h; cases hc : field.ty.coerceValue? v with
      | none => simp only [hc] at h; cases h
      | some _ => simp only [hc] at h; cases h; exact stateEnvStep_storeImmutable hWF _ _

private theorem storeMemory?_state {rt u : Runtime} {id : Nat} {v : Value}
    (h : rt.storeMemory? id v = some u) : u.state = rt.state := by
  unfold Runtime.storeMemory? at h
  cases hl : rt.loadMemory? id with
  | none => rw [hl] at h; cases h
  | some _ => rw [hl] at h; cases h; exact memoryStoredValue_state rt v

private theorem memoryStoreValue_state (rt : Runtime) (v : Value) :
    (rt.memoryStoreValue v).1.state = rt.state := by
  unfold Runtime.memoryStoreValue; cases v <;>
    (dsimp only; try split_ifs) <;> simp [Runtime.allocMemory, memoryStoredValue_state]

private theorem stateEnvStep_writeContainer {ctx : Context} :
    ∀ (target : ResolvedLValue) {rt rt' : Runtime} {v : Value},
      StorageMap.WF rt.state.storage →
      target.writeContainer ctx rt v = Except.ok rt' → StateEnvStep rt.state rt'.state
  | .local x, rt, rt', v, hWF, h => by
      simp only [ResolvedLValue.writeContainer] at h; split at h
      · split at h
        · rename_i hs; cases h; rw [storeMemory?_state hs]; exact StateEnvStep.refl hWF
        · cases h
      · cases ha : rt.assignLocal? x v with
        | none => simp only [ha] at h; cases h
        | some u => simp only [ha] at h; cases h; rw [assignLocal?_state ha]; exact StateEnvStep.refl hWF
  | .memoryCell id, rt, rt', v, hWF, h => by
      simp only [ResolvedLValue.writeContainer] at h
      cases hs : rt.storeMemory? id v with
      | none => simp only [hs] at h; cases h
      | some u => simp only [hs] at h; cases h; rw [storeMemory?_state hs]; exact StateEnvStep.refl hWF
  | .immutable _, _, _, _, hWF, h => stateEnvStep_storeImmutableField hWF h
  | .storageField _, _, _, _, hWF, h => stateEnvStep_storeStorageFieldWithDeepClear hWF h
  | .storageIndex _ _, _, _, _, hWF, h => stateEnvStep_storeStorageIndexWithDeepClear hWF h
  | .storagePath _ _, _, _, _, hWF, h => stateEnvStep_storeStorageBasePathWithDeepClear hWF h
  | .storageSlotPath _ _ _, _, _, _, hWF, h => stateEnvStep_storeStorageBasePathWithDeepClear hWF h
  | .valueIndex base _, rt, rt', v, hWF, h => by
      unfold ResolvedLValue.writeContainer at h
      obtain ⟨_, _, h1⟩ := except_bind_ok h
      obtain ⟨_, _, h2⟩ := except_bind_ok h1
      obtain ⟨_, _, h3⟩ := except_bind_ok h2
      have hms := memoryStoreValue_state rt v
      exact hms ▸ stateEnvStep_writeContainer base (hms ▸ hWF) h3

private theorem stateEnvStep_write {ctx : Context} {target : ResolvedLValue}
    {rt rt' : Runtime} {v : Value} (hWF : StorageMap.WF rt.state.storage)
    (h : target.write ctx rt v = Except.ok rt') : StateEnvStep rt.state rt'.state := by
  cases target with
  | «local» x =>
      simp only [ResolvedLValue.write] at h
      cases ha : rt.assignLocal? x v with
      | none => simp only [ha] at h; cases h
      | some u => simp only [ha] at h; cases h; rw [assignLocal?_state ha]; exact StateEnvStep.refl hWF
  | memoryCell id =>
      simp only [ResolvedLValue.write] at h
      cases hs : rt.storeMemory? id v with
      | none => simp only [hs] at h; cases h
      | some u => simp only [hs] at h; cases h; rw [storeMemory?_state hs]; exact StateEnvStep.refl hWF
  | immutable _ => exact stateEnvStep_storeImmutableField hWF h
  | storageField _ => exact stateEnvStep_storeStorageFieldWithDeepClear hWF h
  | storageIndex _ _ => exact stateEnvStep_storeStorageIndexWithDeepClear hWF h
  | storagePath _ _ => exact stateEnvStep_storeStorageBasePathWithDeepClear hWF h
  | storageSlotPath _ _ _ => exact stateEnvStep_storeStorageBasePathWithDeepClear hWF h
  | valueIndex base _ =>
      unfold ResolvedLValue.write at h
      obtain ⟨_, _, h1⟩ := except_bind_ok h
      obtain ⟨_, _, h2⟩ := except_bind_ok h1
      obtain ⟨_, _, h3⟩ := except_bind_ok h2
      have hms := memoryStoreValue_state rt v
      exact hms ▸ stateEnvStep_writeContainer base (hms ▸ hWF) h3

private theorem stateEnvStep_emitEvent {ctx : Context} {rt rt' : Runtime}
    {name : String} {vs : List Value} (hWF : StorageMap.WF rt.state.storage)
    (h : rt.emitEvent ctx name vs = Except.ok rt') : StateEnvStep rt.state rt'.state := by
  unfold Runtime.emitEvent at h; dsimp only at h
  cases hd : ctx.eventDecl? name with
  | none => simp only [hd] at h; cases h
  | some _ =>
      simp only [hd] at h; split at h
      · cases h; exact ⟨hWF, rfl, Or.inl rfl⟩
      · cases h

/-! ## Computable checker `stateEnvSafeCStmtE` -/

mutual
/-- Request-free SolidCore statements that preserve `StateEnvStep`. -/
def stateEnvSafeCStmtE (table : FunctionTable) : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip => true
  | _ + 1, .varDecl _ _ none => true
  | _ + 1, .varDecl _ _ (some e) => noStateMutExprE e
  | _ + 1, .assign lv e => noStateMutExprE lv.toExpr && noStateMutExprE e
  | _ + 1, .emitEvent _ es => es.all noStateMutExprE
  | _ + 1, .revert _ es => es.all noStateMutExprE
  | _ + 1, .returnValues es => es.all noStateMutExprE
  | _ + 1, .requireCustom c _ es => noStateMutExprE c && es.all noStateMutExprE
  | _ + 1, .storageAlias _ _ => true
  | _ + 1, .storageAliasFrom _ _ => true
  | _ + 1, .storageAliasAssignSlot _ _ _ => true
  | _ + 1, .storageAliasAssignSlotOf _ e _ => noStateMutExprE e
  | k + 1, .block ss => stateEnvSafeCStmtsE table k ss
  | k + 1, .unchecked b => stateEnvSafeCStmtE table k b
  | k + 1, .ifElse c t e =>
      noStateMutExprE c && stateEnvSafeCStmtE table k t && stateEnvSafeCStmtE table k e
  | k + 1, .storageAliasFromPath _ _ idxs => idxs.all noStateMutExprE
  | k + 1, .captureReturn _ body => stateEnvSafeCStmtE table k body
  | k + 1, .internalCall _ fn args =>
      args.all noStateMutExprE &&
      match table.lookup? fn with
      | some G => stateEnvSafeCStmtE table k G.body
      | none => false
  | _ + 1, _ => false

def stateEnvSafeCStmtsE (table : FunctionTable) (k : Nat) : List CStmt → Bool
  | [] => true
  | s :: ss => stateEnvSafeCStmtE table k s && stateEnvSafeCStmtsE table k ss
end

/-! ## Result invariant & per-constructor soundness helpers (each ≤ 45 lines) -/

private theorem solI_caught_ok {α : Type} {t : SolI α} {a : α}
    (h : t.caught = pure (Except.ok a)) : t = pure a := by
  rcases solI_caught_eq_pure h with ⟨_, ht, hok⟩ | ⟨_, herr⟩
  · cases hok; exact ht
  · cases herr

private theorem evalRefArg_eq' {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : noStateMutExprE e = true) (h : Expr.evalRefArg ctx rt e = pure (v, rt')) : rt' = rt := by
  cases e with
  | var _ =>
      simp only [Expr.evalRefArg] at h; split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · exact exprEvalFuel_eq _ ctx rt rt' (.var _) v rfl h
  | _ => exact exprEvalFuel_eq _ ctx rt rt' _ v hm h

private theorem evalRefArgListFuel_eq {ctx : Context} :
    ∀ (fuel : Nat) (args : List CExpr) {rt rt' : Runtime} {vs : List Value},
      args.all noStateMutExprE = true →
      Expr.evalRefArgListFuel fuel ctx rt args = pure (vs, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by rw [Expr.evalRefArgListFuel] at h; cases h
  | _ + 1, [], _, _, _, _, h => by simp [Expr.evalRefArgListFuel] at h; cases h; rfl
  | k + 1, e :: es, rt, rt', _, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm
      rw [Expr.evalRefArgListFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
      have hr1 := evalRefArg_eq' hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; cases h4
      exact evalRefArgListFuel_eq k es hm.2 h3

private def ResStateEnvSafe (st : State) : Result → Prop
  | .normal rt' => StateEnvStep st rt'.state
  | .returned rt' _ => StateEnvStep st rt'.state
  | .reverted _ _ => True
  | .broke rt' => StateEnvStep st rt'.state
  | .continued rt' => StateEnvStep st rt'.state
  | .selfdestructed _ => True

private theorem popScope_safe {st : State} {r1 : Result} (hs : ResStateEnvSafe st r1) :
    ResStateEnvSafe st (r1.mapRuntime Runtime.popScope) := by
  cases r1 <;> simpa [ResStateEnvSafe, Result.mapRuntime, Runtime.popScope] using hs

private theorem varDecl_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {ty : Ty} {x : String} {oe : Option CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hm : match oe with | none => true | some e => noStateMutExprE e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.varDecl ty x oe) = pure r) :
    ResStateEnvSafe rt.state r := by
  cases oe with
  | none => simp [Stmt.eval] at h; cases h; exact StateEnvStep.refl hWF
  | some e =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
      cases v1 with
      | error _ => cases h2; trivial
      | ok p =>
          rcases p with ⟨val, r1⟩
          have hrt := exprEvalFuel_eq _ ctx rt r1 e val hm (solI_caught_ok h1)
          subst r1; dsimp only at h2
          cases hc : ty.coerceValue? val with
          | none => simp only [hc] at h2; cases h2; trivial
          | some _ => simp only [hc] at h2; cases h2; exact StateEnvStep.refl hWF

private theorem assignWrite_safe {ctx : Context} {rt : Runtime} {resolved : ResolvedLValue}
    {val : Value} {isStorSrc : Bool} {rt' : Runtime} (hWF : StorageMap.WF rt.state.storage)
    (h : (if isStorSrc = true then
      match resolved with
      | .storageField name => Runtime.storeStorageFieldWithDeepClear ctx rt name val false
      | _ => match resolved.asStoragePath? with
        | some (base, idxs) => Runtime.storeStorageBasePathWithDeepClear ctx rt base idxs val false
        | none => resolved.write ctx rt val
      else resolved.write ctx rt val) = Except.ok rt') : StateEnvStep rt.state rt'.state := by
  split_ifs at h
  · cases resolved with
    | storageField _ => exact stateEnvStep_storeStorageFieldWithDeepClear hWF h
    | _ =>
        dsimp only at h; split at h
        · exact stateEnvStep_storeStorageBasePathWithDeepClear hWF h
        · exact stateEnvStep_write hWF h
  · exact stateEnvStep_write hWF h

private theorem assign_rhs_safe {ctx : Context} {rt : Runtime} {lv : LValue} {e : CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hlv : noStateMutExprE lv.toExpr = true) (he : noStateMutExprE e = true)
    (h : (do
      let rhs ← (if lv.wantsMemoryRefRhs rt then Expr.evalMemoryRefPreserving ctx rt e else Expr.eval ctx rt e).caught
      match rhs with
      | Except.ok (value, runtime') => do
          let target ← (lv.resolveWithRuntime ctx runtime').caught
          match target with
          | Except.ok (resolved, runtime'') =>
              match (if (match e with | .storageRead _ _ _ => true | .var name => (rt.lookupStorageBase? name).isSome | _ => false) = true then
                match resolved with
                | .storageField name => Runtime.storeStorageFieldWithDeepClear ctx runtime'' name value false
                | _ => match resolved.asStoragePath? with
                  | some (base, indexes) => Runtime.storeStorageBasePathWithDeepClear ctx runtime'' base indexes value false
                  | none => resolved.write ctx runtime'' value
                else resolved.write ctx runtime'' value) with
              | Except.ok updated => pure (Result.normal updated)
              | Except.error err => pure (Result.reverted rt err)
          | Except.error err => pure (Result.reverted rt err)
      | Except.error err => pure (Result.reverted rt err)) = pure r) :
    ResStateEnvSafe rt.state r := by
  obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨val, r1⟩
      have hp1 := solI_caught_ok h1
      have hrt1 : r1 = rt := by
        split_ifs at hp1
        · exact evalMemRefPres_eq he hp1
        · exact exprEvalFuel_eq _ ctx rt r1 e val he hp1
      subst r1; dsimp only at h2; obtain ⟨v2, h3, h4⟩ := solI_bind_eq_pure h2
      cases v2 with
      | error _ => cases h4; trivial
      | ok q =>
          rcases q with ⟨res, r2⟩
          have hp2 := solI_caught_ok h3
          simp only [LValue.resolveWithRuntime, Expr.resolveLValue] at hp2
          have hrt2 : r2 = rt := resolveLValueFuel_eq _ ctx rt r2 lv.toExpr res hlv hp2
          subst r2; dsimp only at h4
          split at h4
          · rename_i hw; cases h4; exact assignWrite_safe hWF hw
          · cases h4; trivial

private theorem assign_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {lv : LValue} {e : CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hlv : noStateMutExprE lv.toExpr = true) (he : noStateMutExprE e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.assign lv e) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  cases lv with
  | var x =>
      cases e with
      | var y =>
          dsimp only at h; split at h
          · split at h
            · rename_i u ha; cases h
              have hst : u.state = rt.state := by
                unfold Runtime.assignLocalRaw? at ha; split at ha <;> cases ha; rfl
              dsimp only [ResStateEnvSafe]; rw [hst]; exact StateEnvStep.refl hWF
            · cases h; trivial
          · exact assign_rhs_safe hWF hlv he h
      | _ => exact assign_rhs_safe hWF hlv he h
  | _ => exact assign_rhs_safe hWF hlv he h

private theorem all_filterMap_getElem {α : Type} (p : α → Bool) (xs : List α) (idxs : List Nat)
    (h : xs.all p = true) : (idxs.filterMap (fun i => xs[i]?)).all p = true := by
  induction idxs with
  | nil => rfl
  | cons i is ih =>
      simp only [List.filterMap_cons]
      cases hg : xs[i]? with
      | none => exact ih
      | some x => simp only [List.all_cons, ih, Bool.and_true]; exact List.all_eq_true.mp h x (List.mem_of_getElem? hg)

private theorem emitEvent_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {name : String} {es : List CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage) (hm : es.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.emitEvent name es) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨sched, r1⟩
      have hrt := exprEvalList_noStateMutE_eq (all_filterMap_getElem _ es _ hm) (solI_caught_ok h1)
      subst r1; dsimp only at h2
      split at h2
      · split at h2
        · cases h2; exact stateEnvStep_emitEvent hWF (by assumption)
        · cases h2; trivial
      · cases h2; trivial

private theorem internalCallAssign_safe {st0 : State} {rtBase : Runtime} {outs : List String}
    {ws : List Value} {r : Result} (hs : StateEnvStep st0 rtBase.state)
    (hfa : internalCallAssign rtBase outs ws = pure r) :
    ResStateEnvSafe st0 r := by
  unfold internalCallAssign at hfa; split_ifs at hfa
  · cases hfa; exact hs
  · split at hfa
    · rename_i ha; cases hfa; simpa [ResStateEnvSafe, assignNamedValuesRef?_state _ _ ha] using hs
    · cases hfa; trivial

private theorem internalCall_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {outs : List String} {fn : String} {args : List CExpr} {rt : Runtime} {G : InternalFunction}
    {r : Result} (hWF : StorageMap.WF rt.state.storage)
    (hargs : args.all noStateMutExprE = true) (hlu : table.lookup? fn = some G)
    (hbody : ∀ rt0 r1, StorageMap.WF rt0.state.storage →
      Stmt.eval n table { ctx with checked := true } rt0 G.body = pure r1 →
      ResStateEnvSafe rt0.state r1)
    (h : Stmt.eval (n + 1) table ctx rt (.internalCall outs fn args) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨vs, r1⟩
      have hp := solI_caught_ok h1; simp only [Expr.evalRefArgList] at hp
      have hrt := evalRefArgListFuel_eq _ args hargs hp
      subst r1; simp only [hlu] at h2
      cases hen : internalCallEnter? G vs rt with
      | none => simp only [hen] at h2; cases h2; trivial
      | some pIn =>
          obtain ⟨rtIn, savedLocals⟩ := pIn
          simp only [hen] at h2
          have hstIn : rtIn.state = rt.state := by
            unfold internalCallEnter? at hen; split at hen <;> cases hen; rfl
          obtain ⟨r1, hb1, hb2⟩ := solI_bind_eq_pure h2
          have hs1 := hbody rtIn r1 (hstIn ▸ hWF) hb1
          cases r1 with
          | reverted _ _ | broke _ | continued _ | selfdestructed _ => cases hb2; trivial
          | normal rt1 =>
              dsimp only [internalCallFinish] at hb2
              split at hb2
              · exact internalCallAssign_safe (hstIn ▸ hs1) hb2
              · cases hb2; trivial
          | returned rt1 rvs =>
              dsimp only [internalCallFinish] at hb2
              split at hb2
              · exact internalCallAssign_safe (hstIn ▸ hs1) hb2
              · cases hb2; trivial

private theorem revert_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {err : String} {es : List CExpr} {r : Result}
    (h : Stmt.eval (n + 1) table ctx rt (.revert err es) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, _, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok _ =>
      dsimp only at h2; split at h2
      · split at h2
        · split at h2 <;> (cases h2; trivial)
        · cases h2; trivial
      · cases h2; trivial

private theorem requireCustom_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {c : CExpr} {err : String} {es : List CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hc : noStateMutExprE c = true) (hes : es.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.requireCustom c err es) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨cv, r1⟩
  have hrt := exprEvalFuel_eq _ ctx rt r1 c cv hc (solI_caught_ok h1)
  subst r1; dsimp only at h2; obtain ⟨v2, h3, h4⟩ := solI_bind_eq_pure h2
  cases v2 <;> (try cases h4; trivial)
  rename_i q; rcases q with ⟨vs, r2⟩
  have hrt2 := exprEvalList_noStateMutE_eq hes (solI_caught_ok h3)
  subst r2; dsimp only at h4; split at h4 <;> (try cases h4; trivial)
  split_ifs at h4
  · cases h4; exact StateEnvStep.refl hWF
  · split at h4 <;> (cases h4; trivial)

private theorem storageAliasSlotOf_safe {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {a : String} {e : CExpr} {lay : StorageLayout} {r : Result}
    (hWF : StorageMap.WF rt.state.storage) (he : noStateMutExprE e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignSlotOf a e lay) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨sv, r1⟩
  have hrt := exprEvalFuel_eq _ ctx rt r1 e sv he (solI_caught_ok h1)
  subst r1; dsimp only at h2; split at h2 <;> (try cases h2; trivial)
  split at h2 <;> (try cases h2; trivial)
  rename_i u ha; cases h2
  have hst : u.state = rt.state := by
    unfold Runtime.assignStorageRefValue? at ha; split at ha <;> (try cases ha)
    all_goals (split at ha <;> cases ha; rfl)
  dsimp only [ResStateEnvSafe]; rw [hst]; exact StateEnvStep.refl hWF

private theorem storageAliasFromPath_safe {n : Nat} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {a b : String} {idxs : List CExpr} {r : Result} (hWF : StorageMap.WF rt.state.storage)
    (he : idxs.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasFromPath a b idxs) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> (try cases h; trivial)
  obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨vs, r1⟩
  have hrt := exprEvalList_noStateMutE_eq he (solI_caught_ok h1)
  subst r1; dsimp only at h2; split at h2 <;> (cases h2; try trivial)
  exact StateEnvStep.refl hWF

private theorem storageAliasSlot_safe {n : Nat} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {a : String} {sl : Word} {lay : StorageLayout} {r : Result} (hWF : StorageMap.WF rt.state.storage)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignSlot a sl lay) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; split at h <;> (try cases h; trivial)
  rename_i u ha; cases h
  have hst : u.state = rt.state := by
    unfold Runtime.assignStorageRefValue? at ha; split at ha <;> (try cases ha)
    all_goals (split at ha <;> cases ha; rfl)
  dsimp only [ResStateEnvSafe]; rw [hst]; exact StateEnvStep.refl hWF

private theorem returnValues_safe {n : Nat} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {es : List CExpr} {r : Result} (hWF : StorageMap.WF rt.state.storage) (he : es.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.returnValues es) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨vs, r1⟩
  have hrt := evalReturnListFuel_eq _ es rt r1 vs he (solI_caught_ok h1)
  subst r1; cases h2; exact StateEnvStep.refl hWF

private theorem captureReturn_safe {n : Nat} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {outs : List String} {body : CStmt} {r : Result}
    (hb : ∀ r1, Stmt.eval n table ctx rt body = pure r1 → ResStateEnvSafe rt.state r1)
    (h : Stmt.eval (n + 1) table ctx rt (.captureReturn outs body) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h
  have hs := hb r1 h1
  cases r1 with
  | returned rt1 vs =>
      dsimp only at h2; split at h2; · cases h2; exact hs
      · cases ha : rt1.assignNamedValues? outs vs with
        | none => simp only [ha] at h2; cases h2; trivial
        | some u => simp only [ha] at h2; cases h2; simpa [ResStateEnvSafe, assignNamedValues?_state _ _ ha] using hs
  | _ => cases h2; exact hs

private theorem ifElse_safe {n : Nat} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {c : CExpr} {t e : CStmt} {r : Result} (hc : noStateMutExprE c = true)
    (ht : Stmt.eval n table ctx rt t = pure r → ResStateEnvSafe rt.state r)
    (he : Stmt.eval n table ctx rt e = pure r → ResStateEnvSafe rt.state r)
    (h : Stmt.eval (n + 1) table ctx rt (.ifElse c t e) = pure r) : ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨cv, r1⟩
  have hrt := exprEvalFuel_eq _ ctx rt r1 c cv hc (solI_caught_ok h1)
  subst r1; dsimp only at h2; split at h2 <;> (try cases h2; trivial)
  split_ifs at h2
  · exact ht h2
  · exact he h2

mutual
private theorem stmtEval_stateEnvSafe (table : FunctionTable) :
    ∀ (k n : Nat) (ctx : Context) (rt : Runtime) (cs : CStmt) (r : Result),
      StorageMap.WF rt.state.storage → stateEnvSafeCStmtE table k cs = true →
      Stmt.eval n table ctx rt cs = pure r → ResStateEnvSafe rt.state r
  | 0, _, _, _, _, _, _, hm, _ => by simp [stateEnvSafeCStmtE] at hm
  | _ + 1, 0, _, _, _, _, _, _, h => by rw [Stmt.eval] at h; cases h
  | k + 1, n + 1, ctx, rt, cs, r, hWF, hm, h => by
      cases cs with
      | skip => simp [Stmt.eval] at h; cases h; exact StateEnvStep.refl hWF
      | varDecl _ _ oe => exact varDecl_safe hWF (by cases oe <;> simp [stateEnvSafeCStmtE] at hm ⊢; exact hm) h
      | assign _ _ => simp only [stateEnvSafeCStmtE, Bool.and_eq_true] at hm; exact assign_safe hWF hm.1 hm.2 h
      | emitEvent _ _ => exact emitEvent_safe hWF (by simpa [stateEnvSafeCStmtE] using hm) h
      | revert _ _ => exact revert_safe h
      | returnValues _ => exact returnValues_safe hWF (by simpa [stateEnvSafeCStmtE] using hm) h
      | requireCustom _ _ _ => simp only [stateEnvSafeCStmtE, Bool.and_eq_true] at hm; exact requireCustom_safe hWF hm.1 hm.2 h
      | storageAlias _ _ => simp [Stmt.eval] at h; cases h; exact StateEnvStep.refl hWF
      | storageAliasFrom _ _ =>
          simp [Stmt.eval] at h; split at h
          · cases h; exact StateEnvStep.refl hWF
          · cases h; trivial
      | storageAliasFromPath _ _ _ => exact storageAliasFromPath_safe hWF (by simpa [stateEnvSafeCStmtE] using hm) h
      | storageAliasAssignSlot _ _ _ => exact storageAliasSlot_safe hWF h
      | storageAliasAssignSlotOf _ _ _ => exact storageAliasSlotOf_safe hWF (by simpa [stateEnvSafeCStmtE] using hm) h
      | block ss =>
          rw [Stmt.eval] at h; dsimp only at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h; cases h2
          exact popScope_safe (stmtEvalList_stateEnvSafe table k n ctx rt.pushScope ss r1 hWF (by simpa [stateEnvSafeCStmtE] using hm) h1)
      | unchecked b =>
          rw [Stmt.eval] at h; dsimp only at h
          exact stmtEval_stateEnvSafe table k n { ctx with checked := false } rt b r hWF (by simpa [stateEnvSafeCStmtE] using hm) h
      | ifElse _ _ _ =>
          simp only [stateEnvSafeCStmtE, Bool.and_eq_true] at hm
          exact ifElse_safe hm.1.1 (stmtEval_stateEnvSafe table k n ctx rt _ r hWF hm.1.2)
            (stmtEval_stateEnvSafe table k n ctx rt _ r hWF hm.2) h
      | captureReturn _ _ =>
          exact captureReturn_safe (fun r1 h1 => stmtEval_stateEnvSafe table k n ctx rt _ r1 hWF (by simpa [stateEnvSafeCStmtE] using hm) h1) h
      | internalCall _ fn _ =>
          simp only [stateEnvSafeCStmtE, Bool.and_eq_true] at hm
          cases hlu : table.lookup? fn with
          | none => simp only [hlu] at hm; cases hm.2
          | some G =>
              simp only [hlu] at hm
              exact internalCall_safe hWF hm.1 hlu (fun rt0 r1 hw0 hb0 => stmtEval_stateEnvSafe table k n { ctx with checked := true } rt0 G.body r1 hw0 hm.2 hb0) h
      | _ => simp [stateEnvSafeCStmtE] at hm

private theorem stmtEvalList_stateEnvSafe (table : FunctionTable) :
    ∀ (k n : Nat) (ctx : Context) (rt : Runtime) (cs : List CStmt) (r : Result),
      StorageMap.WF rt.state.storage →
      stateEnvSafeCStmtsE table k cs = true →
      Stmt.evalList n table ctx rt cs = pure r → ResStateEnvSafe rt.state r
  | _, _, _, rt, [], r, hWF, _, h => by simp [Stmt.evalList] at h; cases h; exact StateEnvStep.refl hWF
  | k, n, ctx, rt, c :: cs, r, hWF, hm, h => by
      simp only [stateEnvSafeCStmtsE, Bool.and_eq_true] at hm
      rw [Stmt.evalList] at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h
      have hs1 := stmtEval_stateEnvSafe table k n ctx rt c r1 hWF hm.1 h1
      cases r1 with
      | normal rt1 =>
          have hs2 := stmtEvalList_stateEnvSafe table k n ctx rt1 cs r hs1.1 hm.2 h2
          cases r with
          | reverted _ _ | selfdestructed _ => trivial
          | normal _ | returned _ _ | broke _ | continued _ => exact hs1.trans hs2
      | _ => cases h2; exact hs1
end

/-! ## Public theorems and `MutSafeRulesE` wrappers -/

theorem stmtEvals_stateEnvSafeE {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {cs : CStmt} (hWF : StorageMap.WF rt.state.storage)
    (hm : stateEnvSafeCStmtE table 24 cs = true)
    (he : StmtEvals table ctx rt cs (.normal rt')) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_stateEnvSafe table 24 n ctx rt cs (.normal rt') hWF hm hn

theorem stmtListEvals_stateEnvSafeE {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {cs : List CStmt} (hWF : StorageMap.WF rt.state.storage)
    (hm : stateEnvSafeCStmtsE table 24 cs = true)
    (he : StmtListEvals table ctx rt cs (.normal rt')) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEvalList_stateEnvSafe table 24 n ctx rt cs (.normal rt') hWF hm hn

theorem stmtEvals_stateEnvSafeE_ret {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {vs : List Value} {cs : CStmt} (hWF : StorageMap.WF rt.state.storage)
    (hm : stateEnvSafeCStmtE table 24 cs = true)
    (he : StmtEvals table ctx rt cs (.returned rt' vs)) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_stateEnvSafe table 24 n ctx rt cs (.returned rt' vs) hWF hm hn

theorem stmtListEvals_stateEnvSafeE_ret {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {vs : List Value} {cs : List CStmt} (hWF : StorageMap.WF rt.state.storage)
    (hm : stateEnvSafeCStmtsE table 24 cs = true)
    (he : StmtListEvals table ctx rt cs (.returned rt' vs)) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEvalList_stateEnvSafe table 24 n ctx rt cs (.returned rt' vs) hWF hm hn

/-- Lift any `StmtOK` whose model is `mutSafeMStmts` and SolidCore is `stateEnvSafeCStmtE`. -/
theorem stmtOK_to_mutOKAE {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hc : stateEnvSafeCStmtE X.table 24 cs = true) :
    StmtOKA X A gas ans true cap cap S S' ft rv md ms cs :=
  stmtOK_to_mutOKA h hm (fun _ _ hWF he => stmtEvals_stateEnvSafeE hWF hc he)
    (fun _ _ _ hWF he => stmtEvals_stateEnvSafeE_ret hWF hc he)

/-- List version of `stmtOK_to_mutOKAE`. -/
theorem stmtListOK_to_mutOKAE {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' ft rv md ms cs) (hm : mutSafeMStmts X.fields ms = true)
    (hc : stateEnvSafeCStmtsE X.table 24 cs = true) :
    StmtListOKA X A gas ans true cap cap S S' ft rv md ms cs :=
  stmtListOK_to_mutOKA h hm (fun _ _ hWF he => stmtListEvals_stateEnvSafeE hWF hc he)
    (fun _ _ _ hWF he => stmtListEvals_stateEnvSafeE_ret hWF hc he)

end VeritySolidCore.Direct.Bytes
