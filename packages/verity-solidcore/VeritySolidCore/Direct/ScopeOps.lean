import VeritySolidCore.Direct.CallRules

/-!
# Scope operations for the checker

The checker computes the scope after each statement. After a block it forgets the links on
the names the block declared (`filterC`); after an `if` whose branches both fall through it
keeps the links both branches keep (`meet`, with a Bool equality on storage layouts, sound by
`layEq_sound`). A judgment may always forget links (`StmtOK.weaken`), and one that never falls
through holds for any scope after it (`StmtOK.rescope`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source

variable {X : DCtx} {S : DScope}

/-! ## Equality of layouts -/

def tyEqW : Ty → Ty → Bool
  | .bool, .bool | .address, .address | .uint256, .uint256 | .int256, .int256 => true
  | .bytesCalldata, .bytesCalldata => true
  | .fixedBytes n, .fixedBytes m => n == m
  | .enumStorage n, .enumStorage m => n == m
  | _, _ => false

theorem tyEqW_sound : ∀ {a b : Ty}, tyEqW a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> simp_all [tyEqW]

mutual
def layEq : StorageLayout → StorageLayout → Bool
  | .scalar a, .scalar b => tyEqW a b
  | .packedScalar o n s a, .packedScalar o' n' s' b => o == o' && n == n' && s == s' && tyEqW a b
  | .struct ls, .struct ls' => laysEq ls ls'
  | .fixedArray n a, .fixedArray m b => n == m && layEq a b
  | .dynamicArray a, .dynamicArray b => layEq a b
  | .bytes, .bytes | .string, .string => true
  | .mapping k a, .mapping k' b => tyEqW k k' && layEq a b
  | _, _ => false
def laysEq : List StorageLayout → List StorageLayout → Bool
  | [], [] => true
  | a :: as, b :: bs => layEq a b && laysEq as bs
  | _, _ => false
end

mutual
theorem layEq_sound : ∀ {a b : StorageLayout}, layEq a b = true → a = b
  | .scalar a, b, h => by cases b <;> simp [layEq] at h; rw [tyEqW_sound h]
  | .packedScalar o n s a, b, h => by
      cases b <;> simp only [layEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [tyEqW_sound h]
  | .struct ls, b, h => by
      cases b <;> simp only [layEq, reduceCtorEq] at h; rw [laysEq_sound h]
  | .fixedArray n a, b, h => by
      cases b <;> simp only [layEq, Bool.and_eq_true, beq_iff_eq, reduceCtorEq] at h
      obtain ⟨rfl, h⟩ := h; rw [layEq_sound h]
  | .dynamicArray a, b, h => by cases b <;> simp only [layEq, reduceCtorEq] at h; rw [layEq_sound h]
  | .bytes, b, h | .string, b, h => by cases b <;> simp_all [layEq]
  | .mapping k a, b, h => by
      cases b <;> simp only [layEq, Bool.and_eq_true, reduceCtorEq] at h
      rw [tyEqW_sound h.1, layEq_sound h.2]
theorem laysEq_sound : ∀ {a b : List StorageLayout}, laysEq a b = true → a = b
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [laysEq, Bool.and_eq_true] at h; rw [layEq_sound h.1, laysEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [laysEq] at h
end

def ptrEq (p q : PtrLink) : Bool :=
  p.c == q.c && p.slot == q.slot && layEq p.layout q.layout && p.src == q.src

theorem ptrEq_sound {p q : PtrLink} (h : ptrEq p q = true) : p = q := by
  obtain ⟨c, s, l, sr⟩ := p
  obtain ⟨c', s', l', sr'⟩ := q
  simp only [ptrEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, h⟩, rfl⟩ := h
  rw [layEq_sound h]

/-! ## Forgetting links -/

/-- Forget the links on the names `D`. -/
def DScope.filterC (S : DScope) (D : List String) : DScope :=
  { locals := S.locals.filter (fun l => !D.contains l.c),
    ptrs := S.ptrs.filter (fun p => !D.contains p.c), consts := S.consts,
    envs := S.envs.filter (fun e => !D.contains e.1), refs := S.refs.filter (!D.contains ·),
    fb := S.fb.filter (fun x => !D.contains x.1), fmp := S.fmp, smallArr := S.smallArr }

theorem DScope.filterC_le (S : DScope) (D : List String) : (S.filterC D).Le S :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1, fun _ h => h,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => h, fun _ h => h⟩

theorem DScope.filterC_fresh (S : DScope) (D : List String) :
    ∀ c ∈ (S.filterC D).cnames, c ∉ D := by
  intro c hc hD
  have hc' : D.contains c = true := List.contains_iff_mem.mpr hD
  simp only [DScope.cnames, DScope.filterC, List.mem_append, List.mem_map, List.mem_filter,
    Bool.not_eq_true'] at hc
  rcases hc with (⟨l, ⟨_, hl⟩, rfl⟩ | ⟨p, ⟨_, hp⟩, rfl⟩) | ⟨e, ⟨_, he⟩, rfl⟩ | ⟨_, hr⟩ |
      ⟨x, ⟨_, hx⟩, rfl⟩
  · rw [hc'] at hl; cases hl
  · rw [hc'] at hp; cases hp
  · rw [hc'] at he; cases he
  · rw [hc'] at hr; cases hr
  · rw [hc'] at hx; cases hx

/-- The links two scopes share. -/
def DScope.meet (S1 S2 : DScope) : DScope :=
  { locals := S1.locals.filter (S2.locals.contains ·),
    ptrs := S1.ptrs.filter (fun p => S2.ptrs.any (ptrEq p)),
    consts := S1.consts.filter (S2.consts.contains ·),
    envs := S1.envs.filter (S2.envs.contains ·), refs := S1.refs.filter (S2.refs.contains ·),
    fb := S1.fb.filter (S2.fb.contains ·),
    fmp := if S1.fmp == S2.fmp then S1.fmp else none,
    smallArr := S1.smallArr.filter (S2.smallArr.contains ·) }

theorem DScope.meet_le_left (S1 S2 : DScope) : (S1.meet S2).Le S1 :=
  ⟨fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => (List.mem_filter.mp h).1, fun _ h => (List.mem_filter.mp h).1,
    fun _ h => by simp only [DScope.meet] at h; split at h <;> simp_all,
    fun _ h => (List.mem_filter.mp h).1⟩

theorem DScope.meet_le_right (S1 S2 : DScope) : (S1.meet S2).Le S2 := by
  refine ⟨fun l h => ?_, fun p h => ?_, fun k h => ?_, fun e h => ?_, fun c h => ?_, fun x h => ?_,
    fun fp h => ?_, fun s h => List.contains_iff_mem.mp (List.mem_filter.mp h).2⟩
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · obtain ⟨q, hq, he⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
    rw [ptrEq_sound he]; exact hq
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
  · simp only [DScope.meet] at h; split at h
    · rename_i heq; rw [beq_iff_eq] at heq; rw [← heq]; exact h
    · cases h

/-! ## Weakening the scope after a statement -/

theorem OutRel.weaken {S1 S2 : DScope} {d0 : DenoteState} {D : List String} {ft rv : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result} (hle : S2.Le S1)
    (h : OutRel X S1 d0 D ft rv md rt o r) : OutRel X S2 d0 D ft rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · exact ⟨h.1, h.2.1.mono hle, h.2.2⟩
  · cases md <;> simp only at h ⊢ <;> try exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, fun s hs => h.2.2.2.2.2.2.2.2 s (hle.smallArr s hs)⟩
    · exact ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
        h.2.2.1.2.2.2.2.1, h.2.2.1.2.2.2.2.2.1, h.2.2.1.2.2.2.2.2.2.1,
        fun s hs => h.2.2.1.2.2.2.2.2.2.2 s (hle.smallArr s hs)⟩, h.2.2.2⟩

theorem StmtOK.weaken {S1 S2 : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S1 ft rv md ms cs) (hle : S2.Le S1) : StmtOK X S S2 ft rv md ms cs :=
  fun d0 d rt hR => (h d0 d rt hR).imp fun _ ⟨he, ho⟩ => ⟨he, ho.weaken hle⟩

theorem StmtOK.rescope {S1 S2 : DScope} {rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S1 false rv md ms cs)
    (hsa : rv = true → ∀ s ∈ S2.smallArr, s ∈ S1.smallArr := by intro _ _ h; exact h) :
    StmtOK X S S2 false rv md ms cs :=
  fun d0 d rt hR => (h d0 d rt hR).imp fun _ ⟨he, ho⟩ =>
    ⟨he, ho.transfer (fun _ _ _ hr => ho.not_normal _ hr) (fun _ h => h) hsa⟩

end VeritySolidCore.Direct
