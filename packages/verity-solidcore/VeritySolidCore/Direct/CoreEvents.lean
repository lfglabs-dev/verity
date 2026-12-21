import VeritySolidCore.Core.StmtSteps

/-!
# SolidCore's `emit`, for arguments that evaluate without effect

SolidCore evaluates an event's indexed arguments in reverse source order, then the
non-indexed ones in source order (solc's legacy schedule), and restores the positional order
before encoding. When every argument evaluates without changing the runtime (the direct
checker's event rule requires it: at most one effectful argument, here none), the schedule
is unobservable: `stmtEvals_emitEvent` gives the positional words to `Runtime.emitEvent`.
-/

namespace VeritySolidCore.Direct

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- The argument schedule of SolidCore's `emit` (indexed in reverse, then the rest). -/
def emitSched (n : Nat) (flags : List Bool) : List Nat :=
  List.map Prod.fst
    ((List.filter (fun p => p.2) ((List.range n).zip flags)).reverse ++
      List.filter (fun p => !p.2) ((List.range n).zip flags))

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ i : Nat,
      (l₁[i]? = none ∧ l₂[i]? = none) ∨ ∃ a b, l₁[i]? = some a ∧ l₂[i]? = some b ∧ R a b
  | [], [], .nil, _ => Or.inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, .cons h _, 0 => Or.inr ⟨_, _, rfl, rfl, h⟩
  | _ :: _, _ :: _, .cons _ t, i + 1 => by simpa using forall₂_getElem? t i

/-- Arguments that evaluate to words without effect, evaluated in any selection order. -/
theorem exprListEvals_select {ctx : Context} {rt : Runtime} {es : List Expr} {ws : List Nat}
    (h : List.Forall₂ (fun e w => ExprEvals ctx rt e (Value.word w) rt) es ws) :
    ∀ idx : List Nat, ExprListEvals ctx rt (idx.filterMap fun i => es[i]?)
      (idx.filterMap fun i => ws[i]?.map Value.word) rt
  | [] => exprListEvals_nil _ _
  | i :: idx => by
      rcases forall₂_getElem? h i with ⟨h1, h2⟩ | ⟨e, w, h1, h2, he⟩
      · simp only [List.filterMap_cons, h1, h2, Option.map_none]
        exact exprListEvals_select h idx
      · simp only [List.filterMap_cons, h1, h2, Option.map_some]
        exact exprListEvals_cons he (exprListEvals_select h idx)

theorem mem_emitSched {n : Nat} {flags : List Bool} (hl : flags.length = n) (i : Nat) :
    i ∈ emitSched n flags ↔ i < n := by
  unfold emitSched
  constructor
  · intro hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_range.mp (List.of_mem_zip (List.mem_filter.mp
        (List.mem_reverse.mp hp)).1).1
    · exact List.mem_range.mp (List.of_mem_zip (List.mem_filter.mp hp).1).1
  · intro hi
    have hz : (i, flags[i]'(by omega)) ∈ (List.range n).zip flags := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hl, hi], by simp⟩
    refine List.mem_map.mpr ⟨(i, flags[i]'(by omega)), ?_, rfl⟩
    cases hf : flags[i]'(by omega)
    · rw [hf] at hz; exact List.mem_append_right _ (List.mem_filter.mpr ⟨hz, rfl⟩)
    · rw [hf] at hz
      exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_filter.mpr ⟨hz, rfl⟩))

theorem zip_select {α : Type} {vs : List α} :
    ∀ {idx : List Nat}, (∀ i ∈ idx, i < vs.length) →
      idx.zip (idx.filterMap fun i => vs[i]?) = idx.filterMap fun i => vs[i]?.map (i, ·)
  | [], _ => rfl
  | i :: idx, h => by
      have hi : i < vs.length := h i (List.mem_cons_self ..)
      rw [List.filterMap_cons, List.filterMap_cons, List.getElem?_eq_getElem hi]
      simp only [Option.map_some, List.zip_cons_cons]
      rw [zip_select (fun j hj => h j (List.mem_cons_of_mem _ hj))]

theorem find_select {α : Type} {vs : List α} {i : Nat} (hi : i < vs.length) :
    ∀ {idx : List Nat}, (∀ j ∈ idx, j < vs.length) → i ∈ idx →
      (List.find? (fun p => p.1 == i) (idx.filterMap fun j => vs[j]?.map (j, ·))) =
        some (i, vs[i])
  | j :: idx, h, hm => by
      have hj : j < vs.length := h j (List.mem_cons_self ..)
      rw [List.filterMap_cons, List.getElem?_eq_getElem hj]
      simp only [Option.map_some]
      by_cases hji : j = i
      · subst hji; simp
      · have hm' : i ∈ idx := (List.mem_cons.mp hm).resolve_left (Ne.symm hji)
        rw [List.find?_cons_of_neg (by simpa using hji)]
        exact find_select hi (fun k hk => h k (List.mem_cons_of_mem _ hk)) hm'

theorem filterMap_range'_getElem {α : Type} (vs : List α) :
    ∀ m k, k + m = vs.length → (List.range' k m).filterMap (fun i => vs[i]?) = vs.drop k
  | 0, k, h => by simp [List.range', show vs.length ≤ k by omega]
  | m + 1, k, h => by
      rw [List.range'_succ, List.filterMap_cons, List.getElem?_eq_getElem (by omega)]
      simp only [Nat.add_one]
      rw [filterMap_range'_getElem vs m (k + 1) (by omega)]
      exact (List.drop_eq_getElem_cons (by omega)).symm

theorem filterMap_range_getElem {α : Type} (vs : List α) :
    (List.range vs.length).filterMap (fun i => vs[i]?) = vs := by
  rw [List.range_eq_range', filterMap_range'_getElem vs _ 0 (by omega), List.drop_zero]

/-- Restoring the positional order after the schedule. -/
theorem emit_restore {α : Type} (vs : List α) (flags : List Bool) (hl : flags.length = vs.length) :
    (List.range vs.length).filterMap (fun x => Option.map Prod.snd (List.find? (fun p => p.1 == x)
      ((emitSched vs.length flags).zip ((emitSched vs.length flags).filterMap fun i => vs[i]?)))) =
      vs := by
  have hlt : ∀ i ∈ emitSched vs.length flags, i < vs.length := fun i hi =>
    (mem_emitSched hl i).mp hi
  rw [zip_select hlt]
  conv => rhs; rw [← filterMap_range_getElem vs]
  apply List.filterMap_congr rfl
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [find_select hi' hlt ((mem_emitSched hl i).mpr hi'), List.getElem?_eq_getElem hi']
  rfl

theorem caught_pure {α : Type} (a : α) : SolI.caught (pure a : SolI α) = pure (.ok a) := rfl

/-- **`emit E(args)`** with arguments that evaluate to words without effect. -/
theorem stmtEvals_emitEvent {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {name : String} {es : List Expr} {ws : List Nat} {decl : EventDecl}
    (hdecl : ctx.eventDecl? name = some decl) (hlen : decl.fields.length = es.length)
    (h : List.Forall₂ (fun e w => ExprEvals ctx rt e (Value.word w) rt) es ws)
    (hemit : rt.emitEvent ctx name (ws.map Value.word) = .ok rt') :
    StmtEvals table ctx rt (.emitEvent name es) (.normal rt') := by
  have hl : es.length = ws.length := h.length_eq
  have hsel := (exprListEvals_select h (emitSched es.length (decl.fields.map (·.indexed)))).evalList
  have hr := emit_restore (ws.map Value.word) (decl.fields.map (·.indexed)) (by simp [hlen, hl])
  simp only [List.length_map, List.getElem?_map] at hr
  rw [← hl] at hr
  unfold emitSched at hsel hr
  refine ⟨1, ?_⟩
  rw [Stmt.eval]
  simp only [hdecl, hlen, beq_self_eq_true, if_true, hsel, caught_pure]
  simp only [solidcore_simps, hr, materializeForValueUseList_words, hemit]

end VeritySolidCore.Direct
