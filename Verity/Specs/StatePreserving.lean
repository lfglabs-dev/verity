module

public import Verity.Specs.Common
public import Verity.Specs.StatePreservingTactic
public import Verity.Stdlib.Math

/-!
# State-preserving contract computations

`StatePreserving c` says that every successful step of `c` ends in a state that
`viewPreservesState` relates to its start. It is closed under `bind`, `if` and `List.foldlM`
(the loops `forEach` lowers to, `Contracts.loopList`), and holds for
reads, `pure`, and the revert helpers (`require`, `requireWith`, `revertWith`,
`requireSomeUint`, the checked-arithmetic `*Panic` operations). A revert needs no case:
`Contract.run` rolls every revert back to the pre-state.

The `_view_frame` theorem `verity_contract` generates for a parameterless `view` function
proves `StatePreserving` of the body with `state_preserving`, one closure step per
constructor, instead of unfolding the body and case-splitting on every revert.
`state_preserving` (`Verity.Specs.StatePreservingTactic`) is extensible: a module adds a `macro_rules` alternative for its own
primitives (`Contracts.Common` does so for custom errors, `loopList` and the memory writers
`mstore`, `calldatacopy` and `returndatacopy`, which change only memory).
-/

public section

namespace Verity.Specs

open Verity

theorem viewPreservesState_trans {s₁ s₂ s₃ : ContractState}
    (h₁₂ : viewPreservesState s₁ s₂) (h₂₃ : viewPreservesState s₂ s₃) :
    viewPreservesState s₁ s₃ := by
  rcases h₁₂ with ⟨⟨a1, a2, a3, a4, a5, a6⟩, c₁, e₁, k₁⟩
  rcases h₂₃ with ⟨⟨b1, b2, b3, b4, b5, b6⟩, c₂, e₂, k₂⟩
  exact ⟨⟨Eq.trans b1 a1, Eq.trans b2 a2, Eq.trans b3 a3, Eq.trans b4 a4, Eq.trans b5 a5,
      Eq.trans b6 a6⟩, sameContext_trans c₁ c₂, Eq.trans e₂ e₁, Eq.trans k₂ k₁⟩

/-- Every successful step of `c` preserves storage, context, events and known addresses. -/
def StatePreserving {α : Type} (c : Contract α) : Prop :=
  ∀ s a s', c s = ContractResult.success a s' → viewPreservesState s s'

/-- A state-preserving computation preserves state when run: a revert rolls back to `s`. -/
theorem viewPreservesState_run_snd_of_statePreserving {α : Type} {c : Contract α}
    (h : StatePreserving c) (s : ContractState) : viewPreservesState s (c.run s).snd := by
  unfold Contract.run
  cases hc : c s with
  | success a s' => exact h s a s' hc
  | revert _ _ => exact viewPreservesState_rfl s

namespace StatePreserving

/-- A computation whose successes all end in their start state. -/
theorem of_success_eq {α : Type} {c : Contract α}
    (h : ∀ s a s', c s = ContractResult.success a s' → s' = s) : StatePreserving c := by
  intro s a s' hc
  rw [h s a s' hc]
  exact viewPreservesState_rfl s

/-- A read: it always succeeds in its start state. -/
theorem of_read {α : Type} {c : Contract α} (h : ∀ s, ∃ a, c s = ContractResult.success a s) :
    StatePreserving c := by
  refine of_success_eq fun s a s' hc => ?_
  obtain ⟨b, hb⟩ := h s
  rw [hb] at hc
  injection hc with _ hs
  exact hs.symm

theorem pure {α : Type} (a : α) : StatePreserving (Verity.pure a) :=
  of_read fun _ => ⟨a, rfl⟩

theorem bind {α β : Type} {ma : Contract α} {f : α → Contract β}
    (hm : StatePreserving ma) (hf : ∀ a, StatePreserving (f a)) :
    StatePreserving (Verity.bind ma f) := by
  intro s b s'' h
  simp only [Verity.bind] at h
  cases hma : ma s with
  | success a s' =>
    rw [hma] at h
    exact viewPreservesState_trans (hm s a s' hma) (hf a s' b s'' h)
  | revert _ _ =>
    rw [hma] at h
    cases h

theorem ite {α : Type} {p : Prop} [Decidable p] {t e : Contract α}
    (ht : StatePreserving t) (he : StatePreserving e) :
    StatePreserving (if p then t else e) := by
  split
  · exact ht
  · exact he

theorem requireWith (condition : Bool) (payload : Verity.Core.RevertPayload) :
    StatePreserving (Verity.requireWith condition payload) := by
  refine of_success_eq fun s a s' h => ?_
  unfold Verity.requireWith at h
  split at h
  · injection h with _ hs
    exact hs.symm
  · cases h

theorem require (condition : Bool) (message : String) :
    StatePreserving (Verity.require condition message) := by
  refine of_success_eq fun s a s' h => ?_
  unfold Verity.require at h
  split at h
  · injection h with _ hs
    exact hs.symm
  · cases h

theorem revertWith {α : Type} (payload : Verity.Core.RevertPayload) :
    StatePreserving (Verity.revertWith (α := α) payload) := by
  intro s a s' h
  cases h

theorem requireSomeUint (opt : Option Uint256) (message : Verity.Core.RevertPayload) :
    StatePreserving (Verity.Stdlib.Math.requireSomeUint opt message) := by
  cases opt with
  | none => exact bind (requireWith false message) fun _ => pure 0
  | some value => exact pure value

theorem requireSomeInt (opt : Option Int256) (message : Verity.Core.RevertPayload) :
    StatePreserving (Verity.Stdlib.Math.requireSomeInt opt message) := by
  cases opt with
  | none => exact bind (requireWith false message) fun _ => pure 0
  | some value => exact pure value

/-- A left fold whose every step preserves state: the loops `forEach` lowers to. -/
theorem foldlM {σ ι : Type} {f : σ → ι → Contract σ} (hf : ∀ acc i, StatePreserving (f acc i)) :
    ∀ (l : List ι) (init : σ), StatePreserving (List.foldlM (m := Contract) f init l)
  | [], init => pure init
  | i :: l, init => bind (hf init i) fun acc => foldlM hf l acc

end StatePreserving

end Verity.Specs

end
