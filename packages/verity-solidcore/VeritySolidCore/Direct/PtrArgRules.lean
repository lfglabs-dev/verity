import VeritySolidCore.Direct.PtrRules

/-!
# Direct rules for pointers to struct members

`T storage x = h[k];` with `h` a linked pointer to a struct and `k` a member index: SolidCore
declares a new pointer `off` words after `h` (the member's word offset in the layout), with
the member's layout. The model has no statement for it (it inlines the slot arithmetic into the
later reads), so the new pointer is linked through `h`'s link: the same constant plus `off`,
or the same model binding at word offset `slot + off`. Such a pointer is typically passed to
an internal library function (`EnumerableSet.contains(s.set, v)`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- The link of the member pointer: `p`'s link moved by `off` words. -/
def PtrLink.member (p : PtrLink) (x : String) (off : Nat) (lay : StorageLayout) : PtrLink :=
  ⟨x, p.slot + off, lay, p.src⟩

theorem slotAt_member {p : PtrLink} {d : DenoteState} (x : String) {off : Nat}
    (lay : StorageLayout) (hlt : p.slotAt d < 2 ^ 256) (hoff : p.slot + off < 2 ^ 256) :
    (p.slotAt d + off) % 2 ^ 256 = (p.member x off lay).slotAt d := by
  unfold PtrLink.slotAt PtrLink.member at *
  cases hs : p.src with
  | none => simp only [hs] at hlt ⊢; exact Nat.mod_eq_of_lt hoff
  | some m =>
      simp only [hs] at hlt ⊢
      by_cases h0 : p.slot = 0
      · simp only [h0, ↓reduceIte, Nat.zero_add] at hlt ⊢
        by_cases ho : off = 0
        · simpa [ho] using hlt
        · simp [ho]
      · have h1 : p.slot + off ≠ 0 := by omega
        simp only [h0, h1, ↓reduceIte, Nat.mod_add_mod, Nat.add_assoc]

/-- **`T storage x = h[k];`**, `h` a linked pointer to a struct, `k` a member at word offset
    `off`: `x` is the member pointer; no model statement. `x` may shadow an outer local (an
    argument temporary of an earlier call), whose links are dropped. -/
theorem stmtOK_aliasMember {md : Mode} {x : String} {p : PtrLink} {ls : List StorageLayout}
    {ord off : Nat} {lay : StorageLayout} (hp : p ∈ S.ptrs) (hl : p.layout = .struct ls)
    (hord : ord < 2 ^ 256) (hf : StorageLayouts.fieldOffsetAndLayout? ord 0 ls = some (off, lay))
    (hoff : p.slot + off < 2 ^ 256) :
    StmtOK X S ((S.dropC x).addPtr (p.member x off lay)) true false md []
      (.storageAliasFromPath x p.c [.word ord]) := by
  intro d0 d rt hR
  have hb := hR.ptr_base hp
  have hlt := (hR.ptrs p hp).2
  have hw := exprEvals_word X.ctx rt ord
  rw [normWord_of_lt hord] at hw
  have hres : State.resolveStoragePathSlot rt.state (p.slotAt d) p.layout [Value.word ord] =
      .ok ((p.member x off lay).slotAt d, lay) := by
    rw [hl, resolveStoragePathSlot_struct _ hord hf, ← slotAt_member x lay hlt hoff]
    simp only [normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Nat.mod_eq_of_lt hlt]
  refine ⟨_, stmtEvals_aliasFromPath hb (exprListEvals_cons hw (exprListEvals_nil _ _)) hres, ?_⟩
  rw [execStmtList_nil, declsOf_storageAliasFromPath]
  refine ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addPtr
    (lookup_declareLocal _ _ _) ?_,
    shape_declareLocal _ hR.frames⟩
  rw [← slotAt_member x lay hlt hoff]
  exact Nat.mod_lt _ (by decide)

end VeritySolidCore.Direct
