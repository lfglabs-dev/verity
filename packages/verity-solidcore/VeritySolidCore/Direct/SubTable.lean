import VeritySolidCore.Direct.CertExpr

/-!
# Small function tables

The checker looks callees up by name. In SolidCore's function table of a large contract one
lookup compares the name with every earlier entry, and the kernel compares strings byte by
byte through their UTF-8 encoding. A certificate can instead be checked against a small table
holding only the callees it reaches (`DStatic.sub`), provided every entry is the one the full
table finds under its name (`SubTable`). `subOf T is` takes the entries at indices `is`;
`LookupAtB T i` (one scan of `T`, decided once per callee and reusable by every entry point)
says the entry at `i` is the first with its name.
-/

namespace VeritySolidCore.Direct

open SolidCore.Solidity.Source

theorem subTable_of_lookups {t T : FunctionTable}
    (h : ∀ G ∈ t, T.lookup? G.name = some G) : SubTable t T := by
  intro g G hg
  have hmem := List.mem_of_find?_eq_some hg
  have hn := List.find?_some hg
  simp only [beq_iff_eq] at hn
  exact hn ▸ h G hmem

/-- The entries of `T` at the indices `is`. -/
def subOf (T : FunctionTable) (is : List Nat) : FunctionTable := is.filterMap (T[·]?)

/-- The entry at `i` is the first one with its name. -/
def LookupAtB (T : FunctionTable) (i : Nat) : Bool :=
  match T[i]? with
  | some G => T.findIdx (·.name == G.name) == i
  | none => false

theorem find?_of_findIdx {α : Type} {p : α → Bool} :
    ∀ {l : List α} {i : Nat} {a : α}, l[i]? = some a → l.findIdx p = i → p a = true →
      l.find? p = some a
  | [], _, _, h, _, _ => by simp at h
  | b :: l, 0, a, h, _, hp => by simp at h; subst h; simp [hp]
  | b :: l, i + 1, a, h, hi, hp => by
      simp only [List.findIdx_cons] at hi
      by_cases hb : p b
      · simp [hb] at hi
      · simp only [hb, cond_false, Nat.add_right_cancel_iff] at hi
        simp only [List.getElem?_cons_succ] at h
        simp [hb, find?_of_findIdx h hi hp]

theorem lookup_of_lookupAtB {T : FunctionTable} {i : Nat} (h : LookupAtB T i = true) :
    ∀ G, T[i]? = some G → T.lookup? G.name = some G := by
  intro G hG
  unfold LookupAtB at h
  rw [hG] at h
  simp only [beq_iff_eq] at h
  exact find?_of_findIdx hG h (by simp)

/-- A small table of entries each found at its own index. -/
theorem subTable_subOf {T : FunctionTable} {is : List Nat}
    (h : ∀ i ∈ is, LookupAtB T i = true) : SubTable (subOf T is) T := by
  apply subTable_of_lookups
  intro G hG
  obtain ⟨i, hi, hGi⟩ := List.mem_filterMap.mp hG
  exact lookup_of_lookupAtB (h i hi) G hGi

end VeritySolidCore.Direct
