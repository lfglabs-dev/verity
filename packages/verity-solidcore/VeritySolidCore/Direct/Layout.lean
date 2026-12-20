import VeritySolidCore.Checker

/-!
# Struct member offsets with nested structs

SolidCore's layout cursor (`StorageLayout.cursorStep`, mutual with `slotSpan`) is defined by
well-founded recursion and does not reduce in the kernel. The bridge's structural cursor
`memberSlot?` covers flat members. `memberSlotN?` extends it to members that are structs
(a nested struct occupies its own whole slots, `slotSpan` of its members): the step and the
walk are mutually structural over the nested inductive, so the kernel reduces them, and
`memberSlotN?_sound` proves them equal to SolidCore's cursor.
-/

namespace VeritySolidCore.Direct

open SolidCore.Solidity.Source
open VeritySolidCore.Bridge (flatStep flatStep_sound)

mutual
/-- One cursor step over a member: flat members as `flatStep`, a nested struct by its span. -/
def stepN (c : StorageLayoutCursor) : StorageLayout → Option (Nat × StorageLayoutCursor)
  | .struct ls => (walkN { slot := 0, offset := 0 } ls).map fun e =>
      (c.align.slot, { slot := c.align.slot + e.finishSlot, offset := 0 })
  | .scalar t => flatStep c (.scalar t)
  | .packedScalar o b s t => flatStep c (.packedScalar o b s t)
  | .bytes => flatStep c .bytes
  | .string => flatStep c .string
  | .mapping k v => flatStep c (.mapping k v)
  | .dynamicArray v => flatStep c (.dynamicArray v)
  | .fixedArray n (.scalar _) => some (c.align.slot, { slot := c.align.slot + n, offset := 0 })
  | .fixedArray _ _ => none
/-- The cursor after a member list. -/
def walkN (c : StorageLayoutCursor) : List StorageLayout → Option StorageLayoutCursor
  | [] => some c
  | l :: ls => match stepN c l with
    | some (_, c') => walkN c' ls
    | none => none
end

mutual
theorem stepN_sound : ∀ {c : StorageLayoutCursor} (l : StorageLayout)
    {r : Nat × StorageLayoutCursor}, stepN c l = some r → StorageLayout.cursorStep c l = r
  | c, .struct ls, r, h => by
      cases hw : walkN { slot := 0, offset := 0 } ls with
      | none => simp [stepN, hw] at h
      | some e =>
          simp only [stepN, hw, Option.map_some, Option.some.injEq] at h
          subst h
          simp only [StorageLayout.cursorStep, StorageLayouts.slotSpan, walkN_sound ls hw]
  | _, .scalar _, _, h | _, .packedScalar .., _, h | _, .bytes, _, h | _, .string, _, h
  | _, .mapping .., _, h | _, .dynamicArray _, _, h => flatStep_sound h
  | c, .fixedArray n (.scalar t), r, h => by
      simp only [stepN, Option.some.injEq] at h
      subst h
      simp [StorageLayout.cursorStep, StorageLayout.slotSpan]
  | _, .fixedArray _ (.struct _), _, h | _, .fixedArray _ (.packedScalar ..), _, h
  | _, .fixedArray _ .bytes, _, h | _, .fixedArray _ .string, _, h
  | _, .fixedArray _ (.mapping ..), _, h | _, .fixedArray _ (.dynamicArray _), _, h
  | _, .fixedArray _ (.fixedArray ..), _, h => by simp [stepN] at h
theorem walkN_sound : ∀ {c : StorageLayoutCursor} (ls : List StorageLayout)
    {e : StorageLayoutCursor}, walkN c ls = some e → StorageLayouts.cursorAfter c ls = e
  | c, [], e, h => by
      simp only [walkN, Option.some.injEq] at h; subst h; rw [StorageLayouts.cursorAfter]
  | c, l :: ls, e, h => by
      cases hs : stepN c l with
      | none => simp [walkN, hs] at h
      | some r =>
          simp only [walkN, hs] at h
          rw [StorageLayouts.cursorAfter, stepN_sound l hs]
          exact walkN_sound ls h
end

/-- The slot offset and layout of member `target` (nested structs allowed). -/
def memberSlotN? : Nat → StorageLayoutCursor → List StorageLayout →
    Option (Nat × StorageLayout)
  | _, _, [] => none
  | target, cursor, l :: rest =>
      match stepN cursor l with
      | some (off, next) =>
          if target == 0 then some (off, l) else memberSlotN? (target - 1) next rest
      | none => none

theorem memberSlotN?_sound : ∀ {target : Nat} {cursor : StorageLayoutCursor}
    {ls : List StorageLayout} {r : Nat × StorageLayout},
    memberSlotN? target cursor ls = some r →
      StorageLayouts.fieldOffsetAndLayoutFrom? target cursor ls = some r
  | _, _, [], _, h => by simp [memberSlotN?] at h
  | target, cursor, l :: rest, r, h => by
      simp only [memberSlotN?] at h
      split at h
      · rename_i off next hstep
        rw [StorageLayouts.fieldOffsetAndLayoutFrom?, stepN_sound l hstep]
        by_cases ht : target = 0
        · simp_all
        · simp only [ht, beq_iff_eq, ↓reduceIte] at h ⊢
          exact memberSlotN?_sound h
      · cases h

end VeritySolidCore.Direct
