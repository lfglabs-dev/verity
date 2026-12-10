import VeritySolidCore.Translation

/-!
# A Bool checker for the correspondence relations

`fnCorr? L table m errs fn cfn = true → FnCorr L table m errs fn cfn` (`fnCorr?_sound`):
the per-contract obligation of `DESIGN.md` §6 is discharged by kernel evaluation
(`by decide`) on the two literals instead of by hand-written constructor terms.

The checker computes rather than guesses: the storage layout a path ends at is computed
from the pointer binding and the layout literal (`slotCorr?`), and the ERC-7201 getter
prelude is parsed off the SolidCore body (`parsePrelude?`). Every comparison is on a type
with a lawful equality (`String`, `Nat`, `Fin`, and `decide` on `SolType`, which derives
`DecidableEq`); SolidCore's `Ty`/`StorageLayout`/`Expr`/`Stmt` are only pattern-matched.
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel (ErrorDef PackedBits)
open SolidCore.Solidity.Source (StorageField StorageLayout CastKind StorageReadMode LValue
  FunctionTable)

/-- `cTy? ty = some cty`, decided by matching SolidCore's `Ty`. -/
def tyMatch : Option SolidCore.Solidity.Source.Ty → SolidCore.Solidity.Source.Ty → Bool
  | some .uint256, .uint256 | some .address, .address | some .bool, .bool => true
  | _, _ => false

theorem tyMatch_sound {o : Option SolidCore.Solidity.Source.Ty} {t : SolidCore.Solidity.Source.Ty}
    (h : tyMatch o t = true) : o = some t := by
  unfold tyMatch at h; split at h <;> first | rfl | cases h

/-- Membership of a typed name, decided with `SolType`'s `DecidableEq`. -/
def memVar (vars : List (String × SolType)) (x : String) (ty : SolType) : Bool :=
  vars.any (fun p => p.1 == x && decide (p.2 = ty))

theorem memVar_sound {vars : List (String × SolType)} {x : String} {ty : SolType}
    (h : memVar vars x ty = true) : (x, ty) ∈ vars := by
  unfold memVar at h
  obtain ⟨⟨y, t⟩, hm, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact hm

/-! ## Keys, paths, leaves -/

def keyCorr? (Γ : TyEnv) : SolExpr → CExpr → SolType → Bool
  | .var x ty, .var x', kty => x == x' && decide (ty = kty) && memVar Γ.vars x ty &&
      isWordTy ty
  | _, _, _ => false

theorem keyCorr?_sound {Γ : TyEnv} {e : SolExpr} {ce : CExpr} {ty : SolType}
    (h : keyCorr? Γ e ce ty = true) : KeyCorr Γ e ce ty := by
  unfold keyCorr? at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hm⟩, hw⟩ := h
    exact .var (memVar_sound hm) hw
  · cases h

/-! ### Struct member offsets

SolidCore's layout cursor (`StorageLayout.cursorStep`, mutual with `slotSpan`) is defined by
well-founded recursion and does not reduce under `decide`. The checker walks members with
its own structural cursor for *flat* members (scalars, packed lanes, mappings, dynamic
arrays, byte strings), proved equal to SolidCore's; a nested struct or fixed array before
the member makes the check fail (not yet needed). -/

/-- One cursor step over a flat member. -/
def flatStep (cursor : SolidCore.Solidity.Source.StorageLayoutCursor) :
    StorageLayout → Option (Nat × SolidCore.Solidity.Source.StorageLayoutCursor)
  | .packedScalar offset bytes _ _ =>
      let slot := if offset < cursor.offset then cursor.slot + 1 else cursor.slot
      some (slot, if offset + bytes == SolidCore.Solidity.Source.wordBytes then
        { slot := slot + 1, offset := 0 } else { slot := slot, offset := offset + bytes })
  | .scalar _ | .dynamicArray _ | .bytes | .string | .mapping _ _ =>
      some (cursor.align.slot, { slot := cursor.align.slot + 1, offset := 0 })
  | _ => none

theorem flatStep_sound {cursor : SolidCore.Solidity.Source.StorageLayoutCursor}
    {l : StorageLayout} {r : Nat × SolidCore.Solidity.Source.StorageLayoutCursor}
    (h : flatStep cursor l = some r) : StorageLayout.cursorStep cursor l = r := by
  cases l <;> simp only [flatStep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [StorageLayout.cursorStep]

/-- The slot offset and layout of member `target` (flat members only). -/
def memberSlot? : Nat → SolidCore.Solidity.Source.StorageLayoutCursor → List StorageLayout →
    Option (Nat × StorageLayout)
  | _, _, [] => none
  | target, cursor, l :: rest =>
      match flatStep cursor l with
      | some (off, next) => if target == 0 then some (off, l) else memberSlot? (target - 1) next rest
      | none => none

theorem memberSlot?_sound : ∀ {target : Nat} {cursor : SolidCore.Solidity.Source.StorageLayoutCursor}
    {ls : List StorageLayout} {r : Nat × StorageLayout},
    memberSlot? target cursor ls = some r →
      SolidCore.Solidity.Source.StorageLayouts.fieldOffsetAndLayoutFrom? target cursor ls = some r
  | _, _, [], _, h => by simp [memberSlot?] at h
  | target, cursor, l :: rest, r, h => by
      simp only [memberSlot?] at h
      split at h
      · rename_i off next hstep
        rw [SolidCore.Solidity.Source.StorageLayouts.fieldOffsetAndLayoutFrom?, flatStep_sound hstep]
        by_cases ht : target = 0
        · simp_all
        · simp only [ht, beq_iff_eq, ↓reduceIte] at h ⊢
          exact memberSlot?_sound h
      · cases h

/-- `2^256` as a literal (`Nat.blt` against it reduces by GMP in the kernel). -/
def wordBound : Nat :=
  115792089237316195423570985008687907853269984665640564039457584007913129639936

theorem wordBound_eq : wordBound = 2 ^ 256 := by norm_num [wordBound]

/-- The binding and final layout of a path, if it is a `SlotCorr` path. -/
def slotCorr? (Γ : TyEnv) (p : SolExpr) (cp : CExpr) : Option (PtrBinding × StorageLayout) :=
  match p, cp with
  | .erc7201Root w _, .var h =>
      (Γ.ptrs.find? (fun b => b.cname == h && decide (b.slot = w))).map (fun b => (b, b.layout))
  | .var x (.storagePtr _), .var h =>
      (Γ.ptrs.find? (fun b => b.cname == h && b.sname == some x)).map (fun b => (b, b.layout))
  | .structFieldSlot p off _, .index cp (.word ord) =>
      match slotCorr? Γ p cp with
      | some (b, .struct ls) =>
          if Nat.blt ord wordBound then
            match memberSlot? ord { slot := 0, offset := 0 } ls with
            | some (off', lay) => if off' = off then some (b, lay) else none
            | none => none
          else none
      | _ => none
  | .mapIndex p key kty _, .index cp ckey =>
      match slotCorr? Γ p cp with
      | some (b, .mapping ckty lay) =>
          if keyCorr? Γ key ckey kty && tyMatch (cTy? kty) ckty && Γ.mappings then some (b, lay)
          else none
      | _ => none
  | _, _ => none
termination_by structural p

theorem find?_ptr {ps : List PtrBinding} {q : PtrBinding → Bool} {b : PtrBinding}
    (h : ps.find? q = some b) : b ∈ ps ∧ q b = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

theorem slotCorr?_root_sound {Γ : TyEnv} {w : SWord} {sn h : String} {b : PtrBinding}
    {lay : StorageLayout} (hs : slotCorr? Γ (.erc7201Root w sn) (.var h) = some (b, lay)) :
    SlotCorr Γ (.erc7201Root w sn) (.var h) b lay := by
  simp only [slotCorr?, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨b', hf, rfl, rfl⟩ := hs
  obtain ⟨hm, hq⟩ := find?_ptr hf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact .root hm sn

theorem slotCorr?_rootVar_sound {Γ : TyEnv} {x sn h : String} {b : PtrBinding}
    {lay : StorageLayout} (hs : slotCorr? Γ (.var x (.storagePtr sn)) (.var h) = some (b, lay)) :
    SlotCorr Γ (.var x (.storagePtr sn)) (.var h) b lay := by
  simp only [slotCorr?, Option.map_eq_some_iff, Prod.mk.injEq] at hs
  obtain ⟨b', hf, rfl, rfl⟩ := hs
  obtain ⟨hm, hq⟩ := find?_ptr hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hq
  obtain ⟨rfl, hx⟩ := hq
  exact .rootVar hm hx sn

theorem slotCorr?_field_sound {Γ : TyEnv} {p : SolExpr} {cp : CExpr} {off ord : Nat}
    {ty : SolType} {b : PtrBinding} {lay : StorageLayout}
    (ih : ∀ b lay, slotCorr? Γ p cp = some (b, lay) → SlotCorr Γ p cp b lay)
    (hs : slotCorr? Γ (.structFieldSlot p off ty) (.index cp (.word ord)) = some (b, lay)) :
    SlotCorr Γ (.structFieldSlot p off ty) (.index cp (.word ord)) b lay := by
  simp only [slotCorr?] at hs
  split at hs
  · rename_i b' ls hp
    split at hs
    · rename_i hord
      split at hs
      · rename_i off' lay' hf
        split at hs
        · rename_i hoff
          simp only [Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          subst hoff
          have hord' : ord < 2 ^ 256 := by
            rw [← wordBound_eq]; exact Nat.blt_eq.mp hord
          exact .field (ih b' (.struct ls) hp) hord' (memberSlot?_sound hf)
        · cases hs
      · cases hs
    · cases hs
  · cases hs

theorem slotCorr?_map_sound {Γ : TyEnv} {p key : SolExpr} {cp ckey : CExpr} {kty vty : SolType}
    {b : PtrBinding} {lay : StorageLayout}
    (ih : ∀ b lay, slotCorr? Γ p cp = some (b, lay) → SlotCorr Γ p cp b lay)
    (hs : slotCorr? Γ (.mapIndex p key kty vty) (.index cp ckey) = some (b, lay)) :
    SlotCorr Γ (.mapIndex p key kty vty) (.index cp ckey) b lay := by
  simp only [slotCorr?] at hs
  split at hs
  · rename_i b' ckty lay' hp
    split at hs
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact .map (ih b' (.mapping ckty lay') hp) (keyCorr?_sound hc.1.1) (tyMatch_sound hc.1.2) hc.2
    · cases hs
  · cases hs

/-- Soundness of the path checker. -/
theorem slotCorr?_sound {Γ : TyEnv} :
    ∀ (p : SolExpr) (cp : CExpr) (b : PtrBinding) (lay : StorageLayout),
      slotCorr? Γ p cp = some (b, lay) → SlotCorr Γ p cp b lay
  | .erc7201Root w sn, cp, b, lay, hs => by
      cases cp <;> first | exact slotCorr?_root_sound hs | simp [slotCorr?] at hs
  | .var x ty, cp, b, lay, hs => by
      cases ty <;> cases cp <;> first | exact slotCorr?_rootVar_sound hs | simp [slotCorr?] at hs
  | .structFieldSlot p off ty, cp, b, lay, hs => by
      cases cp with
      | index cb ci =>
          cases ci <;> first
            | exact slotCorr?_field_sound (fun b lay => slotCorr?_sound p cb b lay) hs
            | simp [slotCorr?] at hs
      | _ => simp [slotCorr?] at hs
  | .mapIndex p key kty vty, cp, b, lay, hs => by
      cases cp with
      | index cb ci => exact slotCorr?_map_sound (fun b lay => slotCorr?_sound p cb b lay) hs
      | _ => simp [slotCorr?] at hs
  | .lit _ _, _, _, _, hs | .immutable _ _, _, _, _, hs | .env _, _, _, _, hs
  | .topSlot _ _, _, _, _, hs | .storageRead _ _ _, _, _, _, hs | .unOp _ _ _ _, _, _, _, hs
  | .binOp _ _ _ _ _, _, _, _, hs | .cast _ _ _, _, _, _, hs | .cond _ _ _, _, _, _, hs
  | .internalCall _ _ _, _, _, _, hs | .assumedExpr _ _ _, _, _, _, hs => by
      simp [slotCorr?] at hs

def leafRead? : StorageLayout → Option PackedBits → SolType → Bool
  | .packedScalar offB wB false cty, some pb, ty =>
      tyMatch (cTy? ty) cty && laneFits ty wB && decide (offB + wB ≤ 32) && decide (wB < 32) &&
        pb.offset == 8 * offB && pb.width == 8 * wB
  | .packedScalar 0 32 false .uint256, none, ty => decide (ty = .uintN 256)
  | _, _, _ => false

theorem leafRead?_sound {lay : StorageLayout} {pb : Option PackedBits} {ty : SolType}
    (h : leafRead? lay pb ty = true) : LeafRead lay pb ty := by
  unfold leafRead? at h
  split at h
  · rename_i offB wB cty pb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hm, hw⟩, hfit⟩, hn⟩, ho⟩, hwd⟩ := h
    exact .packed (tyMatch_sound hm) hw hfit hn (by cases pb'; simp_all)
  · simp only [decide_eq_true_eq] at h; subst h; exact .word
  · cases h

/-- The field a top-level `uint256` slot read resolves to, if it is an unpacked scalar. -/
def scalarField? (L : Layout) (n : String) (c : SWord) : Bool :=
  match L.find? (fun f => f.name == n) with
  | some f => f.name == n && f.slot == c.val && f.transient == false && f.packedOffset == 0 &&
      f.packedBytes == 32 &&
      (match f.layout? with | some (.scalar .uint256) => true | _ => false)
  | none => false

theorem scalarField?_sound {L : Layout} {n : String} {c : SWord}
    (h : scalarField? L n c = true) :
    ∃ f : StorageField, f.name = n ∧ FieldFor L f.name f ∧ ScalarU256At f c := by
  unfold scalarField? at h
  split at h
  · rename_i f hf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hn, hs⟩, ht⟩, ho⟩, hw⟩, hl⟩ := h
    refine ⟨f, hn, by unfold FieldFor; rw [hn]; exact hf, ⟨hs, ?_, ht, ho, hw⟩⟩
    revert hl; split <;> first | (intro; assumption) | (intro h; cases h)
  · cases h

/-! ## Atoms and expressions -/

/-- `uintN ⊆ uintM`. -/
def widens : SolType → SolType → Bool
  | .uintN n, .uintN k => decide (0 < n ∧ n ≤ k ∧ k ≤ 256)
  | _, _ => false

/-- Atom checker; `ty` is the SolAST result type. -/
def atomCorr? (L : Layout) (Γ : TyEnv) (e : SolExpr) (ce : CExpr) (ty : SolType) : Bool :=
  match e, ce, ty with
  | .lit w (.uintN 256), .word v, ty => v == w.val && decide (ty = .uintN 256)
  | .var x ty', .var x', ty => x == x' && decide (ty' = ty) && memVar Γ.vars x ty && isWordTy ty
  | .storageRead (.topSlot c (.uintN 256)) none (.uintN 256), .storageRead .ref n [], ty =>
      decide (ty = .uintN 256) && scalarField? L n c
  | e, .castOp .uintCleanup n ce, ty =>
      (n == 256 && decide (ty = .uintN 256) && atomCorr? L Γ e ce ty) ||
        (isWordTy ty && decide (wordBits ty ≤ n) && decide (n ≤ 256) && atomCorr? L Γ e ce ty)
  | .storageRead p pb ty', .index cb ci, ty =>
      (decide (ty' = ty) || widens ty' ty) &&
        match slotCorr? Γ p (.index cb ci) with
        | some (_, lay) => leafRead? lay pb ty'
        | none => false
  | _, _, _ => false
termination_by structural ce

theorem atomCorr?_sound {L : Layout} {Γ : TyEnv} :
    ∀ (e : SolExpr) (ce : CExpr) (ty : SolType), atomCorr? L Γ e ce ty = true →
      AtomCorr L Γ e ce ty := by
  intro e ce ty h
  unfold atomCorr? at h
  split at h
  · rename_i w v
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .lit w
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, hm⟩, hw⟩ := h
    exact .var (memVar_sound hm) hw
  · rename_i c n
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hf⟩ := h
    obtain ⟨f, rfl, hff, hs⟩ := scalarField?_sound hf
    exact .storageTop hff hs
  · rename_i e' n ce'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ha⟩ | ⟨⟨⟨hw, hn⟩, hn'⟩, ha⟩
    · exact .cleanup (atomCorr?_sound _ _ _ ha)
    · exact .cleanupN (atomCorr?_sound _ _ _ ha) hw hn hn'
  · rename_i p pb ty' cb ci
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hty, h⟩ := h
    split at h
    · rename_i b lay hs
      have ha := AtomCorr.pathRead (L := L) (slotCorr?_sound _ _ _ _ hs) (leafRead?_sound h)
      rcases hty with rfl | hw
      · exact ha
      · unfold widens at hw
        split at hw
        · simp only [decide_eq_true_eq] at hw
          exact .widen ha hw.1 hw.2.1 hw.2.2
        · cases hw
    · cases h
  · cases h

def exprCorr? (L : Layout) (Γ : TyEnv) (e : SolExpr) (ce : CExpr) (ty : SolType) : Bool :=
  match e, ce, ty with
  | .binOp .add (.uintN 256) true a b, .binary .add ca cb, ty =>
      decide (ty = .uintN 256) && atomCorr? L Γ a ca (.uintN 256) && atomCorr? L Γ b cb (.uintN 256)
  | .binOp .gt (.uintN 256) _ a b, .binary .gt ca cb, ty =>
      decide (ty = .bool) && atomCorr? L Γ a ca (.uintN 256) && atomCorr? L Γ b cb (.uintN 256)
  | e, .castOp .uintCleanup 256 ce, ty =>
      (decide (ty = .uintN 256) && exprCorr? L Γ e ce ty) ||
        atomCorr? L Γ e (.castOp .uintCleanup 256 ce) ty
  | e, ce, ty => atomCorr? L Γ e ce ty
termination_by structural ce

theorem exprCorr?_sound {L : Layout} {Γ : TyEnv} :
    ∀ (e : SolExpr) (ce : CExpr) (ty : SolType), exprCorr? L Γ e ce ty = true →
      ExprCorr L Γ e ce ty := by
  intro e ce ty h
  unfold exprCorr? at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    exact .add (atomCorr?_sound _ _ _ ha) (atomCorr?_sound _ _ _ hb)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ha⟩, hb⟩ := h
    exact .gt (atomCorr?_sound _ _ _ ha) (atomCorr?_sound _ _ _ hb)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, he⟩ | ha
    · exact .cleanup (exprCorr?_sound _ _ _ he)
    · exact .atom (atomCorr?_sound _ _ _ ha)
  · exact .atom (atomCorr?_sound _ _ _ h)

def atomListCorr? (L : Layout) (Γ : TyEnv) : List SolExpr → List CExpr → Bool
  | [], [] => true
  | e :: es, ce :: ces => atomCorr? L Γ e ce (.uintN 256) && atomListCorr? L Γ es ces
  | _, _ => false

theorem atomListCorr?_sound {L : Layout} {Γ : TyEnv} :
    ∀ (es : List SolExpr) (ces : List CExpr), atomListCorr? L Γ es ces = true →
      AtomListCorr L Γ es ces
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
      simp only [atomListCorr?, Bool.and_eq_true] at h
      exact .cons (atomCorr?_sound _ _ _ h.1) (atomListCorr?_sound _ _ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [atomListCorr?] at h

def exprListCorr? (L : Layout) (Γ : TyEnv) : List SolExpr → List CExpr → Bool
  | [], [] => true
  | e :: es, ce :: ces => exprCorr? L Γ e ce (.uintN 256) && exprListCorr? L Γ es ces
  | _, _ => false

theorem exprListCorr?_sound {L : Layout} {Γ : TyEnv} :
    ∀ (es : List SolExpr) (ces : List CExpr), exprListCorr? L Γ es ces = true →
      ExprListCorr L Γ es ces
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => by
      simp only [exprListCorr?, Bool.and_eq_true] at h
      exact .cons (exprCorr?_sound _ _ _ h.1) (exprListCorr?_sound _ _ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [exprListCorr?] at h

def tAtomListCorr? (L : Layout) (Γ : TyEnv) : List SolType → List SolExpr → List CExpr → Bool
  | [], [], [] => true
  | ty :: tys, e :: es, ce :: ces => atomCorr? L Γ e ce ty && tAtomListCorr? L Γ tys es ces
  | _, _, _ => false

theorem tAtomListCorr?_sound {L : Layout} {Γ : TyEnv} :
    ∀ (tys : List SolType) (es : List SolExpr) (ces : List CExpr),
      tAtomListCorr? L Γ tys es ces = true → TAtomListCorr L Γ tys es ces
  | [], [], [], _ => .nil
  | _ :: _, _ :: _, _ :: _, h => by
      simp only [tAtomListCorr?, Bool.and_eq_true] at h
      exact .cons (atomCorr?_sound _ _ _ h.1) (tAtomListCorr?_sound _ _ _ h.2)
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
      simp [tAtomListCorr?] at h

def isCast? : CExpr → Bool
  | .castOp _ _ _ => true
  | _ => false

theorem isCast?_sound {e : CExpr} (h : isCast? e = true) : IsCast e := by
  cases e <;> trivial

/-- A declared error with this name and arity. -/
def declOk (errs : List ErrorDef) (name : String) (n : Nat) : Bool :=
  errs.any (fun d => d.name == name && d.params.length == n)

theorem declOk_sound {errs : List ErrorDef} {name : String} {n : Nat}
    (h : declOk errs name n = true) : ∃ d ∈ errs, d.name = name ∧ d.params.length = n := by
  obtain ⟨d, hd, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  exact ⟨d, hd, he.1, he.2⟩

/-! ## Statements -/

section Stmts

variable (L : Layout) (Γ : TyEnv) (errs : List ErrorDef) (rets : List SolType)

mutual

/-- Statement checker (structural on the SolidCore statement, so that it reduces in the
    kernel). The `if` arms are checked inline (`BranchCorr`'s three shapes) so that every
    recursive call is on a subterm. -/
def stmtCorr? : SolStmt → CStmt → Bool
  | .skip, .skip => true
  | .block ss, .block css => stmtListCorr? ss css
  | .ifStmt c t e, .ifElse cc ct ce =>
      exprCorr? L Γ c cc .bool &&
        (match t, ct with
           | [], .skip => true
           | ss, .block css =>
               stmtListCorr? ss css ||
                 (match ss with
                  | [.block ss'] => stmtListCorr? ss' css
                  | _ => false)
           | [s], cs => stmtCorr? s cs
           | _, _ => false) &&
        (match e, ce with
           | [], .skip => true
           | ss, .block css =>
               stmtListCorr? ss css ||
                 (match ss with
                  | [.block ss'] => stmtListCorr? ss' css
                  | _ => false)
           | [s], cs => stmtCorr? s cs
           | _, _ => false)
  | .revertError name args, .revert name' cargs =>
      name == name' && declOk errs name args.length && atomListCorr? L Γ args cargs
  | .reqError cond name args, .requireCustom cc name' cargs =>
      name == name' && exprCorr? L Γ cond cc .bool && declOk errs name args.length &&
        exprListCorr? L Γ args cargs
  | .assertStmt cond, .assertStmt cc => exprCorr? L Γ cond cc .bool
  | .storageWrite (.topSlot c (.uintN 256)) none (.uintN 256) rhs, .assign (.storage n) crhs =>
      scalarField? L n c && exprCorr? L Γ rhs crhs (.uintN 256) && isCast? crhs
  | .returnStmts vals, .returnValues cvals => tAtomListCorr? L Γ rets vals cvals
  | _, _ => false

def stmtListCorr? : List SolStmt → List CStmt → Bool
  | [], [] => true
  | ss, .skip :: css =>
      (match ss with
       | .skip :: ss' => stmtListCorr? ss' css
       | _ => false) || stmtListCorr? ss css
  | s :: ss, cs :: css => stmtCorr? s cs && stmtListCorr? ss css
  | _, _ => false

end

end Stmts

-- Soundness of one inline `if`-arm check (`BranchCorr`'s three shapes).
set_option hygiene false in
local macro "branch_sound_tac" : tactic => `(tactic| (
  intro hb
  split at hb
  · exact .empty
  · simp only [Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · exact .block (stmtListCorr?_sound _ _ hb)
    · split at hb
      · exact .single (.block (stmtListCorr?_sound _ _ hb))
      · cases hb
  · exact .single (stmtCorr?_sound _ _ hb)
  · cases hb))

section StmtSound

variable {L : Layout} {Γ : TyEnv} {errs : List ErrorDef} {rets : List SolType}

mutual

theorem stmtCorr?_sound : ∀ (s : SolStmt) (cs : CStmt),
    stmtCorr? L Γ errs rets s cs = true → StmtCorr L Γ errs rets s cs := by
  intro s cs h
  unfold stmtCorr? at h
  split at h
  · exact .skip
  · exact .block (stmtListCorr?_sound _ _ h)
  · rename_i c t e cc ct ce
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    refine .ifElse (exprCorr?_sound _ _ _ hc) ?_ ?_
    · revert ht; branch_sound_tac
    · revert he; branch_sound_tac
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hd⟩, ha⟩ := h
    exact .revertCustom (declOk_sound hd) (atomListCorr?_sound _ _ ha)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hc⟩, hd⟩, ha⟩ := h
    exact .requireCustom (exprCorr?_sound _ _ _ hc) (declOk_sound hd) (exprListCorr?_sound _ _ ha)
  · exact .assertStmt (exprCorr?_sound _ _ _ h)
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hf, he⟩, hcast⟩ := h
    obtain ⟨f, rfl, hff, hs⟩ := scalarField?_sound hf
    exact .storeTop hff hs (exprCorr?_sound _ _ _ he) (isCast?_sound hcast)
  · exact .returnValues (tAtomListCorr?_sound _ _ _ h)
  · cases h

theorem stmtListCorr?_sound : ∀ (ss : List SolStmt) (css : List CStmt),
    stmtListCorr? L Γ errs rets ss css = true → StmtListCorr L Γ errs rets ss css := by
  intro ss css h
  unfold stmtListCorr? at h
  split at h
  · exact .nil
  · rename_i ss' css'
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · exact .cons .skip (stmtListCorr?_sound _ _ h)
      · cases h
    · exact .skipC (stmtListCorr?_sound _ _ h)
  · simp only [Bool.and_eq_true] at h
    exact .cons (stmtCorr?_sound _ _ h.1) (stmtListCorr?_sound _ _ h.2)
  · cases h

end

end StmtSound

/-! ## The getter prelude -/

/-- The slot and layout of an ERC-7201 getter. -/
def slotGetter? (G : SolidCore.Solidity.Source.InternalFunction) : Option (Nat × StorageLayout) :=
  match G.params, G.returns, G.body with
  | [], [r], .block [.skip, .block [.storageAliasAssignSlot n slot layout]] =>
      if r.isStorageRef && r.name == n then some (slot, layout) else none
  | _, _, _ => none

theorem slotGetter?_sound {G : SolidCore.Solidity.Source.InternalFunction} {slot : Nat}
    {layout : StorageLayout} (h : slotGetter? G = some (slot, layout)) :
    VeritySolidCore.Core.IsSlotGetter G slot layout := by
  unfold slotGetter? at h
  split at h
  · rename_i r n slot' layout' hp hr hb
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      refine ⟨hp, r.name, r.ty, ?_, by rw [hb, hc.2]⟩
      rw [hr]; cases r; simp_all
    · cases h
  · cases h

/-- What `parsePrelude?` splits off: pointer bindings, the SolAST declarations, the SolidCore
    call sequences, the SolidCore names bound, and the two remaining bodies. -/
abbrev PreludeSplit :=
  List PtrBinding × List SolStmt × List CStmt × List String × List SolStmt × List CStmt

/-- Add one getter to a split. -/
def PreludeSplit.cons (b : PtrBinding) (sd : List SolStmt) (g r : String) :
    PreludeSplit → PreludeSplit
  | (bs, sds, cps, ns, sb, cb) =>
      (b :: bs, sd ++ sds, VeritySolidCore.Core.getterPrelude g r b.cname ++ cps,
        r :: b.cname :: ns, sb, cb)

/-- One getter call at the head of a SolidCore statement list: `(r, g, h, rest)`. -/
def peel? : List CStmt → Option (String × String × String × List CStmt)
  | .storageAlias r u :: .captureReturn [r1] (.internalCall [r2] g []) ::
      .storageAliasFrom h r3 :: css =>
      if u = SolidCore.Solidity.Source.uninitializedStorageReturnTarget ∧ r1 = r ∧ r2 = r ∧ r3 = r then
        some (r, g, h, css)
      else none
  | _ => none

theorem peel?_sound {css css' : List CStmt} {r g h : String}
    (hp : peel? css = some (r, g, h, css')) :
    css = VeritySolidCore.Core.getterPrelude g r h ++ css' := by
  unfold peel? at hp
  split at hp
  · split at hp
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
      rfl
    · cases hp
  · cases hp

/-- Parse the ERC-7201 getter calls at the start of a SolidCore body (at most `fuel` of
    them); a SolAST pointer declaration of the same constant slot is matched to the call
    it inlines. -/
def parsePrelude? (table : FunctionTable) : Nat → List SolStmt → List CStmt → Option PreludeSplit
  | 0, ss, css => some ([], [], [], [], ss, css)
  | fuel + 1, ss, css =>
      match peel? css with
      | none => some ([], [], [], [], ss, css)
      | some (r, g, h, css') =>
          match table.lookup? g with
          | some G =>
              match slotGetter? G with
              | some (slot, layout) =>
                  if hs : slot < 2 ^ 256 then
                    match ss with
                    | .declLocal x (.storagePtr sty) (some (.erc7201Root w sty')) :: ss' =>
                        if w.val = slot then
                          (parsePrelude? table fuel ss' css').map (PreludeSplit.cons
                            { sname := some x, cname := h, slot := ⟨slot, hs⟩, layout }
                            [.declLocal x (.storagePtr sty) (some (.erc7201Root w sty'))] g r)
                        else
                          (parsePrelude? table fuel ss css').map (PreludeSplit.cons
                            { sname := none, cname := h, slot := ⟨slot, hs⟩, layout } [] g r)
                    | _ =>
                        (parsePrelude? table fuel ss css').map (PreludeSplit.cons
                          { sname := none, cname := h, slot := ⟨slot, hs⟩, layout } [] g r)
                  else none
              | none => none
          | none => none

/-- What a successful parse establishes. -/
def PreludeOk (table : FunctionTable) (ss : List SolStmt) (css : List CStmt) :
    PreludeSplit → Prop
  | (bs, sd, cp, ns, sb, cb) => PreludeCorr table bs sd cp ns ∧ ss = sd ++ sb ∧ css = cp ++ cb

theorem preludeOk_inlined {table : FunctionTable} {ss : List SolStmt} {css : List CStmt}
    {b : PtrBinding} {g r : String} {G : SolidCore.Solidity.Source.InternalFunction}
    (hs : b.sname = none) (hg : table.lookup? g = some G)
    (hG : VeritySolidCore.Core.IsSlotGetter G b.slot.val b.layout) {y : PreludeSplit}
    {o : Option PreludeSplit} (ih : ∀ x, o = some x → PreludeOk table ss css x)
    (h : o.map (PreludeSplit.cons b [] g r) = some y) :
    PreludeOk table ss (VeritySolidCore.Core.getterPrelude g r b.cname ++ css) y := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bs, sd, cp, ns, sb, cb⟩ := x
  obtain ⟨hp, hss, hcss⟩ := ih _ hx
  exact ⟨.inlined hs hg hG hp, by simpa using hss, by simp [hcss]⟩

theorem preludeOk_declared {table : FunctionTable} {ss : List SolStmt} {css : List CStmt}
    {b : PtrBinding} {x sty sty' g r : String} {G : SolidCore.Solidity.Source.InternalFunction}
    (hs : b.sname = some x) (hg : table.lookup? g = some G)
    (hG : VeritySolidCore.Core.IsSlotGetter G b.slot.val b.layout) {y : PreludeSplit}
    {o : Option PreludeSplit} (ih : ∀ z, o = some z → PreludeOk table ss css z)
    (h : o.map (PreludeSplit.cons b
      [.declLocal x (.storagePtr sty) (some (.erc7201Root b.slot sty'))] g r) = some y) :
    PreludeOk table (.declLocal x (.storagePtr sty) (some (.erc7201Root b.slot sty')) :: ss)
      (VeritySolidCore.Core.getterPrelude g r b.cname ++ css) y := by
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨bs, sd, cp, ns, sb, cb⟩ := z
  obtain ⟨hp, hss, hcss⟩ := ih _ hz
  exact ⟨.declared hs hg hG hp, by simp [hss], by simp [hcss]⟩

theorem parsePrelude?_sound {table : FunctionTable} :
    ∀ (fuel : Nat) (ss : List SolStmt) (css : List CStmt) (y : PreludeSplit),
      parsePrelude? table fuel ss css = some y → PreludeOk table ss css y := by
  intro fuel
  induction fuel with
  | zero => intro ss css y h; cases h; exact ⟨.nil, rfl, rfl⟩
  | succ fuel ih =>
      intro ss css y h
      unfold parsePrelude? at h
      split at h
      · cases h; exact ⟨.nil, rfl, rfl⟩
      · rename_i r g hn css' hpeel
        rw [peel?_sound hpeel]
        split at h
        · rename_i G hg
          split at h
          · rename_i slot layout hsg
            have hG := slotGetter?_sound hsg
            split at h
            · rename_i hlt
              split at h
              · rename_i x sty w sty' ss'
                split at h
                · rename_i hw
                  have hw' : w = ⟨slot, hlt⟩ := Fin.ext hw
                  subst hw'
                  exact preludeOk_declared rfl hg hG (ih ss' css') h
                · exact preludeOk_inlined rfl hg hG (ih _ css') h
              · exact preludeOk_inlined rfl hg hG (ih _ css') h
            · cases h
          · cases h
        · cases h

/-! ## Functions -/

def tyEqW : SolidCore.Solidity.Source.Ty → SolidCore.Solidity.Source.Ty → Bool
  | .uint256, .uint256 | .address, .address | .bool, .bool => true
  | _, _ => false

theorem tyEqW_sound {a b : SolidCore.Solidity.Source.Ty} (h : tyEqW a b = true) : a = b := by
  unfold tyEqW at h; split at h <;> first | rfl | cases h

def prologueStmtOk (p : SolParam) : CStmt → Bool
  | .skip => decide (p.ty = .address)
  | .assign (.var n) (.castOp .uintCleanup 256 (.var n')) =>
      n == p.name && n' == p.name && !decide (p.ty = .address)
  | _ => false

theorem prologueStmtOk_sound {p : SolParam} {cs : CStmt} (h : prologueStmtOk p cs = true) :
    cs = paramPrologueStmt p := by
  unfold prologueStmtOk at h
  split at h
  · simp only [decide_eq_true_eq] at h
    simp [paramPrologueStmt, h]
  · rename_i n n'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨rfl, rfl⟩, hne⟩ := h
    unfold paramPrologueStmt
    split
    · contradiction
    · rfl
  · cases h

/-- The statements after the parameter prologue. -/
def prologue? : List SolParam → List CStmt → Option (List CStmt)
  | [], css => some css
  | p :: ps, cs :: css => if prologueStmtOk p cs then prologue? ps css else none
  | _ :: _, [] => none

theorem prologue?_sound : ∀ {ps : List SolParam} {css rest : List CStmt},
    prologue? ps css = some rest → css = ParamPrologue ps ++ rest
  | [], _, _, h => by simp [prologue?] at h; simp [h, ParamPrologue]
  | p :: ps, cs :: css, rest, h => by
      simp only [prologue?] at h
      split at h
      · rename_i hp
        rw [prologueStmtOk_sound hp, prologue?_sound h]; rfl
      · cases h
  | _ :: _, [], _, h => by simp [prologue?] at h

def paramsOk : List SolidCore.Solidity.Source.BindingDecl → List SolParam → Bool
  | [], [] => true
  | b :: bs, p :: ps => b.name == p.name && tyEqW b.ty (paramCTy p.ty) && !b.isStorageRef &&
      paramsOk bs ps
  | _, _ => false

theorem paramsOk_sound : ∀ {bs : List SolidCore.Solidity.Source.BindingDecl} {ps : List SolParam},
    paramsOk bs ps = true → bs = ps.map (fun p => { name := p.name, ty := paramCTy p.ty })
  | [], [], _ => rfl
  | b :: bs, p :: ps, h => by
      simp only [paramsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨hn, ht⟩, hr⟩, hs⟩ := h
      rw [List.map_cons, ← paramsOk_sound hs, ← hn, ← tyEqW_sound ht]
      cases b; simp_all
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsOk] at h

def retTysOk : List SolidCore.Solidity.Source.BindingDecl → List SolParam → Bool
  | [], [] => true
  | b :: bs, r :: rs => tyEqW b.ty (cTyD r.ty) && retTysOk bs rs
  | _, _ => false

theorem retTysOk_sound : ∀ {bs : List SolidCore.Solidity.Source.BindingDecl} {rs : List SolParam},
    retTysOk bs rs = true → bs.map (·.ty) = rs.map (fun r => cTyD r.ty)
  | [], [], _ => rfl
  | b :: bs, r :: rs, h => by
      simp only [retTysOk, Bool.and_eq_true] at h
      simp [tyEqW_sound h.1, retTysOk_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [retTysOk] at h

/-- **The function checker.** -/
def fnCorr? (L : Layout) (table : FunctionTable) (m : Bool) (errs : List ErrorDef)
    (fn : SolFunction) (cfn : SolidCore.Solidity.Source.FunctionDef) : Bool :=
  fn.modifiers.isEmpty && cfn.payable == fn.isPayable && paramsOk cfn.params fn.params &&
    fn.params.all (fun p => isParamTy p.ty && p.name != "") &&
    decide (fn.params.map (·.name)).Nodup &&
    fn.returns.all (fun r => r.name == "" && isWordTy r.ty) && retTysOk cfn.returns fn.returns &&
    cfn.returns.all (fun b => !b.isStorageRef) &&
    decide (cfn.returns.map (·.name) ++ fn.params.map (·.name)).Nodup &&
    match cfn.body with
    | .block css =>
        match prologue? fn.params css with
        | some [.skip, .block inner] =>
            match parsePrelude? table inner.length fn.body inner with
            | some (bs, _, _, ns, sb, cb) =>
                decide (ns ++ fn.params.map (·.name)).Nodup &&
                  decide (PtrBinding.snames bs ++ fn.params.map (·.name)).Nodup &&
                  stmtListCorr? L (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) bs m) errs
                    (fn.returns.map (·.ty)) sb cb
            | none => false
        | _ => false
    | _ => false

theorem fnCorr?_body_sound {L : Layout} {table : FunctionTable} {m : Bool}
    {errs : List ErrorDef} {fn : SolFunction} {cfn : SolidCore.Solidity.Source.FunctionDef}
    (h : (match cfn.body with
      | .block css =>
          match prologue? fn.params css with
          | some [.skip, .block inner] =>
              match parsePrelude? table inner.length fn.body inner with
              | some (bs, _, _, ns, sb, cb) =>
                  decide (ns ++ fn.params.map (·.name)).Nodup &&
                    decide (PtrBinding.snames bs ++ fn.params.map (·.name)).Nodup &&
                    stmtListCorr? L (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) bs m) errs
                      (fn.returns.map (·.ty)) sb cb
              | none => false
          | _ => false
      | _ => false) = true) :
    ∃ ptrs sdecls cprel ns sbody cbody,
      PreludeCorr table ptrs sdecls cprel ns ∧
      (ns ++ fn.params.map (·.name)).Nodup ∧
      (PtrBinding.snames ptrs ++ fn.params.map (·.name)).Nodup ∧
      fn.body = sdecls ++ sbody ∧
      cfn.body = .block (ParamPrologue fn.params ++ [.skip, .block (cprel ++ cbody)]) ∧
      StmtListCorr L (TyEnv.mk (fn.params.map (fun p => (p.name, p.ty))) ptrs m) errs
        (fn.returns.map (·.ty)) sbody cbody := by
  split at h
  · rename_i css hb
    split at h
    · rename_i inner hpro
      split at h
      · rename_i bs sd cp ns sb cb hpar
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hns, hsn⟩, hl⟩ := h
        obtain ⟨hp, hss, hcss⟩ := parsePrelude?_sound _ _ _ _ hpar
        refine ⟨bs, sd, cp, ns, sb, cb, hp, hns, hsn, hss, ?_, stmtListCorr?_sound _ _ hl⟩
        rw [hb, prologue?_sound hpro, hcss]
      · cases h
    · cases h
  · cases h

/-- **Soundness of the function checker**: a `true` answer is a `FnCorr` proof. -/
theorem fnCorr?_sound {L : Layout} {table : FunctionTable} {m : Bool} {errs : List ErrorDef}
    {fn : SolFunction} {cfn : SolidCore.Solidity.Source.FunctionDef}
    (h : fnCorr? L table m errs fn cfn = true) : FnCorr L table m errs fn cfn := by
  unfold fnCorr? at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hmod, hpay⟩, hps⟩, hpt⟩, hnd⟩, hrt⟩, hrty⟩, hcr⟩, hfr⟩, hbody⟩ := h
  exact { noModifiers := hmod, payable := hpay, params := paramsOk_sound hps
          paramTys := fun p hp => (hpt p hp).1, paramsNamed := fun p hp => (hpt p hp).2
          paramsNodup := hnd, retsUnnamed := fun r hr => (hrt r hr).1
          retTys := fun r hr => (hrt r hr).2, cReturns := retTysOk_sound hrty
          cRetsRef := hcr, cRetsFresh := hfr, body := fnCorr?_body_sound hbody }

/-! ## Tables

`FnCorr` reads the function table only to look up the ERC-7201 getters. A correspondence
established against a table holding just those getters therefore holds against every table
with the same entries for them (such as the contract's full table). -/

theorem PreludeCorr.mono_table {t₁ t₂ : FunctionTable}
    (ht : ∀ g G, t₁.lookup? g = some G → t₂.lookup? g = some G) :
    ∀ {bs : List PtrBinding} {ss : List SolStmt} {css : List CStmt} {ns : List String},
      PreludeCorr t₁ bs ss css ns → PreludeCorr t₂ bs ss css ns := by
  intro bs ss css ns h
  induction h with
  | nil => exact .nil
  | inlined hs hg hG _ ih => exact .inlined hs (ht _ _ hg) hG ih
  | declared hs hg hG _ ih => exact .declared hs (ht _ _ hg) hG ih

theorem FnCorr.mono_table {L : Layout} {t₁ t₂ : FunctionTable} {m : Bool} {errs : List ErrorDef}
    {fn : SolFunction} {cfn : SolidCore.Solidity.Source.FunctionDef}
    (h : FnCorr L t₁ m errs fn cfn) (ht : ∀ g G, t₁.lookup? g = some G → t₂.lookup? g = some G) :
    FnCorr L t₂ m errs fn cfn :=
  { h with
    body := by
      obtain ⟨ptrs, sdecls, cprel, ns, sbody, cbody, hp, h1, h2, h3, h4, h5⟩ := h.body
      exact ⟨ptrs, sdecls, cprel, ns, sbody, cbody, hp.mono_table ht, h1, h2, h3, h4, h5⟩ }

end VeritySolidCore.Bridge
