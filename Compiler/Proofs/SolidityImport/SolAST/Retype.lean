import Compiler.Proofs.SolidityImport.SolAST.Inline

set_option autoImplicit false

/-!
# Reading clean parameters raw (`Retype`)

`solidity_import` reads an `address` or narrow parameter as the raw calldata word
(`Expr.param p`): its entry prologue has checked that the word is in range for the type, so no
cleanup is needed. SolAST reads every variable through the cleanup of its type
(`evalExpr (.var p ty) = ty.clean (getLocal p)`). The two agree because the local holding a
parameter is always clean:

* at entry, `bindParams` stores `p.ty.clean w` (`rawInv_bindParams`);
* the statements of the fragment below never write a raw parameter, and every other effect
  (storage, logs, other locals, `unchecked`) leaves its local unchanged.

`retypeStmts P body` replaces each read `.var p ty` with `(p, ty) ∈ P` by `.var p uint256`, whose
cleanup is the identity, and fails on any statement outside the fragment or writing a name of
`P`. `evalEntry_retype` proves that the retyped function evaluates exactly like the original
one. The certificate checker then certifies the retyped function, where the existing
identity-clean variable rule relates `.var p uint256` to the model's `Expr.param p`.

The fragment: call-free expressions (`Inline.substExpr`'s), and `skip`, blocks, local
declarations and assignments (to names outside `P`), storage writes, `if`, `require` (string or
custom error), `revert` with a custom error, `assert`, `emit`, expression statements and
`return`. No modifiers.
-/

namespace Compiler.Proofs.SolidityImport.SolAST.Retype

open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.Solcore.ContractRuntime (SolcoreExecState)
open Compiler.CompilationModel.Denote (DenoteOracle)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Inline

/-- Parameters read raw: name and declared type. -/
abbrev RawParams := List (String × SolType)

/-- `(p, ty)` is a raw parameter. -/
def isRaw (P : RawParams) (p : String) (ty : SolType) : Bool :=
  P.any fun q => q.1 == p && decide (q.2 = ty)

/-- `n` is the name of a raw parameter. -/
def namesRaw (P : RawParams) (n : String) : Bool :=
  P.any (·.1 == n)

theorem isRaw_mem {P : RawParams} {p : String} {ty : SolType} (h : isRaw P p ty = true) :
    (p, ty) ∈ P := by
  unfold isRaw at h
  rcases List.any_eq_true.mp h with ⟨⟨q1, q2⟩, hm, hq⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  rw [← hq.1, ← hq.2]; exact hm

theorem ne_of_not_namesRaw {P : RawParams} {n : String} (h : namesRaw P n = false) :
    ∀ p ty, (p, ty) ∈ P → p ≠ n := by
  intro p ty hm hEq
  have : namesRaw P n = true := List.any_eq_true.mpr ⟨(p, ty), hm, by simp [hEq]⟩
  rw [h] at this; cases this

/-- Every raw parameter's local is clean at its type. -/
def RawInv (P : RawParams) (st : SolState) : Prop :=
  ∀ p ty, (p, ty) ∈ P → ty.clean (st.exec.getLocal p) = st.exec.getLocal p

/-! ## Expressions -/

/-- A field of a struct at a constant slot is itself at a constant slot. -/
def foldField : SolExpr → Nat → SolType → SolExpr
  | .topSlot s _, off, ty => .topSlot (Word.ofNatModulo (s.val + off)) ty
  | b, off, ty => .structFieldSlot b off ty

/-- Read raw parameters at `uint256` in a call-free expression (and fold struct fields at
    constant slots, `foldField`). -/
def retypeExpr (P : RawParams) : SolExpr → Option SolExpr
  | .lit v ty => some (.lit v ty)
  | .var p ty => some (if isRaw P p ty then .var p (.uintN 256) else .var p ty)
  | .immutable n ty => some (.immutable n ty)
  | .env v => some (.env v)
  | .erc7201Root s n => some (.erc7201Root s n)
  | .topSlot s ty => some (.topSlot s ty)
  | .mapIndex b k kt vt => do
      let b' ← retypeExpr P b
      let k' ← retypeExpr P k
      pure (.mapIndex b' k' kt vt)
  | .structFieldSlot b off ty => do
      let b' ← retypeExpr P b
      pure (foldField b' off ty)
  | .storageRead s pk ty => do
      let s' ← retypeExpr P s
      pure (.storageRead s' pk ty)
  | .unOp op ty ch a => do
      let a' ← retypeExpr P a
      pure (.unOp op ty ch a')
  | .binOp op ty ch l r => do
      let l' ← retypeExpr P l
      let r' ← retypeExpr P r
      pure (.binOp op ty ch l' r')
  | .cast f t a => do
      let a' ← retypeExpr P a
      pure (.cast f t a')
  | .cond cd t e => do
      let cd' ← retypeExpr P cd
      let t' ← retypeExpr P t
      let e' ← retypeExpr P e
      pure (.cond cd' t' e')
  | .internalCall _ _ _ => none
  | .assumedExpr _ _ _ => none

/-- `retypeExpr` on a list. -/
def retypeExprs (P : RawParams) : List SolExpr → Option (List SolExpr)
  | [] => some []
  | e :: es => do
      let e' ← retypeExpr P e
      let es' ← retypeExprs P es
      pure (e' :: es')

/-- Continue a single-word outcome into a statement outcome. -/
def wbindS (x : ExprWordOutcome) (k : Word → SolState → SolOutcome) : SolOutcome :=
  match x with
  | .ok w s => k w s
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

/-- Continue a list outcome into a statement outcome. -/
def lbindS (x : ExprOutcome) (k : List Word → SolState → SolOutcome) : SolOutcome :=
  match x with
  | .ok ws s => k ws s
  | .rev bytes cp => .rev bytes cp
  | .outOfFuel => .outOfFuel

/-- Both frames are the same state. -/
theorem frameAgree_self (A : SolState) : FrameAgree [] A A where
  exec_eq := rfl
  txEnv_eq := rfl
  unchecked_eq := rfl
  vars := by intro p y ty h; simp [substFind] at h

section
variable (P : RawParams) (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
  (fuel : Nat) (A : SolState)

theorem retype_var (hInv : RawInv P A) (p : String) (ty : SolType) :
    OutcomeAgree A A
      (evalExpr fuel c o a A (if isRaw P p ty then .var p (.uintN 256) else .var p ty))
      (evalExpr fuel c o a A (.var p ty)) := by
  split
  · rename_i hR
    simp only [evalExpr, SolType.clean_uint256]
    rw [hInv p ty (isRaw_mem hR)]
    exact outcomeAgree_unchanged _
  · simp only [evalExpr]; exact outcomeAgree_unchanged _

theorem retype_unOp {x x' : SolExpr} (op : SolUnOp) (ty : SolType) (ch : Bool)
    (ih : OutcomeAgree A A (evalExpr fuel c o a A x') (evalExpr fuel c o a A x)) :
    OutcomeAgree A A (evalExpr fuel c o a A (.unOp op ty ch x'))
      (evalExpr fuel c o a A (.unOp op ty ch x)) := by
  simp only [evalExpr]
  refine WordAgree.bind (ih.toOne (frameAgree_self A)) ?_
  intro w
  try dsimp only
  cases evalPureUnOp op ty (ch && !A.inUnchecked) w with
  | ok r => exact outcomeAgree_unchanged _
  | error bytes => exact ⟨rfl, rfl⟩

theorem retype_binOp {l l' r r' : SolExpr} (op : SolBinOp) (ty : SolType) (ch : Bool)
    (ihl : OutcomeAgree A A (evalExpr fuel c o a A l') (evalExpr fuel c o a A l))
    (ihr : OutcomeAgree A A (evalExpr fuel c o a A r') (evalExpr fuel c o a A r)) :
    OutcomeAgree A A (evalExpr fuel c o a A (.binOp op ty ch l' r'))
      (evalExpr fuel c o a A (.binOp op ty ch l r)) := by
  have hl := ihl.toOne (frameAgree_self A)
  have hr := ihr.toOne (frameAgree_self A)
  cases op
  case logAnd | logOr =>
    simp only [evalExpr]
    refine WordAgree.bind hl ?_
    intro w
    try dsimp only
    split
    · exact outcomeAgree_unchanged _
    · exact WordAgree.bind hr fun _ => outcomeAgree_unchanged _
  all_goals
    simp only [evalExpr]
    refine WordAgree.bind hl fun w => WordAgree.bind hr fun w2 => ?_
    try dsimp only
    split
    · exact outcomeAgree_unchanged _
    · exact ⟨rfl, rfl⟩

theorem retype_cast {x x' : SolExpr} (f t : SolType)
    (ih : OutcomeAgree A A (evalExpr fuel c o a A x') (evalExpr fuel c o a A x)) :
    OutcomeAgree A A (evalExpr fuel c o a A (.cast f t x'))
      (evalExpr fuel c o a A (.cast f t x)) := by
  simp only [evalExpr]
  refine WordAgree.bind (ih.toOne (frameAgree_self A)) ?_
  intro w
  try dsimp only
  cases evalCast f t w with
  | ok r => exact outcomeAgree_unchanged _
  | error bytes => exact ⟨rfl, rfl⟩

theorem retype_cond {cd cd' t t' e e' : SolExpr}
    (ihc : OutcomeAgree A A (evalExpr fuel c o a A cd') (evalExpr fuel c o a A cd))
    (iht : OutcomeAgree A A (evalExpr fuel c o a A t') (evalExpr fuel c o a A t))
    (ihe : OutcomeAgree A A (evalExpr fuel c o a A e') (evalExpr fuel c o a A e)) :
    OutcomeAgree A A (evalExpr fuel c o a A (.cond cd' t' e'))
      (evalExpr fuel c o a A (.cond cd t e)) := by
  simp only [evalExpr]
  refine WordAgree.bind (ihc.toOne (frameAgree_self A)) ?_
  intro w
  try dsimp only
  split
  · exact iht
  · exact ihe

theorem retype_slots {b b' k k' : SolExpr} (kt vt : SolType) (off : Nat)
    (pk : Option Compiler.CompilationModel.PackedBits)
    (ty : SolType)
    (ihb : OutcomeAgree A A (evalExpr fuel c o a A b') (evalExpr fuel c o a A b))
    (ihk : OutcomeAgree A A (evalExpr fuel c o a A k') (evalExpr fuel c o a A k)) :
    OutcomeAgree A A (evalExpr fuel c o a A (.mapIndex b' k' kt vt))
      (evalExpr fuel c o a A (.mapIndex b k kt vt)) ∧
    OutcomeAgree A A (evalExpr fuel c o a A (.structFieldSlot b' off ty))
      (evalExpr fuel c o a A (.structFieldSlot b off ty)) ∧
    OutcomeAgree A A (evalExpr fuel c o a A (.storageRead b' pk ty))
      (evalExpr fuel c o a A (.storageRead b pk ty)) := by
  have hb := ihb.toOne (frameAgree_self A)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [evalExpr]
  · exact WordAgree.bind hb fun _ =>
      WordAgree.bind (ihk.toOne (frameAgree_self A)) fun _ => outcomeAgree_unchanged _
  · exact WordAgree.bind hb fun _ => outcomeAgree_unchanged _
  · exact WordAgree.bind hb fun _ => outcomeAgree_unchanged _

theorem evalExpr_foldField (b : SolExpr) (off : Nat) (ty : SolType) :
    evalExpr fuel c o a A (foldField b off ty) =
      evalExpr fuel c o a A (.structFieldSlot b off ty) := by
  cases b <;> try rfl
  simp [foldField, evalExpr]

/-- Unfold one step of `retypeExpr` in the hypotheses. -/
local macro "unfold_retype" : tactic =>
  `(tactic| simp only [retypeExpr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at *)

/-- Retyped expressions evaluate exactly like the original ones, without changing the state. -/
theorem retypeExpr_sound (hInv : RawInv P A) : ∀ (e e' : SolExpr), retypeExpr P e = some e' →
    OutcomeAgree A A (evalExpr fuel c o a A e') (evalExpr fuel c o a A e)
  | .var p ty, e', h => by
      simp only [retypeExpr, Option.some.injEq] at h; subst h
      exact retype_var P c o a fuel A hInv p ty
  | .mapIndex b k kt vt, e', h => by
      unfold_retype
      obtain ⟨b', hb, k', hk, rfl⟩ := h
      exact (retype_slots c o a fuel A kt vt 0 none kt (retypeExpr_sound hInv b b' hb)
        (retypeExpr_sound hInv k k' hk)).1
  | .structFieldSlot b off ty, e', h => by
      unfold_retype
      obtain ⟨b', hb, rfl⟩ := h
      have ih := retypeExpr_sound hInv b b' hb
      rw [evalExpr_foldField]
      exact (retype_slots c o a fuel A ty ty off none ty ih ih).2.1
  | .storageRead s pk ty, e', h => by
      unfold_retype
      obtain ⟨s', hs, rfl⟩ := h
      have ih := retypeExpr_sound hInv s s' hs
      exact (retype_slots c o a fuel A ty ty 0 pk ty ih ih).2.2
  | .unOp op ty ch x, e', h => by
      unfold_retype
      obtain ⟨x', hx, rfl⟩ := h
      exact retype_unOp c o a fuel A op ty ch (retypeExpr_sound hInv x x' hx)
  | .binOp op ty ch l r, e', h => by
      unfold_retype
      obtain ⟨l', hl, r', hr, rfl⟩ := h
      exact retype_binOp c o a fuel A op ty ch (retypeExpr_sound hInv l l' hl)
        (retypeExpr_sound hInv r r' hr)
  | .cast f t x, e', h => by
      unfold_retype
      obtain ⟨x', hx, rfl⟩ := h
      exact retype_cast c o a fuel A f t (retypeExpr_sound hInv x x' hx)
  | .cond cd t el, e', h => by
      unfold_retype
      obtain ⟨cd', hcd, t', ht, el', hel, rfl⟩ := h
      exact retype_cond c o a fuel A (retypeExpr_sound hInv cd cd' hcd)
        (retypeExpr_sound hInv t t' ht) (retypeExpr_sound hInv el el' hel)
  | .lit _ _, e', h | .immutable _ _, e', h | .env _, e', h | .erc7201Root _ _, e', h
  | .topSlot _ _, e', h => by
      simp only [retypeExpr, Option.some.injEq] at h; subst h; simp only [evalExpr]
      exact outcomeAgree_unchanged _
  | .internalCall _ _ _, e', h | .assumedExpr _ _ _, e', h => by simp [retypeExpr] at h

theorem wordAgree_self {x y : ExprWordOutcome} (h : WordAgree A A x y) :
    x = y ∧ ∀ w st1, y = .ok w st1 → st1 = A := by
  rcases x with ⟨v1, s1⟩ | ⟨b1, c1⟩ | _ <;> rcases y with ⟨v2, s2⟩ | ⟨b2, c2⟩ | _ <;>
    simp only [WordAgree] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ h => (ExprWordOutcome.ok.inj h).2.symm⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ h => by cases h⟩

theorem outcomeAgree_self {x y : ExprOutcome} (h : OutcomeAgree A A x y) :
    x = y ∧ ∀ ws st1, y = .ok ws st1 → st1 = A := by
  rcases x with ⟨v1, s1⟩ | ⟨b1, c1⟩ | _ <;> rcases y with ⟨v2, s2⟩ | ⟨b2, c2⟩ | _ <;>
    simp only [OutcomeAgree] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ h => (ExprOutcome.ok.inj h).2.symm⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ h => by cases h⟩

/-- Equal single-word outcomes, the state unchanged on success. -/
theorem retypeExpr_toOne (hInv : RawInv P A) {e e' : SolExpr} (h : retypeExpr P e = some e') :
    (evalExpr fuel c o a A e').toOne = (evalExpr fuel c o a A e).toOne ∧
      ∀ w st1, (evalExpr fuel c o a A e).toOne = .ok w st1 → st1 = A :=
  wordAgree_self A ((retypeExpr_sound P c o a fuel A hInv e e' h).toOne (frameAgree_self A))

/-- Retyped expression lists evaluate exactly like the original ones. -/
theorem retypeExprs_sound (hInv : RawInv P A) : ∀ (es es' : List SolExpr),
    retypeExprs P es = some es' →
    OutcomeAgree A A (evalExprList fuel c o a A es') (evalExprList fuel c o a A es)
  | [], es', h => by
      simp only [retypeExprs, Option.some.injEq] at h; subst h
      simp only [evalExprList]; exact outcomeAgree_unchanged _
  | e :: es, es', h => by
      simp only [retypeExprs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨e', he, es'', hes, rfl⟩ := h
      have h1 := (retypeExpr_sound P c o a fuel A hInv e e' he).toOne (frameAgree_self A)
      have h2 := retypeExprs_sound hInv es es'' hes
      obtain ⟨h1eq, h1st⟩ := wordAgree_self A h1
      obtain ⟨h2eq, h2st⟩ := outcomeAgree_self A h2
      simp only [evalExprList]
      rw [h1eq]
      rw [h1eq] at h1
      cases hE : (evalExpr fuel c o a A e).toOne with
      | ok w s1 =>
          have hs := h1st w s1 hE; subst hs
          dsimp only
          rw [h2eq]; rw [h2eq] at h2
          cases hL : evalExprList fuel c o a s1 es with
          | ok ws t => have ht := h2st ws t hL; subst ht; exact outcomeAgree_unchanged _
          | rev b cp => exact ⟨rfl, rfl⟩
          | outOfFuel => rw [hL] at h2; exact h2.elim
      | rev b cp => exact ⟨rfl, rfl⟩
      | outOfFuel => rw [hE] at h1; exact h1.elim

/-- Equal list outcomes, the state unchanged on success. -/
theorem retypeExprs_eq (hInv : RawInv P A) {es es' : List SolExpr}
    (h : retypeExprs P es = some es') :
    evalExprList fuel c o a A es' = evalExprList fuel c o a A es ∧
      ∀ ws st1, evalExprList fuel c o a A es = .ok ws st1 → st1 = A :=
  outcomeAgree_self A (retypeExprs_sound P c o a fuel A hInv es es' h)

end

/-! ## Statements -/

mutual

/-- Read raw parameters at `uint256` in a statement of the fragment; `none` outside it or on a
    write to a raw parameter's name. -/
def retypeStmt (P : RawParams) : SolStmt → Option SolStmt
  | .skip => some .skip
  | .block ss => (retypeStmts P ss).map .block
  | .uncheckedBlock ss => (retypeStmts P ss).map .uncheckedBlock
  | .declLocal n ty none => if namesRaw P n then none else some (.declLocal n ty none)
  | .declLocal n ty (some e) =>
      if namesRaw P n then none else (retypeExpr P e).map fun e' => .declLocal n ty (some e')
  | .assignLocal n ty e =>
      if namesRaw P n then none else (retypeExpr P e).map (.assignLocal n ty ·)
  | .storageWrite sl pk ty rhs => do
      let sl' ← retypeExpr P sl
      let rhs' ← retypeExpr P rhs
      pure (.storageWrite sl' pk ty rhs')
  | .ifStmt cd t e => do
      let cd' ← retypeExpr P cd
      let t' ← retypeStmts P t
      let e' ← retypeStmts P e
      pure (.ifStmt cd' t' e')
  | .reqString cd m => (retypeExpr P cd).map (.reqString · m)
  | .reqEmpty cd => (retypeExpr P cd).map .reqEmpty
  | .reqError cd n args => do
      let cd' ← retypeExpr P cd
      let args' ← retypeExprs P args
      pure (.reqError cd' n args')
  | .revertError n args => (retypeExprs P args).map (.revertError n ·)
  | .assertStmt cd => (retypeExpr P cd).map .assertStmt
  | .emitEvent n args => (retypeExprs P args).map (.emitEvent n ·)
  | .exprStmt e => (retypeExpr P e).map .exprStmt
  | .returnStmts vs => (retypeExprs P vs).map .returnStmts
  | .assignTuple _ _ | .placeholder | .assumedStmt _ _ _ | .extCall _ _ _ _ => none

/-- `retypeStmt` on a list. -/
def retypeStmts (P : RawParams) : List SolStmt → Option (List SolStmt)
  | [] => some []
  | s :: ss => do
      let s' ← retypeStmt P s
      let ss' ← retypeStmts P ss
      pure (s' :: ss')

end

theorem rawInv_of_locals {P : RawParams} {st st' : SolState} (h : RawInv P st)
    (hL : st'.exec.locals = st.exec.locals) : RawInv P st' := by
  intro p ty hm
  have hg : st'.exec.getLocal p = st.exec.getLocal p := by
    simp [SolcoreExecState.getLocal, hL]
  rw [hg]; exact h p ty hm

theorem rawInv_setLocal {P : RawParams} {st : SolState} (h : RawInv P st) {n : String}
    (hn : namesRaw P n = false) (v : Word) :
    RawInv P { st with exec := st.exec.setLocal n v } := by
  intro p ty hm
  have hne := ne_of_not_namesRaw hn p ty hm
  show ty.clean ((st.exec.setLocal n v).getLocal p) = (st.exec.setLocal n v).getLocal p
  rw [getLocal_setLocal_ne _ _ hne]; exact h p ty hm

section
variable (P : RawParams) (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
  (fuel : Nat) (ib : Option (List SolStmt))

/-- The retyped statement evaluates like the original, and normal completion keeps `RawInv`. -/
def StmtOk (st : SolState) (s' s : SolStmt) : Prop :=
  evalStmt fuel c o a ib st s' = evalStmt fuel c o a ib st s ∧
    ∀ st1, evalStmt fuel c o a ib st s = .cont st1 → RawInv P st1

/-- `StmtOk` for statement lists. -/
def StmtsOk (st : SolState) (ss' ss : List SolStmt) : Prop :=
  evalStmtList fuel c o a ib st ss' = evalStmtList fuel c o a ib st ss ∧
    ∀ st1, evalStmtList fuel c o a ib st ss = .cont st1 → RawInv P st1

/-- One expression evaluated, then a continuation of the word that keeps `RawInv`. -/
theorem stmtOk_of_expr {st : SolState} (hInv : RawInv P st) {e e' : SolExpr}
    (h : retypeExpr P e = some e') {s s' : SolStmt}
    (k : Word → SolState → SolOutcome)
    (hs' : evalStmt fuel c o a ib st s' = wbindS (evalExpr fuel c o a st e').toOne k)
    (hs : evalStmt fuel c o a ib st s = wbindS (evalExpr fuel c o a st e).toOne k)
    (hk : ∀ w st1, k w st = .cont st1 → RawInv P st1) :
    StmtOk P c o a fuel ib st s' s := by
  obtain ⟨hEq, hSt⟩ := retypeExpr_toOne P c o a fuel st hInv h
  refine ⟨by rw [hs', hs, hEq], ?_⟩
  intro st1 h1
  rw [hs] at h1
  revert h1 hSt
  cases (evalExpr fuel c o a st e).toOne with
  | ok w s2 => intro hSt h1; have := hSt w s2 rfl; subst this; exact hk w st1 h1
  | rev _ _ => intro _ h1; cases h1
  | outOfFuel => intro _ h1; cases h1


/-- A list of expressions evaluated, then a continuation that keeps `RawInv`. -/
theorem stmtOk_of_exprs {st : SolState} (hInv : RawInv P st) {es es' : List SolExpr}
    (h : retypeExprs P es = some es') {s s' : SolStmt}
    (k : List Word → SolState → SolOutcome)
    (hs' : evalStmt fuel c o a ib st s' = lbindS (evalExprList fuel c o a st es') k)
    (hs : evalStmt fuel c o a ib st s = lbindS (evalExprList fuel c o a st es) k)
    (hk : ∀ ws st1, k ws st = .cont st1 → RawInv P st1) :
    StmtOk P c o a fuel ib st s' s := by
  obtain ⟨hEq, hSt⟩ := retypeExprs_eq P c o a fuel st hInv h
  refine ⟨by rw [hs', hs, hEq], ?_⟩
  intro st1 h1
  rw [hs] at h1
  revert h1 hSt
  cases evalExprList fuel c o a st es with
  | ok ws s2 => intro hSt h1; have := hSt ws s2 rfl; subst this; exact hk ws st1 h1
  | rev _ _ => intro _ h1; cases h1
  | outOfFuel => intro _ h1; cases h1

theorem stmtOk_storageWrite {st : SolState} (hInv : RawInv P st) {sl sl' rhs rhs' : SolExpr}
    (hsl : retypeExpr P sl = some sl') (hr : retypeExpr P rhs = some rhs')
    (pk : Option Compiler.CompilationModel.PackedBits) (ty : SolType) :
    StmtOk P c o a fuel ib st (.storageWrite sl' pk ty rhs') (.storageWrite sl pk ty rhs) := by
  obtain ⟨hEqR, hStR⟩ := retypeExpr_toOne P c o a fuel st hInv hr
  obtain ⟨hEqS, hStS⟩ := retypeExpr_toOne P c o a fuel st hInv hsl
  unfold StmtOk
  rw [evalStmt_storageWrite, evalStmt_storageWrite, hEqR]
  cases hR : (evalExpr fuel c o a st rhs).toOne with
  | ok w s1 =>
      have := hStR w s1 hR; subst this
      dsimp only
      rw [hEqS]
      refine ⟨rfl, ?_⟩
      cases hS : (evalExpr fuel c o a s1 sl).toOne with
      | ok w2 s2 =>
          have := hStS w2 s2 hS; subst this
          intro st1 h1; cases h1; exact rawInv_of_locals hInv rfl
      | rev _ _ => intro _ h1; cases h1
      | outOfFuel => intro _ h1; cases h1
  | rev _ _ => exact ⟨rfl, fun _ h1 => by cases h1⟩
  | outOfFuel => exact ⟨rfl, fun _ h1 => by cases h1⟩

theorem stmtOk_reqError {st : SolState} (hInv : RawInv P st) {cd cd' : SolExpr}
    {args args' : List SolExpr} (hc : retypeExpr P cd = some cd')
    (ha : retypeExprs P args = some args') (n : String) :
    StmtOk P c o a fuel ib st (.reqError cd' n args') (.reqError cd n args) := by
  obtain ⟨hEqC, hStC⟩ := retypeExpr_toOne P c o a fuel st hInv hc
  obtain ⟨hEqA, hStA⟩ := retypeExprs_eq P c o a fuel st hInv ha
  unfold StmtOk
  simp only [evalStmt]
  rw [hEqC]
  cases hC : (evalExpr fuel c o a st cd).toOne with
  | ok w s1 =>
      have := hStC w s1 hC; subst this
      dsimp only
      rw [hEqA]
      refine ⟨rfl, ?_⟩
      cases hA : evalExprList fuel c o a s1 args with
      | ok ws s2 =>
          have := hStA ws s2 hA; subst this
          intro st1 h1; dsimp only at h1; split at h1
          · cases h1; exact hInv
          · cases h1
      | rev _ _ => intro _ h1; cases h1
      | outOfFuel => intro _ h1; cases h1
  | rev _ _ => exact ⟨rfl, fun _ h1 => by cases h1⟩
  | outOfFuel => exact ⟨rfl, fun _ h1 => by cases h1⟩

theorem stmtOk_exprStmt {st : SolState} (hInv : RawInv P st) {e e' : SolExpr}
    (h : retypeExpr P e = some e') :
    StmtOk P c o a fuel ib st (.exprStmt e') (.exprStmt e) := by
  obtain ⟨hEq, hSt⟩ := outcomeAgree_self st (retypeExpr_sound P c o a fuel st hInv e e' h)
  unfold StmtOk
  simp only [evalStmt]
  rw [hEq]
  refine ⟨rfl, ?_⟩
  cases hE : evalExpr fuel c o a st e with
  | ok ws s1 => have := hSt ws s1 hE; subst this; intro st1 h1; cases h1; exact hInv
  | rev _ _ => intro _ h1; cases h1
  | outOfFuel => intro _ h1; cases h1

theorem stmtOk_if {st : SolState} (hInv : RawInv P st) {cd cd' : SolExpr}
    (hc : retypeExpr P cd = some cd') {t t' e e' : List SolStmt}
    (iht : StmtsOk P c o a fuel ib st t' t) (ihe : StmtsOk P c o a fuel ib st e' e) :
    StmtOk P c o a fuel ib st (.ifStmt cd' t' e') (.ifStmt cd t e) := by
  obtain ⟨hEq, hSt⟩ := retypeExpr_toOne P c o a fuel st hInv hc
  unfold StmtOk
  rw [evalStmt_ifStmt, evalStmt_ifStmt, hEq]
  cases hC : (evalExpr fuel c o a st cd).toOne with
  | ok w s1 =>
      have := hSt w s1 hC; subst this
      dsimp only
      split
      · exact iht
      · exact ihe
  | rev _ _ => exact ⟨rfl, fun _ h1 => by cases h1⟩
  | outOfFuel => exact ⟨rfl, fun _ h1 => by cases h1⟩

theorem stmtOk_unchecked {st : SolState} {ss ss' : List SolStmt}
    (ih : StmtsOk P c o a fuel ib { st with inUnchecked := true } ss' ss) :
    StmtOk P c o a fuel ib st (.uncheckedBlock ss') (.uncheckedBlock ss) := by
  unfold StmtOk
  simp only [evalStmt]
  rw [ih.1]
  refine ⟨rfl, ?_⟩
  intro st1 h1
  revert h1
  cases hL : evalStmtList fuel c o a ib { st with inUnchecked := true } ss with
  | cont s2 => intro h1; cases h1; exact rawInv_of_locals (ih.2 s2 hL) rfl
  | ret _ _ => intro h1; cases h1
  | rev _ _ => intro h1; cases h1
  | outOfFuel => intro h1; cases h1

theorem stmtsOk_cons {st : SolState} {s s' : SolStmt} {ss ss' : List SolStmt}
    (ihs : StmtOk P c o a fuel ib st s' s)
    (ihss : ∀ st1, RawInv P st1 → StmtsOk P c o a fuel ib st1 ss' ss) :
    StmtsOk P c o a fuel ib st (s' :: ss') (s :: ss) := by
  simp only [StmtsOk, evalStmtList_cons]
  rw [ihs.1]
  cases hS : evalStmt fuel c o a ib st s with
  | cont s1 => exact ihss s1 (ihs.2 s1 hS)
  | ret _ _ => exact ⟨rfl, fun _ h1 => by cases h1⟩
  | rev _ _ => exact ⟨rfl, fun _ h1 => by cases h1⟩
  | outOfFuel => exact ⟨rfl, fun _ h1 => by cases h1⟩

theorem stmtOk_skip {st : SolState} (hInv : RawInv P st) {s' : SolStmt}
    (h : retypeStmt P .skip = some s') : StmtOk P c o a fuel ib st s' .skip := by
  simp only [retypeStmt, Option.some.injEq] at h; subst h
  exact ⟨rfl, fun st1 h1 => by simp only [evalStmt, SolOutcome.cont.injEq] at h1; exact h1 ▸ hInv⟩

theorem stmtOk_decl {st : SolState} (hInv : RawInv P st) {n : String} {ty : SolType}
    {init : Option SolExpr} {s' : SolStmt} (h : retypeStmt P (.declLocal n ty init) = some s') :
    StmtOk P c o a fuel ib st s' (.declLocal n ty init) := by
  cases init with
  | none =>
      simp only [retypeStmt] at h; split at h
      · cases h
      · rename_i hn; simp only [Option.some.injEq] at h; subst h
        refine ⟨rfl, fun st1 h1 => ?_⟩
        simp only [evalStmt, SolOutcome.cont.injEq] at h1; subst h1
        exact rawInv_setLocal hInv (Bool.eq_false_iff.mpr hn) _
  | some e =>
      simp only [retypeStmt] at h; split at h
      · cases h
      · rename_i hn
        obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
        exact stmtOk_of_expr P c o a fuel ib hInv he _ (by simp only [evalStmt]; rfl)
          (by simp only [evalStmt]; rfl)
          (fun w st1 h1 => by cases h1; exact rawInv_setLocal hInv (Bool.eq_false_iff.mpr hn) _)

theorem stmtOk_assign {st : SolState} (hInv : RawInv P st) {n : String} {ty : SolType}
    {e : SolExpr} {s' : SolStmt} (h : retypeStmt P (.assignLocal n ty e) = some s') :
    StmtOk P c o a fuel ib st s' (.assignLocal n ty e) := by
  simp only [retypeStmt] at h; split at h
  · cases h
  · rename_i hn
    obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact stmtOk_of_expr P c o a fuel ib hInv he _ (by simp only [evalStmt]; rfl)
      (by simp only [evalStmt]; rfl)
      (fun w st1 h1 => by cases h1; exact rawInv_setLocal hInv (Bool.eq_false_iff.mpr hn) _)

theorem stmtOk_checks {st : SolState} (hInv : RawInv P st) {cd e' : SolExpr} (m : String)
    (h : retypeExpr P cd = some e') :
    StmtOk P c o a fuel ib st (.reqString e' m) (.reqString cd m) ∧
      StmtOk P c o a fuel ib st (.assertStmt e') (.assertStmt cd) ∧
      StmtOk P c o a fuel ib st (.reqEmpty e') (.reqEmpty cd) := by
  refine ⟨stmtOk_of_expr P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun w st1 h1 => ?_),
    stmtOk_of_expr P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun w st1 h1 => ?_),
    stmtOk_of_expr P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun w st1 h1 => ?_)⟩ <;>
  · try dsimp only at h1
    split at h1 <;> cases h1; exact hInv

theorem stmtOk_argLists {st : SolState} (hInv : RawInv P st) {args as' : List SolExpr}
    (n : String) (h : retypeExprs P args = some as') :
    StmtOk P c o a fuel ib st (.revertError n as') (.revertError n args) ∧
      StmtOk P c o a fuel ib st (.emitEvent n as') (.emitEvent n args) ∧
      StmtOk P c o a fuel ib st (.returnStmts as') (.returnStmts args) := by
  refine ⟨stmtOk_of_exprs P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun _ _ h1 => by cases h1),
    stmtOk_of_exprs P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun _ _ h1 => by cases h1; exact rawInv_of_locals hInv rfl),
    stmtOk_of_exprs P c o a fuel ib hInv h _ (by simp only [evalStmt]; rfl)
    (by simp only [evalStmt]; rfl) (fun _ _ h1 => by cases h1)⟩

mutual

/-- Retyped statements evaluate exactly like the original ones. -/
theorem retypeStmt_ok : ∀ (s s' : SolStmt), retypeStmt P s = some s' →
    ∀ st, RawInv P st → StmtOk P c o a fuel ib st s' s
  | .block ss, s', h, st, hInv => by
      obtain ⟨ss', hss, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [StmtOk, evalStmt]; exact retypeStmts_ok ss ss' hss st hInv
  | .uncheckedBlock ss, s', h, st, hInv => by
      obtain ⟨ss', hss, rfl⟩ := Option.map_eq_some_iff.mp h
      exact stmtOk_unchecked P c o a fuel ib
        (retypeStmts_ok ss ss' hss _ (rawInv_of_locals hInv rfl))
  | .ifStmt cd t e, s', h, st, hInv => by
      simp only [retypeStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨cd', hc, t', ht, e', he, rfl⟩ := h
      exact stmtOk_if P c o a fuel ib hInv hc (retypeStmts_ok t t' ht st hInv)
        (retypeStmts_ok e e' he st hInv)
  | .storageWrite sl pk ty rhs, s', h, st, hInv => by
      simp only [retypeStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨sl', hsl, rhs', hr, rfl⟩ := h
      exact stmtOk_storageWrite P c o a fuel ib hInv hsl hr pk ty
  | .reqError cd n args, s', h, st, hInv => by
      simp only [retypeStmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨cd', hc, args', ha, rfl⟩ := h
      exact stmtOk_reqError P c o a fuel ib hInv hc ha n
  | .skip, s', h, st, hInv => stmtOk_skip P c o a fuel ib hInv h
  | .declLocal _ _ _, s', h, st, hInv => stmtOk_decl P c o a fuel ib hInv h
  | .assignLocal _ _ _, s', h, st, hInv => stmtOk_assign P c o a fuel ib hInv h
  | .reqString cd m, s', h, _, hInv => by obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h; exact
        (stmtOk_checks P c o a fuel ib hInv m he).1
  | .assertStmt cd, s', h, st, hInv => by obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h; exact
        (stmtOk_checks P c o a fuel ib hInv "" he).2.1
  | .reqEmpty cd, s', h, st, hInv => by obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h; exact
        (stmtOk_checks P c o a fuel ib hInv "" he).2.2
  | .exprStmt e, s', h, st, hInv => by
      obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.mp h
      exact stmtOk_exprStmt P c o a fuel ib hInv he
  | .revertError n args, s', h, st, hInv => by
      obtain ⟨as', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (stmtOk_argLists P c o a fuel ib hInv n ha).1
  | .emitEvent n args, s', h, st, hInv => by
      obtain ⟨as', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (stmtOk_argLists P c o a fuel ib hInv n ha).2.1
  | .returnStmts vs, s', h, st, hInv => by
      obtain ⟨as', ha, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (stmtOk_argLists P c o a fuel ib hInv "" ha).2.2
  | .assignTuple _ _, s', h, _, _ | .placeholder, s', h, _, _
  | .assumedStmt _ _ _, s', h, _, _ | .extCall _ _ _ _, s', h, _, _ => by simp [retypeStmt] at h

/-- Retyped statement lists evaluate exactly like the original ones. -/
theorem retypeStmts_ok : ∀ (ss ss' : List SolStmt), retypeStmts P ss = some ss' →
    ∀ st, RawInv P st → StmtsOk P c o a fuel ib st ss' ss
  | [], ss', h, st, hInv => by
      simp only [retypeStmts, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun st1 h1 => by
        simp only [evalStmtList_nil, SolOutcome.cont.injEq] at h1; exact h1 ▸ hInv⟩
  | s :: ss, ss', h, st, hInv => by
      simp only [retypeStmts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨s', hs, ss'', hss, rfl⟩ := h
      exact stmtsOk_cons P c o a fuel ib (retypeStmt_ok s s' hs st hInv)
        (fun st1 h1 => retypeStmts_ok ss ss'' hss st1 h1)

end

end

/-! ## Entry -/

/-- The raw parameters named in `names`, with their declared types. -/
def rawParamsOf (names : List String) (params : List SolParam) : RawParams :=
  (params.filter fun p => !p.name.isEmpty && names.contains p.name).map fun p => (p.name, p.ty)

/-- Named parameters are distinct (as `CertChecker.noDupNonEmptySolParams`). -/
def freshNames : List SolParam → Bool
  | [] => true
  | p :: ps =>
      (p.name.isEmpty || ps.all (fun q => q.name.isEmpty || q.name != p.name)) && freshNames ps

theorem not_mem_names_of_fresh {p : SolParam} {ps : List SolParam}
    (h : (p.name.isEmpty || ps.all (fun q => q.name.isEmpty || q.name != p.name)) = true)
    (hNe : p.name.isEmpty = false) : p.name ∉ ps.map (·.name) := by
  rw [hNe, Bool.false_or, List.all_eq_true] at h
  intro hm
  obtain ⟨q, hq, hqn⟩ := List.mem_map.mp hm
  have := h q hq
  rw [hqn, hNe, Bool.false_or, bne_self_eq_false] at this
  cases this

/-- After `bindParams`, every raw parameter's local is clean: `bindParams` stores
    `p.ty.clean w`, and cleaning is idempotent. -/
theorem rawInv_bindParams (names : List String) (txEnv : SolTxEnv) (u : Bool) :
    ∀ (ps : List SolParam) (ws : List Word) (e : SolcoreExecState), ws.length = ps.length →
      freshNames ps = true →
      RawInv (rawParamsOf names ps) { exec := bindParams e ps ws, txEnv := txEnv, inUnchecked := u }
  | [], _, _, _, _ => by intro p ty hm; simp [rawParamsOf] at hm
  | _ :: _, [], _, hl, _ => by simp at hl
  | p :: ps, w :: ws, e, hl, hf => by
      simp only [freshNames, Bool.and_eq_true] at hf
      let e' := if p.name.isEmpty then e else e.setLocal p.name (p.ty.clean w)
      have ih := rawInv_bindParams names txEnv u ps ws e' (by simpa using hl) hf.2
      rw [show bindParams e (p :: ps) (w :: ws) = bindParams e' ps ws from rfl]
      intro q ty hm
      simp only [rawParamsOf, List.filter_cons] at hm
      split at hm
      · rename_i hSel
        simp only [List.map_cons, List.mem_cons, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | hm
        · have hNe : p.name.isEmpty = false := by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSel; exact hSel.1
          show p.ty.clean ((bindParams e' ps ws).getLocal p.name) =
            (bindParams e' ps ws).getLocal p.name
          rw [getLocal_bindParams_not_mem _ _ ps ws (not_mem_names_of_fresh hf.1 hNe)]
          simp only [e', hNe, Bool.false_eq_true, ↓reduceIte]
          rw [getLocal_setLocal_eq, SolType.clean_idem]
        · exact ih q ty hm
      · exact ih q ty hm

theorem paramsInRange_length : ∀ (ps : List SolParam) (ws : List Word),
    paramsInRange ps ws = true → ws.length = ps.length
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [paramsInRange] at h
  | _ :: ps, _ :: ws, h => by
      simp only [paramsInRange_cons, Bool.and_eq_true] at h
      simp [paramsInRange_length ps ws h.2]

/-- A function whose body reads the parameters named in `names` raw evaluates exactly like the
    original function. -/
theorem evalEntry_retype (fuel : Nat) (c : SolContract) (o : DenoteOracle) (a : AssumedSemantics)
    (fn : SolFunction) (names : List String) {body' : List SolStmt}
    (hMods : fn.modifiers = []) (hFresh : freshNames fn.params = true)
    (h : retypeStmts (rawParamsOf names fn.params) fn.body = some body')
    (argWords : List Word) (st : SolState) :
    evalEntry fuel c o a { fn with body := body' } argWords st =
      evalEntry fuel c o a fn argWords st := by
  unfold evalEntry
  simp only [hMods, prepareModifiedBody]
  split
  · rfl
  split
  · rfl
  rename_i hR
  have hLen := paramsInRange_length _ _ (by simpa using hR)
  have hInv := rawInv_bindParams names st.txEnv false fn.params argWords
    (initNamedReturns { st.exec with locals := fun _ => none } fn.returns) hLen hFresh
  rw [(retypeStmts_ok _ c o a fuel none fn.body body' h _ hInv).1]

end Compiler.Proofs.SolidityImport.SolAST.Retype
