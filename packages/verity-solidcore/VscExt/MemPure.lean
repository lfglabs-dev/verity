-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.SafeX

/-!
# Runtime-preserving SolidCore expressions under any answerer (`VscExt.MemPure`)

Defines `pureE` / `pureEs` (a runtime-preserving SolidCore expression class wider than
`noStateMutExprE`: environment words, ternaries, ABI encodings, and unary/cast/binary operators
over them) and proves runtime preservation under any answerer (`runAns ans`), covering evaluations
that may issue queries (`gasleft`, etc.) as well as context folds (`byCtx_pureE`), reference-
preserving evaluation (`evalMemRefA`), return lists (`evalReturnListA`), and ref-arg lists
(`evalRefArgListA`).
-/

namespace VscExt

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

/-! ## The `pureE` expression class -/

mutual
/-- Runtime-preserving SolidCore expressions. Every `noStateMutExprE` expression is one. -/
def pureE : CExpr → Bool
  | .env _ => true
  | .unary _ a => pureE a
  | .castOp _ _ a => pureE a
  | .binary _ a b => pureE a && pureE b
  | .ternary c t e => pureE c && pureE t && pureE e
  | .encode _ none _ _ args => pureEs args
  | .encode _ (some s) _ _ args => pureE s && pureEs args
  | .word _ => true
  | .var _ => true
  | .self => true
  | .caller => true
  | .storageRead .ref _ [] | .storageRead .header _ [] => true
  | .index a b => noStateMutExprE a && noStateMutExprE b
  | _ => false

def pureEs : List CExpr → Bool
  | [] => true
  | e :: es => pureE e && pureEs es
end

theorem pureEs_all : ∀ (es : List CExpr), pureEs es = es.all pureE
  | [] => rfl
  | e :: es => by simp only [pureEs, List.all_cons, pureEs_all es]

theorem pureE_of_noStateMut : ∀ {e : CExpr}, noStateMutExprE e = true → pureE e = true
  | .word _, _ | .var _, _ | .self, _ | .caller, _ => rfl
  | .index a b, h => by simpa [pureE, noStateMutExprE] using h
  | .unary _ a, h => by simp only [pureE, noStateMutExprE] at h ⊢; exact pureE_of_noStateMut h
  | .castOp _ _ a, h => by simp only [pureE, noStateMutExprE] at h ⊢; exact pureE_of_noStateMut h
  | .binary _ a b, h => by
      simp only [pureE, noStateMutExprE, Bool.and_eq_true] at h ⊢
      exact ⟨pureE_of_noStateMut h.1, pureE_of_noStateMut h.2⟩

/-! ## Answerer-fold helpers -/

theorem runAns_bind_ok {α β : Type} {ans : Answerer} {t : SolI α} {f : α → SolI β} {b : β}
    (h : runAns ans (t >>= f) = .ok b) : ∃ a, runAns ans t = .ok a ∧ runAns ans (f a) = .ok b := by
  rw [runAns_bind] at h; split at h
  · rename_i a ha; exact ⟨a, ha, h⟩
  · cases h

theorem runAns_liftM_ok {α : Type} {ans : Answerer} {e : Except RevertData α} {x : α}
    (h : runAns ans (liftM e : SolI α) = .ok x) : e = .ok x := by
  cases e with
  | error _ => cases h
  | ok _ => cases h; rfl

theorem runAns_caught_elim {α : Type} {ans : Answerer} {t : SolI α} {a : α}
    (h : runAns ans t.caught = .ok (.ok a)) : runAns ans t = .ok a := by
  induction t with
  | done r =>
      cases r with
      | ok _ => cases h; rfl
      | error e => cases e <;> (revert h; intro hc; cases hc)
  | request q k ih => exact ih (ans q) h

/-! ## Runtime preservation under any answerer -/

private theorem castOp_eqA {ctx : Context} {ans : Answerer} {rt rt' : Runtime} {kind : CastKind}
    {target : Nat} {val v : Value} (h : runAns ans ((match kind with
      | .uintCast => do let c ← uintCast? target val; pure (c, rt)
      | .intCast => do let c ← intCast? target val; pure (c, rt)
      | .uintCleanup => do let c ← uintCleanup? ctx.checked target val; pure (c, rt)
      | .intCleanup => do let c ← intCleanup? ctx.checked target val; pure (c, rt)
      | .fixedBytes s => do let w ← val.expectWord; let c ← fixedBytesCast? target s w; pure (c, rt)
      | .fixedBytesFromBytes => match val.asBytes? with
        | some bs => do let c ← fixedBytesFromBytes? target bs; pure (c, rt)
        | none => throw <| SolidityFailure.revert RevertData.typeMismatch) : SolI (Value × Runtime)) =
        .ok (v, rt')) : rt' = rt := by
  cases kind <;> dsimp only at h
  · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
  · obtain ⟨_, _, h3⟩ := runAns_bind_ok h; obtain ⟨_, _, hp⟩ := runAns_bind_ok h3; cases hp; rfl
  · split at h
    · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
    · cases h

private def EvA (ctx : Context) (k : Nat) : Prop :=
  ∀ ans rt rt' e v, pureE e = true → runAns ans (Expr.evalFuel k ctx rt e) = .ok (v, rt') → rt' = rt

private def RvA (ctx : Context) (k : Nat) : Prop :=
  ∀ ans rt rt' e rlv, noStateMutExprE e = true →
    runAns ans (Expr.resolveLValueFuel k ctx rt e) = .ok (rlv, rt') → rt' = rt

private def LsA (ctx : Context) (k : Nat) : Prop :=
  ∀ ans rt rt' es vs, pureEs es = true → runAns ans (Expr.evalListFuel k ctx rt es) = .ok (vs, rt') → rt' = rt

private theorem var_evalA {ctx : Context} {ans : Answerer} {k : Nat} {rt rt' : Runtime} {x : String}
    {v : Value} (h : runAns ans (Expr.evalFuel (k + 1) ctx rt (.var x)) = .ok (v, rt')) : rt' = rt := by
  simp only [Expr.evalFuel] at h; split at h
  · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
  · split at h
    · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
    · cases h

private theorem resolve_stepA {ctx : Context} {k : Nat} (ihE : EvA ctx k) (ihR : RvA ctx k) :
    RvA ctx (k + 1) := by
  intro ans rt rt' e rlv hm h
  cases e with
  | var _ =>
      rw [Expr.resolveLValueFuel] at h
      split at h
      · cases h; rfl
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h
  | index a b =>
      simp only [noStateMutExprE, Bool.and_eq_true] at hm; rw [Expr.resolveLValueFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := ihR ans rt r1 a _ hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2
      have hr2 := ihE ans rt r2 b _ (pureE_of_noStateMut hm.2) h3; subst r2
      split at h4 <;> (try cases h4; rfl)
      obtain ⟨_, _, h5⟩ := runAns_bind_ok h4; obtain ⟨_, _, h6⟩ := runAns_bind_ok h5; cases h6; rfl
  | word _ | self | caller | unary _ _ | castOp _ _ _ | binary _ _ _ =>
      simp only [Expr.resolveLValueFuel] at h; cases h
  | _ => simp [noStateMutExprE] at hm

private theorem evalList2A {ctx : Context} {ans : Answerer} {k : Nat} {rt r1 : Runtime}
    {a b : CExpr} {vs : List Value} (ha : pureE a = true) (hb : pureE b = true)
    (ihE1 : ∀ k' < k, EvA ctx k')
    (h1 : runAns ans (Expr.evalListFuel k ctx rt [a, b]) = .ok (vs, r1)) : r1 = rt := by
  cases k with
  | zero => rw [Expr.evalListFuel] at h1; cases h1
  | succ k' =>
      rw [Expr.evalListFuel] at h1; dsimp only at h1
      obtain ⟨⟨_, ra⟩, ha1, ha2⟩ := runAns_bind_ok h1
      have hra := ihE1 k' (Nat.lt_succ_self _) ans rt ra a _ ha ha1; subst ra
      obtain ⟨⟨_, rb'⟩, hb1, hb2⟩ := runAns_bind_ok ha2; cases hb2
      cases k' with
      | zero => rw [Expr.evalListFuel] at hb1; cases hb1
      | succ k'' =>
          rw [Expr.evalListFuel] at hb1; dsimp only at hb1
          obtain ⟨⟨_, rc⟩, hc1, hc2⟩ := runAns_bind_ok hb1
          have hrc := ihE1 k'' (by omega) ans rt rc b _ hb hc1; subst rc
          obtain ⟨⟨_, rd⟩, hd1, hd2⟩ := runAns_bind_ok hc2; cases hd2
          cases k'' with
          | zero => rw [Expr.evalListFuel] at hd1; cases hd1
          | succ _ => simp [Expr.evalListFuel] at hd1; cases hd1; rfl

private theorem index_evalA {ctx : Context} {ans : Answerer} {k : Nat} {rt rt' : Runtime}
    {a b : CExpr} {v : Value} (ha : noStateMutExprE a = true) (hb : noStateMutExprE b = true)
    (ihR : RvA ctx k) (ihE : EvA ctx k) (ihE1 : ∀ k' < k, EvA ctx k')
    (h : runAns ans (Expr.evalFuel (k + 1) ctx rt (.index a b)) = .ok (v, rt')) : rt' = rt := by
  have ha' := pureE_of_noStateMut ha; have hb' := pureE_of_noStateMut hb
  simp only [Expr.evalFuel] at h
  split at h
  · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
    have hr1 := ihR ans rt r1 a _ ha h1; subst r1
    split at h2 <;> try cases h2
    obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2; obtain ⟨_, _, hp⟩ := runAns_bind_ok h4; cases hp
    exact ihE ans rt r2 b _ hb' h3
  · split at h
    · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; obtain ⟨_, _, hp⟩ := runAns_bind_ok h2; cases hp
      exact ihR ans rt r1 (.index a b) _ (by simp [noStateMutExprE, ha, hb]) h1
    · split at h
      · split at h
        · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; obtain ⟨_, _, hp⟩ := runAns_bind_ok h2; cases hp
          exact ihE ans rt r1 b _ hb' h1
        · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; split at h2 <;> try cases h2
          obtain ⟨_, _, h3⟩ := runAns_bind_ok h2; obtain ⟨_, _, h4⟩ := runAns_bind_ok h3
          obtain ⟨_, _, h5⟩ := runAns_bind_ok h4; obtain ⟨_, _, hp⟩ := runAns_bind_ok h5; cases hp
          exact evalList2A ha' hb' ihE1 h1
      · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; split at h2 <;> try cases h2
        obtain ⟨_, _, h3⟩ := runAns_bind_ok h2; obtain ⟨_, _, h4⟩ := runAns_bind_ok h3
        obtain ⟨_, _, h5⟩ := runAns_bind_ok h4; obtain ⟨_, _, hp⟩ := runAns_bind_ok h5; cases hp
        exact evalList2A ha' hb' ihE1 h1

private theorem binary_evalA {ctx : Context} {ans : Answerer} {k : Nat} {rt rt' : Runtime}
    {op : BinaryOp} {a b : CExpr} {v : Value} (ha : pureE a = true) (hb : pureE b = true)
    (ihE : EvA ctx k) (h : runAns ans (Expr.evalFuel (k + 1) ctx rt (.binary op a b)) = .ok (v, rt')) :
    rt' = rt := by
  cases op with
  | boolAnd =>
      rw [Expr.evalFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := ihE ans rt r1 a _ ha h1; subst r1
      obtain ⟨_, _, h3⟩ := runAns_bind_ok h2; split at h3
      · obtain ⟨⟨_, r2⟩, h4, h5⟩ := runAns_bind_ok h3; obtain ⟨_, _, hp⟩ := runAns_bind_ok h5; cases hp
        exact ihE ans rt r2 b _ hb h4
      · cases h3; rfl
  | boolOr =>
      rw [Expr.evalFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := ihE ans rt r1 a _ ha h1; subst r1
      obtain ⟨_, _, h3⟩ := runAns_bind_ok h2; split at h3
      · cases h3; rfl
      · obtain ⟨⟨_, r2⟩, h4, h5⟩ := runAns_bind_ok h3; obtain ⟨_, _, hp⟩ := runAns_bind_ok h5; cases hp
        exact ihE ans rt r2 b _ hb h4
  | _ =>
      rw [Expr.evalFuel] at h; dsimp only at h
      · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2
        obtain ⟨_, h4', h5⟩ := runAns_bind_ok h4; cases h4'; obtain ⟨_, _, hp⟩ := runAns_bind_ok h5; cases hp
        have hr1 := ihE ans rt r1 b _ hb h1; subst r1; exact ihE ans rt r2 a _ ha h3
      all_goals (intro hc; cases hc)

private theorem eval_stepA {ctx : Context} {k : Nat} (ihE : EvA ctx k) (ihR : RvA ctx k) (ihL : LsA ctx k)
    (ihE1 : ∀ k' < k, EvA ctx k') : EvA ctx (k + 1) := by
  intro ans rt rt' e v hm h
  cases e with
  | env _ =>
      simp only [Expr.evalFuel] at h; split at h
      · obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl
      · cases h; rfl
  | unary _ a =>
      simp only [pureE] at hm; simp only [Expr.evalFuel] at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; obtain ⟨_, _, hp⟩ := runAns_bind_ok h2; cases hp
      exact ihE ans rt r1 a _ hm h1
  | castOp _ _ a =>
      simp only [pureE] at hm; simp only [Expr.evalFuel] at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
      have hr1 := ihE ans rt r1 a _ hm h1; subst r1; exact castOp_eqA h2
  | binary _ a b => simp only [pureE, Bool.and_eq_true] at hm; exact binary_evalA hm.1 hm.2 ihE h
  | ternary c t f =>
      simp only [pureE, Bool.and_eq_true] at hm
      rw [Expr.evalFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := ihE ans rt r1 c _ hm.1.1 h1; subst r1
      obtain ⟨_, _, h3⟩ := runAns_bind_ok h2
      split at h3
      · exact ihE ans rt rt' t _ hm.1.2 h3
      · exact ihE ans rt rt' f _ hm.2 h3
  | encode _ sel _ _ _ =>
      simp only [Expr.evalFuel] at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
      have hr1 := ihL ans rt r1 _ _ (by cases sel <;> simpa [pureE, pureEs] using hm) h1; subst r1
      dsimp only at h2
      repeat' (first | (cases h2; rfl) | (obtain ⟨_, _, h2⟩ := runAns_bind_ok h2) | (split at h2) | (cases h2))
  | word _ | self | caller => simp [Expr.evalFuel] at h; cases h; rfl
  | storageRead mode _ idxs =>
      cases mode <;> cases idxs <;> try (simp [pureE] at hm; done)
      all_goals (simp only [Expr.evalFuel] at h; obtain ⟨_, _, hp⟩ := runAns_bind_ok h; cases hp; rfl)
  | var _ => exact var_evalA h
  | index a b =>
      simp only [pureE, Bool.and_eq_true] at hm
      exact index_evalA hm.1 hm.2 ihR ihE ihE1 h
  | _ => simp [pureE] at hm

private theorem list_stepA {ctx : Context} {k : Nat} (ihE : EvA ctx k) (ihL : LsA ctx k) : LsA ctx (k + 1) := by
  intro ans rt rt' es vs hm h
  cases es with
  | nil => simp [Expr.evalListFuel] at h; cases h; rfl
  | cons e es =>
      simp only [pureEs, Bool.and_eq_true] at hm
      rw [Expr.evalListFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := ihE ans rt r1 e _ hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2; cases h4
      exact ihL ans rt r2 es _ hm.2 h3

private theorem allA (ctx : Context) : ∀ k, (∀ j ≤ k, EvA ctx j) ∧ RvA ctx k ∧ LsA ctx k
  | 0 => ⟨fun j hj => (by cases Nat.eq_zero_of_le_zero hj; intro _ _ _ _ _ _ h; cases h),
          (by intro _ _ _ _ _ _ h; rw [Expr.resolveLValueFuel] at h; cases h),
          (by intro _ _ _ _ _ _ h; cases h)⟩
  | k + 1 =>
      let ih := allA ctx k
      have hE : EvA ctx (k + 1) := eval_stepA (ih.1 k (le_refl _)) ih.2.1 ih.2.2 (fun j hj => ih.1 j (by omega))
      ⟨fun j hj => (by
          rcases Nat.lt_or_ge j (k + 1) with hlt | _
          · exact ih.1 j (by omega)
          · exact (show j = k + 1 by omega) ▸ hE),
       resolve_stepA (ih.1 k (le_refl _)) ih.2.1, list_stepA (ih.1 k (le_refl _)) ih.2.2⟩

theorem evalFuelA {ans : Answerer} {fuel : Nat} {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : pureE e = true) (h : runAns ans (Expr.evalFuel fuel ctx rt e) = .ok (v, rt')) : rt' = rt :=
  (allA ctx fuel).1 fuel (le_refl _) ans rt rt' e v hm h

theorem evalListFuelA {ans : Answerer} {fuel : Nat} {ctx : Context} {rt rt' : Runtime} {es : List CExpr}
    {vs : List Value} (hm : es.all pureE = true)
    (h : runAns ans (Expr.evalListFuel fuel ctx rt es) = .ok (vs, rt')) : rt' = rt :=
  (allA ctx fuel).2.2 ans rt rt' es vs (by rw [pureEs_all]; exact hm) h

theorem resolveFuelA {ans : Answerer} {fuel : Nat} {ctx : Context} {rt rt' : Runtime} {e : CExpr}
    {rlv : ResolvedLValue} (hm : noStateMutExprE e = true)
    (h : runAns ans (Expr.resolveLValueFuel fuel ctx rt e) = .ok (rlv, rt')) : rt' = rt :=
  (allA ctx fuel).2.1 ans rt rt' e rlv hm h

/-! ## Context folds, reference-preserving, return lists, ref-arg lists -/

theorem runFromContext_to_runAns {α : Type} {ctx : Context} (t : SolI α) :
    ∀ (fuel : Nat) {a : α}, SolI.runFromContext fuel ctx t = .ok a → runAns (contextAnswer ctx) t = .ok a := by
  induction t with
  | done r => intro fuel a h; simpa [SolI.runFromContext, runAns] using h
  | request q k ih =>
      intro fuel a h
      cases fuel with
      | zero => simp [SolI.runFromContext] at h
      | succ f => simp only [SolI.runFromContext] at h; exact ih _ f h

theorem foldExpr_to_runAns {α : Type} {fuel : Nat} {ctx : Context} {t : SolI α} {a : α}
    (h : SolI.foldExpr fuel ctx t = .ok a) : runAns (contextAnswer ctx) t = .ok a := by
  unfold SolI.foldExpr at h
  split at h
  · rename_i v hv; cases h; exact runFromContext_to_runAns t fuel hv
  · cases h
  · cases h

theorem byCtx_pureE {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value} (hm : pureE e = true)
    (h : e.evalWithRuntimeByContext ctx rt = .ok (v, rt')) : rt' = rt :=
  evalFuelA hm (foldExpr_to_runAns h)

theorem mrovA (ctx : Context) (ans : Answerer) : ∀ (fuel : Nat) {rt rt' : Runtime} {e : CExpr}
    {a : Option Nat} {b : Option Value}, pureE e = true →
    runAns ans (Expr.memoryRefOrValueFuel fuel ctx rt e) = .ok (a, b, rt') → rt' = rt
  | 0, _, _, _, _, _, _, h => by rw [Expr.memoryRefOrValueFuel] at h; cases h
  | fuel + 1, rt, rt', e, a, b, hm, h => by
      cases e <;> simp only [Expr.memoryRefOrValueFuel] at h
      case var =>
          split at h
          · cases h; rfl
          · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; cases h2; exact evalFuelA hm h1
      case ternary c t f =>
          simp only [pureE, Bool.and_eq_true] at hm
          obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
          have hr1 := evalFuelA hm.1.1 h1; subst r1
          obtain ⟨_, _, h3⟩ := runAns_bind_ok h2
          exact mrovA ctx ans fuel (by split <;> first | exact hm.1.2 | exact hm.2) h3
      case index a' b' =>
          have hb : pureE a' = true ∧ pureE b' = true := by
            simp only [pureE, Bool.and_eq_true] at hm; exact ⟨pureE_of_noStateMut hm.1, pureE_of_noStateMut hm.2⟩
          split at h
          · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; cases h2; exact evalFuelA hm h1
          · obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; have hr1 := evalFuelA hb.1 h1; subst r1
            obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2; have hr2 := evalFuelA hb.2 h3; subst r2
            have hE := runAns_liftM_ok h4; simp only [bind, Except.bind] at hE
            repeat' (first | (cases hE; rfl) | (split at hE) | (cases hE))
      all_goals first
          | (simp [pureE] at hm; done)
          | (obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h; cases h2; exact evalFuelA hm h1)

theorem evalMemRefA {ctx : Context} {ans : Answerer} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : pureE e = true) (h : runAns ans (Expr.evalMemoryRefPreserving ctx rt e) = .ok (v, rt')) :
    rt' = rt := by
  unfold Expr.evalMemoryRefPreserving at h
  obtain ⟨⟨a, b, r1⟩, h1, h2⟩ := runAns_bind_ok h
  have hr1 := mrovA ctx ans _ hm h1; subst r1
  rcases a with _ | _ <;> rcases b with _ | _ <;> dsimp only at h2
  · exact evalFuelA hm h2
  all_goals (cases h2; rfl)

theorem evalReturnListA (ctx : Context) (ans : Answerer) : ∀ (fuel : Nat) {rt rt' : Runtime}
    {es : List CExpr} {vs : List Value}, es.all pureE = true →
    runAns ans (Expr.evalReturnListFuel fuel ctx rt es) = .ok (vs, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by rw [Expr.evalReturnListFuel.eq_def] at h; cases h
  | fuel + 1, rt, rt', es, vs, hm, h => by
      rw [Expr.evalReturnListFuel.eq_def] at h; dsimp only at h
      cases es with
      | nil => cases h; rfl
      | cons e es =>
          simp only [List.all_cons, Bool.and_eq_true] at hm
          obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
          have hr1 : r1 = rt := by
            unfold Expr.evalReturnValue at h1
            split at h1
            · split at h1
              · cases h1; rfl
              · exact evalFuelA hm.1 h1
            · exact evalFuelA hm.1 h1
          subst r1
          obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2; cases h4
          exact evalReturnListA ctx ans fuel hm.2 h3

theorem evalRefArgA {ctx : Context} {ans : Answerer} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : noStateMutExprE e = true) (h : runAns ans (Expr.evalRefArg ctx rt e) = .ok (v, rt')) :
    rt' = rt := by
  cases e with
  | var _ =>
      simp only [Expr.evalRefArg] at h; split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · exact evalFuelA (e := .var _) rfl h
  | _ => exact evalFuelA (pureE_of_noStateMut hm) h

theorem evalRefArgListA {ctx : Context} {ans : Answerer} :
    ∀ (fuel : Nat) (args : List CExpr) {rt rt' : Runtime} {vs : List Value},
      args.all noStateMutExprE = true →
      runAns ans (Expr.evalRefArgListFuel fuel ctx rt args) = .ok (vs, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by rw [Expr.evalRefArgListFuel] at h; cases h
  | _ + 1, [], _, _, _, _, h => by rw [Expr.evalRefArgListFuel] at h; cases h; rfl
  | k + 1, e :: es, rt, rt', _, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm
      rw [Expr.evalRefArgListFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := runAns_bind_ok h
      have hr1 := evalRefArgA hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := runAns_bind_ok h2; cases h4
      exact evalRefArgListA k es hm.2 h3

end VscExt
