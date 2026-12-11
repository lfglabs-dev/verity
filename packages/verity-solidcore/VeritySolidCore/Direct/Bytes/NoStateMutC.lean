import VeritySolidCore.Direct.Bytes.DirectEJudgments

/-!
# Soundness of `noStateMutCStmtE` (`NoStateMutC`)

Proves `stmtEvals_noStateMutE`: any SolidCore statement accepted by `noStateMutCStmtE` leaves
`rt.state` unchanged on `.normal` and `.returned` outcomes. Used by `CertFnE` to lift arbitrary
read-only `StC` prefixes (such as `caller != authority()` in `setAuthority`) via `stmtOK_to_readOKA`.
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (Interaction)

set_option autoImplicit false

/-- A value that is neither a `storageRef` nor a `storageSlotRef` (including under `abiLazy`). -/
def NotStorageRefVal : Value → Prop
  | .storageRef _ | .storageSlotRef _ _ => False
  | .abiLazy _ inner => NotStorageRefVal inner
  | _ => True

/-- No frame in `locs` binds any `noAlias` variable to a storage reference. -/
def NoStorageAliasIn (noAlias : String → Prop) (locs : LocalEnv) : Prop :=
  ∀ f ∈ locs, ∀ kv ∈ f, noAlias kv.1 → NotStorageRefVal kv.2

/-- Outcome predicate: normal and returned outcomes preserve `rt.state` and `NoStorageAliasIn`. -/
def ResKeepsState (st : State) (noAlias : String → Prop) : Result → Prop
  | .normal rt' | .returned rt' _ => rt'.state = st ∧ NoStorageAliasIn noAlias rt'.locals
  | _ => True

/-! ## `SolI` pure-bind & `Runtime` local-mutation helpers -/

theorem solI_bind_eq_pure {α β : Type} {t : SolI α} {f : α → SolI β} {b : β}
    (h : (t >>= f) = pure b) : ∃ a, t = pure a ∧ f a = pure b := by
  cases t with
  | done r => cases r with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
  | request _ _ => cases h

theorem solI_caught_eq_pure {α : Type} {t : SolI α} {r : Except RevertData α}
    (h : t.caught = pure r) :
    (∃ a, t = pure a ∧ r = .ok a) ∨ (∃ rd, r = .error rd) := by
  cases t with
  | done d =>
      cases d with
      | ok a =>
          simp only [SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
            Interaction.tryCatch, Functor.map, Interaction.map, Interaction.bind,
            Pure.pure, Interaction.pure, Interaction.done.injEq, Except.ok.injEq] at h
          exact Or.inl ⟨a, rfl, h.symm⟩
      | error f =>
          cases f with
          | revert rd =>
              simp only [SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
                Interaction.tryCatch, Functor.map, Interaction.map, Interaction.bind,
                Pure.pure, Interaction.pure, Interaction.done.injEq, Except.ok.injEq] at h
              exact Or.inr ⟨rd, h.symm⟩
          | outOfFuel =>
              simp only [SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
                Interaction.tryCatch, Functor.map, Interaction.map, Interaction.bind,
                throw, throwThe, MonadExceptOf.throw, Interaction.error,
                Pure.pure, Interaction.pure] at h
              cases h
  | request _ _ =>
      simp only [SolI.caught, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Interaction.tryCatch,
        Functor.map, Interaction.map, Interaction.bind, Pure.pure, Interaction.pure] at h
      cases h

private theorem assignLocalRaw?_state {rt u : Runtime} {x : String} {v : Value}
    (h : rt.assignLocalRaw? x v = some u) : u.state = rt.state := by
  unfold Runtime.assignLocalRaw? at h
  cases h1 : LocalEnv.assign? rt.locals x v <;> rw [h1] at h <;> cases h; rfl

mutual
theorem memoryStoredValue_state (rt : Runtime) (v : Value) :
    (rt.memoryStoredValue v).1.state = rt.state := by
  cases v with
  | fixedArray vs | dynamicArray vs | tuple vs =>
      simp only [Runtime.memoryStoredValue]; exact memoryStoredValues_state rt vs
  | _ => simp [Runtime.memoryStoredValue]

private theorem memoryStoredValues_state (rt : Runtime) (vs : List Value) :
    (rt.memoryStoredValues vs).1.state = rt.state := by
  cases vs with
  | nil => rfl
  | cons v vs =>
      simp only [Runtime.memoryStoredValues]; split_ifs
      · exact (memoryStoredValues_state _ vs).trans (by simp [Runtime.allocMemory, memoryStoredValue_state])
      · exact memoryStoredValues_state rt vs
end

theorem assignLocal?_state {rt u : Runtime} {x : String} {v : Value}
    (h : rt.assignLocal? x v = some u) : u.state = rt.state := by
  unfold Runtime.assignLocal? at h
  split at h <;> (try cases h)
  · split at h <;> (try cases h)
    · exact assignLocalRaw?_state h
    · split at h <;> (try cases h)
      have h1 := assignLocalRaw?_state h
      simpa [Runtime.allocMemory, memoryStoredValue_state] using h1
  · split at h <;> (try cases h); exact assignLocalRaw?_state h

private theorem assignStorageRefValue?_state {rt u : Runtime} {x : String} {v : Value}
    (h : rt.assignStorageRefValue? x v = some u) : u.state = rt.state := by
  unfold Runtime.assignStorageRefValue? at h
  split at h <;> (try cases h) <;> exact assignLocalRaw?_state h

private theorem assignLocalRefAware?_state {rt u : Runtime} {x : String} {v : Value}
    (h : rt.assignLocalRefAware? x v = some u) : u.state = rt.state := by
  unfold Runtime.assignLocalRefAware? at h
  split at h <;> first | exact assignStorageRefValue?_state h | exact assignLocal?_state h

theorem assignNamedValues?_state : ∀ (names : List String) (vs : List Value)
    {rt u : Runtime}, rt.assignNamedValues? names vs = some u → u.state = rt.state
  | [], [], _, _, h => by simp [Runtime.assignNamedValues?] at h; cases h; rfl
  | n :: ns, v :: vs, rt, u, h => by
      simp only [Runtime.assignNamedValues?] at h
      cases h1 : rt.assignLocal? n v with
      | none => rw [h1] at h; cases h
      | some r1 => rw [h1] at h; exact (assignNamedValues?_state ns vs h).trans (assignLocal?_state h1)
  | [], _ :: _, _, _, h => by simp [Runtime.assignNamedValues?] at h
  | _ :: _, [], _, _, h => by simp [Runtime.assignNamedValues?] at h

theorem assignNamedValuesRef?_state : ∀ (ns : List String) (ws : List Value)
    {a b : Runtime}, a.assignNamedValuesRef? ns ws = some b → b.state = a.state
  | [], [], _, _, hb => by simp [Runtime.assignNamedValuesRef?] at hb; cases hb; rfl
  | n :: ns, w :: ws, a, b, hb => by
      simp only [Runtime.assignNamedValuesRef?] at hb
      cases h1 : a.assignLocalRefAware? n w with
      | none => rw [h1] at hb; cases hb
      | some r1 => rw [h1] at hb; exact (assignNamedValuesRef?_state ns ws hb).trans (assignLocalRefAware?_state h1)
  | [], _ :: _, _, _, hb => by simp [Runtime.assignNamedValuesRef?] at hb
  | _ :: _, [], _, _, hb => by simp [Runtime.assignNamedValuesRef?] at hb

/-! ## Pure expressions leave `Runtime` completely unchanged -/

/-- Minimal pure `Expr` fragment (never mutates `Runtime`). -/
def noStateMutExprE : CExpr → Bool
  | .word _ | .var _ | .self | .caller => true
  | .index a b => noStateMutExprE a && noStateMutExprE b
  | .unary _ a | .castOp _ _ a => noStateMutExprE a
  | .binary _ a b => noStateMutExprE a && noStateMutExprE b
  | _ => false

private theorem resolveLValueVar_eq {fuel : Nat} {ctx : Context} {rt rt' : Runtime}
    {x : String} {rlv : ResolvedLValue}
    (h : Expr.resolveLValueFuel fuel ctx rt (.var x) = pure (rlv, rt')) : rt' = rt := by
  cases fuel with
  | zero => rw [Expr.resolveLValueFuel] at h; cases h
  | succ k =>
      rw [Expr.resolveLValueFuel] at h
      split at h
      · cases h; rfl
      · cases h; rfl
      · split at h
        · cases h; rfl
        · cases h

private theorem exprEvalFuel_word_eq {fuel : Nat} {ctx : Context} {rt rt' : Runtime}
    {w : Word} {v : Value} (h : Expr.evalFuel fuel ctx rt (.word w) = pure (v, rt')) : rt' = rt := by
  cases fuel with | zero => cases h | succ _ => simp [Expr.evalFuel] at h; cases h; rfl

private theorem exprEvalFuel_var_eq {fuel : Nat} {ctx : Context} {rt rt' : Runtime}
    {x : String} {v : Value} (h : Expr.evalFuel fuel ctx rt (.var x) = pure (v, rt')) : rt' = rt := by
  cases fuel with
  | zero => cases h
  | succ _ =>
      simp only [Expr.evalFuel] at h; split at h
      · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
      · split at h
        · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
        · cases h

private theorem castOp_pure_eq {ctx : Context} {rt rt' : Runtime} {kind : CastKind} {target : Nat}
    {val v : Value} (h : ((match kind with
      | .uintCast => do let c ← uintCast? target val; pure (c, rt)
      | .intCast => do let c ← intCast? target val; pure (c, rt)
      | .uintCleanup => do let c ← uintCleanup? ctx.checked target val; pure (c, rt)
      | .intCleanup => do let c ← intCleanup? ctx.checked target val; pure (c, rt)
      | .fixedBytes s => do let w ← val.expectWord; let c ← fixedBytesCast? target s w; pure (c, rt)
      | .fixedBytesFromBytes => match val.asBytes? with
        | some bs => do let c ← fixedBytesFromBytes? target bs; pure (c, rt)
        | none => throw <| SolidityFailure.revert RevertData.typeMismatch) : SolI (Value × Runtime)) = pure (v, rt')) : rt' = rt := by
  cases kind <;> dsimp only at h
  · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
  · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
  · obtain ⟨_, _, h3⟩ := solI_bind_eq_pure h; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h3; cases hp; rfl
  · split at h
    · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
    · cases h

private theorem evalList2_eq {k : Nat} {ctx : Context} {rt r1 : Runtime}
    {a b : CExpr} {vs : List Value} (ha : noStateMutExprE a = true) (hb : noStateMutExprE b = true)
    (ihE1 : ∀ k' < k, ∀ rt rt' e v, noStateMutExprE e = true → Expr.evalFuel k' ctx rt e = pure (v, rt') → rt' = rt)
    (h1 : Expr.evalListFuel k ctx rt [a, b] = pure (vs, r1)) : r1 = rt := by
  cases k with
  | zero => rw [Expr.evalListFuel] at h1; cases h1
  | succ k' =>
      rw [Expr.evalListFuel] at h1; dsimp only at h1
      obtain ⟨⟨_, ra⟩, ha1, ha2⟩ := solI_bind_eq_pure h1
      have hra := ihE1 k' (Nat.lt_succ_self _) rt ra a _ ha ha1; subst ra
      obtain ⟨⟨_, rb⟩, hb1, hb2⟩ := solI_bind_eq_pure ha2; cases hb2
      cases k' with
      | zero => rw [Expr.evalListFuel] at hb1; cases hb1
      | succ k'' =>
          rw [Expr.evalListFuel] at hb1; dsimp only at hb1
          obtain ⟨⟨_, rc⟩, hc1, hc2⟩ := solI_bind_eq_pure hb1
          have hrc := ihE1 k'' (by omega) rt rc b _ hb hc1; subst rc
          obtain ⟨⟨_, rd⟩, hd1, hd2⟩ := solI_bind_eq_pure hc2; cases hd2
          cases k'' with | zero => rw [Expr.evalListFuel] at hd1; cases hd1 | succ _ => simp [Expr.evalListFuel] at hd1; cases hd1; rfl

private theorem exprEvalFuel_index_step {k : Nat} {ctx : Context} {rt rt' : Runtime}
    {a b : CExpr} {v : Value} (ha : noStateMutExprE a = true) (hb : noStateMutExprE b = true)
    (ihR : ∀ rt rt' e rlv, noStateMutExprE e = true → Expr.resolveLValueFuel k ctx rt e = pure (rlv, rt') → rt' = rt)
    (ihE : ∀ rt rt' e v, noStateMutExprE e = true → Expr.evalFuel k ctx rt e = pure (v, rt') → rt' = rt)
    (ihE1 : ∀ k' < k, ∀ rt rt' e v, noStateMutExprE e = true → Expr.evalFuel k' ctx rt e = pure (v, rt') → rt' = rt)
    (h : Expr.evalFuel (k + 1) ctx rt (.index a b) = pure (v, rt')) : rt' = rt := by
  simp only [Expr.evalFuel] at h
  split at h
  · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
    have hr1 := ihR rt r1 a _ ha h1; subst r1
    split at h2 <;> try cases h2
    obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h4; cases hp
    exact ihE rt r2 b _ hb h3
  · split at h
    · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h2; cases hp
      exact ihR rt r1 (.index a b) _ (by simp [noStateMutExprE, ha, hb]) h1
    · split at h
      · split at h
        · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h2; cases hp
          exact ihE rt r1 b _ hb h1
        · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; split at h2 <;> try cases h2
          obtain ⟨_, _, h3⟩ := solI_bind_eq_pure h2; obtain ⟨_, _, h4⟩ := solI_bind_eq_pure h3
          obtain ⟨_, _, h5⟩ := solI_bind_eq_pure h4; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h5; cases hp
          exact evalList2_eq ha hb ihE1 h1
      · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; split at h2 <;> try cases h2
        obtain ⟨_, _, h3⟩ := solI_bind_eq_pure h2; obtain ⟨_, _, h4⟩ := solI_bind_eq_pure h3
        obtain ⟨_, _, h5⟩ := solI_bind_eq_pure h4; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h5; cases hp
        exact evalList2_eq ha hb ihE1 h1

private theorem binary_evalFuel_eq {ctx : Context} {k' : Nat} {rt rt' : Runtime}
    {op : SolidCore.Solidity.Source.BinaryOp} {a b : CExpr} {v : Value}
    (hm : noStateMutExprE (.binary op a b) = true)
    (ihE : ∀ rt rt' e v, noStateMutExprE e = true → Expr.evalFuel k' ctx rt e = pure (v, rt') → rt' = rt)
    (h : Expr.evalFuel (k' + 1) ctx rt (.binary op a b) = pure (v, rt')) : rt' = rt := by
  cases op with
  | boolAnd =>
      simp only [noStateMutExprE, Bool.and_eq_true] at hm; rw [Expr.evalFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; have hr1 := ihE rt r1 a _ hm.1 h1; subst r1
      obtain ⟨_, _, h3⟩ := solI_bind_eq_pure h2; split at h3
      · obtain ⟨⟨_, r2⟩, h4, h5⟩ := solI_bind_eq_pure h3; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h5; cases hp
        exact ihE rt r2 b _ hm.2 h4
      · cases h3; rfl
  | boolOr =>
      simp only [noStateMutExprE, Bool.and_eq_true] at hm; rw [Expr.evalFuel] at h; dsimp only at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; have hr1 := ihE rt r1 a _ hm.1 h1; subst r1
      obtain ⟨_, _, h3⟩ := solI_bind_eq_pure h2; split at h3
      · cases h3; rfl
      · obtain ⟨⟨_, r2⟩, h4, h5⟩ := solI_bind_eq_pure h3; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h5; cases hp
        exact ihE rt r2 b _ hm.2 h4
  | _ =>
      simp only [noStateMutExprE, Bool.and_eq_true] at hm; rw [Expr.evalFuel] at h; dsimp only at h
      · obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2
        obtain ⟨_, h4', h5⟩ := solI_bind_eq_pure h4; cases h4'; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h5; cases hp
        have hr1 := ihE rt r1 b _ hm.2 h1; subst r1; exact ihE rt r2 a _ hm.1 h3
      all_goals (intro hc; cases hc)

private theorem exprAndLValueFuel_eq (ctx : Context) : ∀ (fuel : Nat),
    (∀ k ≤ fuel, ∀ rt rt' e rlv, noStateMutExprE e = true → Expr.resolveLValueFuel k ctx rt e = pure (rlv, rt') → rt' = rt) ∧
    (∀ k ≤ fuel, ∀ rt rt' e v, noStateMutExprE e = true → Expr.evalFuel k ctx rt e = pure (v, rt') → rt' = rt)
  | 0 => ⟨fun k hk _ _ _ _ _ h => (by cases (Nat.eq_zero_of_le_zero hk); rw [Expr.resolveLValueFuel] at h; cases h),
          fun k hk _ _ _ _ _ h => (by cases (Nat.eq_zero_of_le_zero hk); cases h)⟩
  | fuel + 1 => by
      obtain ⟨ihR, ihE⟩ := exprAndLValueFuel_eq ctx fuel
      refine ⟨fun k hk rt rt' e rlv hm h => ?_, fun k hk rt rt' e v hm h => ?_⟩
      · cases k with
        | zero => rw [Expr.resolveLValueFuel] at h; cases h
        | succ k' =>
            have hk' : k' ≤ fuel := Nat.le_of_succ_le_succ hk
            cases e with
            | var _ => exact resolveLValueVar_eq h
            | index a b =>
                simp only [noStateMutExprE, Bool.and_eq_true] at hm; rw [Expr.resolveLValueFuel] at h; dsimp only at h
                obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; have hr1 := ihR k' hk' rt r1 a _ hm.1 h1; subst r1
                obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; have hr2 := ihE k' hk' rt r2 b _ hm.2 h3; subst r2
                split at h4 <;> (try cases h4; rfl)
                obtain ⟨_, _, h5⟩ := solI_bind_eq_pure h4; obtain ⟨_, _, h6⟩ := solI_bind_eq_pure h5; cases h6; rfl
            | word _ | self | caller | unary _ _ | castOp _ _ _ | binary _ _ _ => simp only [Expr.resolveLValueFuel] at h; cases h
            | _ => simp [noStateMutExprE] at hm
      · cases k with
        | zero => cases h
        | succ k' =>
            have hk' : k' ≤ fuel := Nat.le_of_succ_le_succ hk
            cases e with
            | word _ | self | caller => simp [Expr.evalFuel] at h; cases h; rfl
            | var _ => exact exprEvalFuel_var_eq h
            | index a b =>
                simp only [noStateMutExprE, Bool.and_eq_true] at hm
                exact exprEvalFuel_index_step hm.1 hm.2 (ihR k' hk') (ihE k' hk') (fun j hj => ihE j (by omega)) h
            | unary _ a =>
                simp only [noStateMutExprE] at hm; simp only [Expr.evalFuel] at h
                obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h; obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h2; cases hp
                exact ihE k' hk' rt r1 a _ hm h1
            | castOp _ _ a =>
                simp only [noStateMutExprE] at hm; simp only [Expr.evalFuel] at h
                obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
                have hr1 := ihE k' hk' rt r1 a _ hm h1; subst r1; exact castOp_pure_eq h2
            | binary _ _ _ => exact binary_evalFuel_eq hm (ihE k' hk') h
            | _ => simp [noStateMutExprE] at hm

theorem resolveLValueFuel_eq (fuel : Nat) (ctx : Context) (rt rt' : Runtime)
    (e : CExpr) (rlv : ResolvedLValue) (hm : noStateMutExprE e = true)
    (h : Expr.resolveLValueFuel fuel ctx rt e = pure (rlv, rt')) : rt' = rt :=
  (exprAndLValueFuel_eq ctx fuel).1 fuel (le_refl _) rt rt' e rlv hm h

theorem exprEvalFuel_eq (fuel : Nat) (ctx : Context) (rt rt' : Runtime)
    (e : CExpr) (v : Value) (hm : noStateMutExprE e = true)
    (h : Expr.evalFuel fuel ctx rt e = pure (v, rt')) : rt' = rt :=
  (exprAndLValueFuel_eq ctx fuel).2 fuel (le_refl _) rt rt' e v hm h

theorem exprEvalListFuel_noStateMutE_eq {ctx : Context} :
    ∀ (fuel : Nat) {rt rt' : Runtime} {es : List CExpr} {vs : List Value},
      es.all noStateMutExprE = true → Expr.evalListFuel fuel ctx rt es = pure (vs, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by cases h
  | _ + 1, _, _, [], _, _, h => by simp [Expr.evalListFuel] at h; cases h; rfl
  | k + 1, rt, rt', e :: es, vs, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm
      rw [Expr.evalListFuel] at h; dsimp only at h
      obtain ⟨⟨v, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
      have hr1 := exprEvalFuel_eq k ctx rt r1 e v hm.1 h1; subst r1
      obtain ⟨⟨ws, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; cases h4
      exact exprEvalListFuel_noStateMutE_eq k hm.2 h3

theorem exprEvalList_noStateMutE_eq {ctx : Context} {rt rt' : Runtime}
    {es : List CExpr} {vs : List Value} (hm : es.all noStateMutExprE = true)
    (h : Expr.evalList ctx rt es = pure (vs, rt')) : rt' = rt :=
  exprEvalListFuel_noStateMutE_eq _ hm h

private theorem evalReturnItem_eq {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : noStateMutExprE e = true)
    (h : Expr.evalReturnValue ctx rt e = pure (v, rt')) : rt' = rt := by
  cases e with
  | var _ =>
      simp only [Expr.evalReturnValue] at h; split at h
      · cases h; rfl
      · exact exprEvalFuel_eq _ ctx rt rt' (.var _) v rfl h
  | _ => exact exprEvalFuel_eq _ ctx rt rt' _ v hm h

theorem evalReturnListFuel_eq {ctx : Context} : ∀ (fuel : Nat) (es : List CExpr)
    (rt rt' : Runtime) (vs : List Value), es.all noStateMutExprE = true →
    Expr.evalReturnListFuel fuel ctx rt es = pure (vs, rt') → rt' = rt
  | 0, [], rt, rt', _, _, h => by rw [Expr.evalReturnListFuel] at h; cases h
  | _ + 1, [], rt, rt', _, _, h => by simp [Expr.evalReturnListFuel] at h; cases h; rfl
  | 0, _ :: _, _, _, _, _, h => by rw [Expr.evalReturnListFuel] at h; cases h
  | k + 1, e :: es, rt, rt', _, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm; simp only [Expr.evalReturnListFuel] at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
      have hr1 := evalReturnItem_eq hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; cases h4
      exact evalReturnListFuel_eq k es rt r2 _ hm.2 h3

/-! ## `noStateMutCStmtE` and its soundness -/

/-- Collect local variable names assigned by `assign (.var x) _` or declared by `varDecl` in a statement. -/
def collectVarAssignsC : CStmt → List String
  | .assign (.var x) _ | .varDecl _ x _ => [x]
  | .block ss => ss.flatMap collectVarAssignsC
  | .ifElse _ t e => collectVarAssignsC t ++ collectVarAssignsC e
  | .captureReturn _ body => collectVarAssignsC body
  | _ => []

/-- Collect storage-alias and return-capture variable names that must stay outside `noAlias`. -/
def collectStorageAliasNamesC : CStmt → List String
  | .storageAlias a _ | .storageAliasFrom a _ | .storageAliasAssignSlot a _ _ | .storageAliasAssignSlotOf a _ _ => [a]
  | .block ss => ss.flatMap collectStorageAliasNamesC
  | .ifElse _ t e => collectStorageAliasNamesC t ++ collectStorageAliasNamesC e
  | .captureReturn outs body => outs ++ collectStorageAliasNamesC body
  | .internalCall outs _ _ => outs
  | _ => []

/-- Callee-local non-storage-alias variable list for `noStateMutCStmtE`. -/
def calleeNoAliasC (storNames immNames : List String) (body : CStmt) : List String :=
  let aliases := collectStorageAliasNamesC body
  (collectVarAssignsC body).filter (fun x => !storNames.contains x && !immNames.contains x && !aliases.contains x)

/-- Read-only SolidCore statement checker: accepts `skip`, `varDecl`, `assign (.var x) e`
    for non-storage/non-immutable/non-alias `x` and pure `e`, `revert`, `requireCustom`,
    `returnValues`, `block`, `ifElse`, `captureReturn`, `internalCall`, and storage-alias
    bindings to names outside `noAlias`. -/
def noStateMutCStmtE (table : FunctionTable) (storNames immNames noAlias : List String) :
    Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip | _ + 1, .revert _ _ | _ + 1, .revertBytes _ => true
  | _ + 1, .requireCustom cond _ args => noStateMutExprE cond && args.all noStateMutExprE
  | _ + 1, .storageAlias a _ | _ + 1, .storageAliasFrom a _
  | _ + 1, .storageAliasAssignSlot a _ _ => !noAlias.contains a
  | _ + 1, .storageAliasAssignSlotOf a e _ => !noAlias.contains a && noStateMutExprE e
  | _ + 1, .varDecl _ _ none => true
  | _ + 1, .varDecl _ _ (some e) => noStateMutExprE e
  | _ + 1, .assign (.var x) e =>
      !storNames.contains x && !immNames.contains x && noAlias.contains x && noStateMutExprE e
  | _ + 1, .returnValues es => es.all noStateMutExprE
  | f + 1, .block ss => ss.all (noStateMutCStmtE table storNames immNames noAlias f)
  | f + 1, .ifElse c t e =>
      noStateMutExprE c && noStateMutCStmtE table storNames immNames noAlias f t &&
      noStateMutCStmtE table storNames immNames noAlias f e
  | f + 1, .captureReturn outs body =>
      outs.all (fun o => !noAlias.contains o) && noStateMutCStmtE table storNames immNames noAlias f body
  | f + 1, .internalCall outs g args =>
      outs.all (fun o => !noAlias.contains o) && args.all noStateMutExprE &&
      match table.lookup? g with
      | some G =>
          let noAliasG := calleeNoAliasC storNames immNames G.body
          G.params.length == args.length &&
          (G.params.zip args).all (fun p => !noAliasG.contains p.1.name ||
            (!p.1.isStorageRef && (match p.1.ty with | .uint256 | .address | .bool => true | _ => false) &&
              match p.2 with | .var x => noAlias.contains x && !storNames.contains x | _ => false)) &&
          G.returns.all (fun b => !noAliasG.contains b.name || !b.isStorageRef) &&
          noStateMutCStmtE table storNames immNames noAliasG f G.body
      | none => false
  | _ + 1, _ => false

/-- Every `assign (.var x) (.var y)` inside a `noStateMutCStmtE` statement keeps `rt.state`. -/
private theorem assignVarVar_state {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {x y : String} {r : Result}
    (hxStor : ctx.storageField? x = none) (hxImm : ctx.immutableField? x = none)
    (hxAlias : rt.lookupStorageBase? x = none)
    (h : Stmt.eval (n + 1) table ctx rt (.assign (.var x) (.var y)) = pure r) :
    match r with | .normal rt' => rt'.state = rt.state | _ => True := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h
  · split at h
    · rename_i u hu; cases h; exact assignLocalRaw?_state hu
    · cases h; trivial
  · obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
    rcases solI_caught_eq_pure h1 with ⟨⟨v, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
    · have hr1 : r1 = rt := by
        split at hev
        · simp only [Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue,
            Expr.memoryRefOrValueFuel, Expr.orderFuel] at hev
          obtain ⟨⟨_, _, ra⟩, ha, hb⟩ := solI_bind_eq_pure hev
          have hra : ra = rt := by
            split at ha
            · cases ha; rfl
            · obtain ⟨⟨_, r0⟩, ha1, ha2⟩ := solI_bind_eq_pure ha; cases ha2
              exact exprEvalFuel_eq _ ctx rt r0 (.var y) _ rfl ha1
          subst ra; dsimp only at hb; split at hb
          · cases hb; rfl
          · cases hb; rfl
          · exact exprEvalFuel_eq _ ctx rt r1 (.var y) v rfl hb
        · exact exprEvalFuel_eq _ ctx rt r1 (.var y) v rfl hev
      subst r1
      obtain ⟨res2, h3, h4⟩ := solI_bind_eq_pure h2
      rcases solI_caught_eq_pure h3 with ⟨⟨rlv, r2⟩, hres, rfl⟩ | ⟨_, rfl⟩
      · simp only [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue,
          Expr.resolveLValueFuel, Expr.orderFuel, hxAlias, hxStor, hxImm] at hres
        split at hres
        · cases hres; dsimp only at h4; split at h4
          · rename_i u hu; cases h4
            split at hu <;>
              (simp only [ResolvedLValue.asStoragePath?, ResolvedLValue.write] at hu
               cases h1' : rt.assignLocal? x v <;> rw [h1'] at hu <;> cases hu
               exact assignLocal?_state h1')
          · cases h4; trivial
        · cases hres
      · cases h4; trivial
    · cases h2; trivial

/-! ## `NoStorageAliasIn` preservation & `stmtEval_state` -/

private theorem lookupLocal?_notStorageRef {noAlias : String → Prop} {rt : Runtime}
    {x : String} {v : Value} (h : NoStorageAliasIn noAlias rt.locals) (hx : noAlias x)
    (hl : rt.lookupLocal? x = some v) : NotStorageRefVal v := by
  have aux : ∀ (locs : LocalEnv), NoStorageAliasIn noAlias locs →
      ∀ v, LocalEnv.lookup? locs x = some v → NotStorageRefVal v := by
    intro locs; induction locs with
    | nil => intro _ _ hl; cases hl
    | cons f fs ih =>
        intro hna v hl; simp only [LocalEnv.lookup?] at hl
        cases hf : Frame.lookup? f x with
        | some v' =>
            rw [hf] at hl; cases hl
            have hmem : (x, v) ∈ f := by
              clear ih hna; induction f with
              | nil => cases hf
              | cons kv kvs ihf =>
                  simp only [Frame.lookup?] at hf; split at hf
                  · rename_i heq; cases hf; cases kv; simp only at heq; subst heq; exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihf hf)
            exact hna f List.mem_cons_self (x, v) hmem hx
        | none => rw [hf] at hl; exact ih (fun f' hf' => hna f' (List.mem_cons_of_mem _ hf')) v hl
  exact aux rt.locals h v hl

private theorem lookupStorageBase?_none_of_noAlias {noAlias : String → Prop} {rt : Runtime}
    {x : String} (h : NoStorageAliasIn noAlias rt.locals) (hx : noAlias x) :
    rt.lookupStorageBase? x = none := by
  unfold Runtime.lookupStorageBase?
  cases hl : rt.lookupLocal? x with
  | none => rfl
  | some v => have hv := lookupLocal?_notStorageRef h hx hl; cases v <;> simp [NotStorageRefVal] at hv ⊢

theorem noAlias_declareLocal {noAlias : String → Prop} {rt : Runtime} {x : String} {v : Value}
    (h : NoStorageAliasIn noAlias rt.locals) (hv : noAlias x → NotStorageRefVal v) :
    NoStorageAliasIn noAlias (rt.declareLocal x v).locals := by
  cases hloc : rt.locals with
  | nil =>
      intro f hf kv hkv hna; simp [Runtime.declareLocal, LocalEnv.declare, hloc] at hf
      subst hf; simp at hkv; subst hkv; exact hv hna
  | cons f0 fs =>
      intro f hf kv hkv hna; simp [Runtime.declareLocal, LocalEnv.declare, hloc] at hf
      rcases hf with rfl | hfs
      · rcases List.mem_cons.mp hkv with rfl | hkv'
        · exact hv hna
        · exact h f0 (hloc ▸ List.mem_cons_self) kv hkv' hna
      · exact h f (hloc ▸ List.mem_cons_of_mem _ hfs) kv hkv hna

private theorem noAlias_assignLocalRaw? {noAlias : String → Prop} {rt u : Runtime} {x : String} {v : Value}
    (h : NoStorageAliasIn noAlias rt.locals) (ha : rt.assignLocalRaw? x v = some u)
    (hv : noAlias x → NotStorageRefVal v) : NoStorageAliasIn noAlias u.locals := by
  unfold Runtime.assignLocalRaw? at ha
  cases h1 : LocalEnv.assign? rt.locals x v with
  | none => rw [h1] at ha; cases ha
  | some locs =>
      rw [h1] at ha; cases ha
      have aux : ∀ (fs fs' : List Frame), NoStorageAliasIn noAlias fs →
          LocalEnv.assign? fs x v = some fs' → NoStorageAliasIn noAlias fs' := by
        intro fs; induction fs with
        | nil => intro _ _ h2; cases h2
        | cons f rest ih =>
            intro fs' hna h2; simp only [LocalEnv.assign?] at h2
            cases hf : Frame.assign? f x v with
            | some f' =>
                rw [hf] at h2; cases h2
                have hfa : ∀ kv ∈ f', noAlias kv.1 → NotStorageRefVal kv.2 := by
                  have h0 := hna f List.mem_cons_self
                  clear ih hna h1; induction f generalizing f' with
                  | nil => cases hf
                  | cons p ps ihf =>
                      simp only [Frame.assign?] at hf; split at hf
                      · rename_i heq; cases hf
                        intro kv hkv hx; rcases List.mem_cons.mp hkv with rfl | hkv'
                        · rw [heq] at hx; exact hv hx
                        · exact h0 kv (List.mem_cons_of_mem _ hkv') hx
                      · cases hkr : Frame.assign? ps x v with
                        | none => rw [hkr] at hf; cases hf
                        | some ps' =>
                            rw [hkr] at hf; cases hf
                            intro kv hkv hx; rcases List.mem_cons.mp hkv with rfl | hkv'
                            · exact h0 p List.mem_cons_self hx
                            · exact ihf ps' hkr (fun q hq => h0 q (List.mem_cons_of_mem _ hq)) kv hkv' hx
                intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                · exact hfa
                · exact hna g (List.mem_cons_of_mem _ hg')
            | none =>
                rw [hf] at h2
                cases hr : LocalEnv.assign? rest x v with
                | none => rw [hr] at h2; cases h2
                | some rest' =>
                    rw [hr] at h2; cases h2
                    intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
                    · exact hna g List.mem_cons_self
                    · exact ih rest' (fun f' hf' => hna f' (List.mem_cons_of_mem _ hf')) hr g hg'
      exact aux rt.locals locs h h1

mutual
theorem memoryStoredValue_locals (rt : Runtime) (v : Value) :
    (rt.memoryStoredValue v).1.locals = rt.locals := by
  cases v with
  | fixedArray vs | dynamicArray vs | tuple vs =>
      simp only [Runtime.memoryStoredValue]; exact memoryStoredValues_locals rt vs
  | _ => simp [Runtime.memoryStoredValue]

private theorem memoryStoredValues_locals (rt : Runtime) (vs : List Value) :
    (rt.memoryStoredValues vs).1.locals = rt.locals := by
  cases vs with
  | nil => rfl
  | cons v vs =>
      simp only [Runtime.memoryStoredValues]; split_ifs
      · exact (memoryStoredValues_locals _ vs).trans (by simp [Runtime.allocMemory, memoryStoredValue_locals])
      · exact memoryStoredValues_locals rt vs
end

private theorem coerceLike?_not_storageRef_nonLazy (v : Value) (hv : ∀ c i, v ≠ .abiLazy c i)
    (old val' : Value) (hold : NotStorageRefVal old) (hc : old.coerceLike? v = some val') :
    NotStorageRefVal val' := by
  match old with
  | .abiLazy _ t =>
      have h : t.coerceLike? v = some val' := by
        cases v with
        | abiLazy c i => exact False.elim (hv c i rfl)
        | _ => simpa [Value.coerceLike?] using hc
      exact coerceLike?_not_storageRef_nonLazy v hv t val' hold h
  | .storageRef _ | .storageSlotRef _ _ => exact False.elim hold
  | .word _ | .fixedBytes _ _ | .int _ | .bytes _ | .externalFunction _ _ | .internalFunction _
  | .fixedArray _ | .dynamicArray _ | .tuple _ | .memoryRef _ =>
      cases v with
      | abiLazy c i => exact False.elim (hv c i rfl)
      | _ =>
          unfold Value.coerceLike? at hc
          first | cases hc | (cases hc; trivial) | (split at hc <;> first | cases hc | (cases hc; trivial))
          all_goals trivial

private theorem coerceLike?_not_storageRef {old v val' : Value}
    (hold : NotStorageRefVal old) (hc : old.coerceLike? v = some val') : NotStorageRefVal val' := by
  match v with
  | .abiLazy _ inner =>
      unfold Value.coerceLike? at hc
      cases h1 : old.coerceLike? inner with
      | none => rw [h1] at hc; cases hc
      | some w => rw [h1] at hc; cases hc; exact coerceLike?_not_storageRef (v := inner) (val' := w) hold h1
  | .word _ | .fixedBytes _ _ | .int _ | .bytes _ | .externalFunction _ _ | .internalFunction _
  | .fixedArray _ | .dynamicArray _ | .tuple _ | .storageRef _ | .storageSlotRef _ _ | .memoryRef _ =>
      exact coerceLike?_not_storageRef_nonLazy _ (by intro c i h; cases h) old val' hold hc

theorem coerceValue?_not_storageRef (ty : Ty) {v cv : Value}
    (hc : ty.coerceValue? v = some cv) : NotStorageRefVal cv := by
  match v with
  | .abiLazy _ inner =>
      unfold Ty.coerceValue? at hc
      cases h1 : ty.coerceValue? inner with
      | none => rw [h1] at hc; cases hc
      | some w => rw [h1] at hc; cases hc; exact coerceValue?_not_storageRef ty (v := inner) (cv := w) h1
  | .word _ | .fixedBytes _ _ | .int _ | .bytes _ | .externalFunction _ _ | .internalFunction _
  | .fixedArray _ | .dynamicArray _ | .tuple _ | .storageRef _ | .storageSlotRef _ _ | .memoryRef _ =>
      cases ty <;> unfold Ty.coerceValue? at hc <;>
        (repeat (first | cases hc | (cases hc; trivial) | (split at hc))) <;> trivial

theorem noAlias_assignLocal? {noAlias : String → Prop} {rt u : Runtime} {x : String} {v : Value}
    (h : NoStorageAliasIn noAlias rt.locals) (ha : rt.assignLocal? x v = some u) :
    NoStorageAliasIn noAlias u.locals := by
  unfold Runtime.assignLocal? at ha
  cases h1 : rt.lookupLocal? x with
  | none => rw [h1] at ha; cases ha
  | some old =>
      rw [h1] at ha; cases old with
      | memoryRef _ =>
          dsimp only at ha; split at ha
          · exact noAlias_assignLocalRaw? h ha (fun _ => trivial)
          · split at ha <;> try cases ha
            exact noAlias_assignLocalRaw? (by simpa [Runtime.allocMemory, memoryStoredValue_locals] using h) ha (fun _ => trivial)
      | _ =>
          dsimp only at ha; cases hc : Value.coerceLike? _ v with
          | none => rw [hc] at ha; cases ha
          | some val' =>
              rw [hc] at ha
              refine noAlias_assignLocalRaw? h ha (fun hx => ?_)
              exact coerceLike?_not_storageRef (lookupLocal?_notStorageRef h hx h1) hc

theorem noAlias_assignNamedValues? {noAlias : String → Prop} :
    ∀ (names : List String) (vs : List Value) {rt u : Runtime},
      NoStorageAliasIn noAlias rt.locals → rt.assignNamedValues? names vs = some u →
      NoStorageAliasIn noAlias u.locals
  | [], [], _, _, h, ha => by simp [Runtime.assignNamedValues?] at ha; cases ha; exact h
  | n :: ns, v :: vs, rt, u, h, ha => by
      simp only [Runtime.assignNamedValues?] at ha
      cases h1 : rt.assignLocal? n v with
      | none => rw [h1] at ha; cases ha
      | some r1 => rw [h1] at ha; exact noAlias_assignNamedValues? ns vs (noAlias_assignLocal? h h1) ha
  | [], _ :: _, _, _, _, ha => by simp [Runtime.assignNamedValues?] at ha
  | _ :: _, [], _, _, _, ha => by simp [Runtime.assignNamedValues?] at ha

theorem noAlias_assignNamedValuesRef? {noAlias : String → Prop} :
    ∀ (names : List String) (vs : List Value) {rt u : Runtime},
      (∀ o ∈ names, ¬ noAlias o) → NoStorageAliasIn noAlias rt.locals →
      rt.assignNamedValuesRef? names vs = some u → NoStorageAliasIn noAlias u.locals
  | [], [], _, _, _, h, ha => by simp [Runtime.assignNamedValuesRef?] at ha; cases ha; exact h
  | n :: ns, v :: vs, rt, u, hout, h, ha => by
      simp only [Runtime.assignNamedValuesRef?] at ha
      cases h1 : rt.assignLocalRefAware? n v with
      | none => rw [h1] at ha; cases ha
      | some r1 =>
          rw [h1] at ha
          have hna1 : NoStorageAliasIn noAlias r1.locals := by
            unfold Runtime.assignLocalRefAware? at h1
            split at h1 <;> first
            | (unfold Runtime.assignStorageRefValue? at h1
               split at h1 <;> (try cases h1) <;>
                 exact noAlias_assignLocalRaw? h h1 (fun hx => absurd hx (hout n List.mem_cons_self)))
            | exact noAlias_assignLocal? h h1
          exact noAlias_assignNamedValuesRef? ns vs (fun o ho => hout o (List.mem_cons_of_mem _ ho)) hna1 ha
  | [], _ :: _, _, _, _, _, ha => by simp [Runtime.assignNamedValuesRef?] at ha
  | _ :: _, [], _, _, _, _, ha => by simp [Runtime.assignNamedValuesRef?] at ha

private theorem internalCallFinish_keeps {noAlias noAliasC : String → Prop} {G : InternalFunction}
    {outs : List String} {saved : LocalEnv} {r2 r : Result} {st : State}
    (hout : ∀ o ∈ outs, ¬ noAlias o) (hsaved : NoStorageAliasIn noAlias saved)
    (hs2 : ResKeepsState st noAliasC r2) (h : internalCallFinish G outs saved r2 = pure r) :
    ResKeepsState st noAlias r := by
  unfold internalCallFinish at h
  have hAssign : ∀ (rt2 : Runtime) (vs : List Value), rt2.state = st →
      internalCallAssign { rt2 with locals := saved } outs vs = pure r → ResKeepsState st noAlias r := by
    intro rt2 vs hst hi; unfold internalCallAssign at hi; split at hi
    · cases hi; exact ⟨hst, hsaved⟩
    · cases ha : ({ rt2 with locals := saved } : Runtime).assignNamedValuesRef? outs vs with
      | none => rw [ha] at hi; cases hi; trivial
      | some u =>
          rw [ha] at hi; cases hi
          exact ⟨(assignNamedValuesRef?_state outs vs ha).trans hst,
            noAlias_assignNamedValuesRef? outs vs hout hsaved ha⟩
  cases r2 with
  | normal rt2 =>
      dsimp only at h; split at h
      · exact hAssign rt2 _ hs2.1 h
      · cases h; trivial
  | returned rt2 vs =>
      dsimp only at h; split at h
      · exact hAssign rt2 _ hs2.1 h
      · cases h; trivial
  | _ => cases h; trivial

private theorem memoryRefOrValueFuel_eq (ctx : Context) : ∀ (fuel : Nat) (rt r1 : Runtime)
    (e : CExpr) (res1 : Option Nat) (res2 : Option Value), noStateMutExprE e = true →
    Expr.memoryRefOrValueFuel fuel ctx rt e = pure (res1, res2, r1) → r1 = rt
  | 0, _, _, _, _, _, _, h => by rw [Expr.memoryRefOrValueFuel] at h; cases h
  | _ + 1, rt, r1, e, _, _, hm, h => by
      cases e with
      | var _ =>
          rw [Expr.memoryRefOrValueFuel] at h; dsimp only at h; split at h
          · cases h; rfl
          · obtain ⟨⟨_, r0⟩, h1, h2⟩ := solI_bind_eq_pure h; cases h2
            exact exprEvalFuel_eq _ ctx rt r0 (.var _) _ rfl h1
      | index a b =>
          rw [Expr.memoryRefOrValueFuel] at h; dsimp only at h
          have hm' := hm; simp only [noStateMutExprE, Bool.and_eq_true] at hm
          split at h
          · obtain ⟨⟨_, r0⟩, h1, h2⟩ := solI_bind_eq_pure h; cases h2
            exact exprEvalFuel_eq _ ctx rt r0 (.index a b) _ hm' h1
          · obtain ⟨⟨v1, r0⟩, h1, h2⟩ := solI_bind_eq_pure h
            have hr0 := exprEvalFuel_eq _ ctx rt r0 a _ hm.1 h1; subst r0
            obtain ⟨⟨v2, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2
            have hr2 := exprEvalFuel_eq _ ctx rt r2 b _ hm.2 h3; subst r2
            simp only [liftM, monadLift, MonadLift.monadLift, SolI.ofExcept] at h4
            split at h4
            · rename_i heq; cases h4
              simp only [bind, Except.bind, pure, Except.pure] at heq
              cases hv2 : v2.expectWord <;> rw [hv2] at heq
              · cases heq
              · rename_i iw; dsimp only at heq
                cases hv1 : rt.derefMemoryValue v1 <;> rw [hv1] at heq
                · cases heq
                · rename_i bv; dsimp only at heq
                  cases hix : bv.index? iw <;> rw [hix] at heq
                  · cases heq
                  · dsimp only at heq; split at heq <;> (cases heq; rfl)
            · cases h4
      | word _ | self | caller | unary _ _ | castOp _ _ _ | binary _ _ _ =>
          simp only [Expr.memoryRefOrValueFuel] at h
          obtain ⟨⟨_, r0⟩, h1, h2⟩ := solI_bind_eq_pure h; cases h2
          exact exprEvalFuel_eq _ ctx rt r0 _ _ hm h1
      | _ => simp [noStateMutExprE] at hm

theorem evalMemRefPres_eq {ctx : Context} {rt r1 : Runtime} {e : CExpr} {v : Value}
    (he : noStateMutExprE e = true)
    (h : Expr.evalMemoryRefPreserving ctx rt e = pure (v, r1)) : r1 = rt := by
  simp only [Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue] at h
  obtain ⟨⟨_, _, ra⟩, ha, hb⟩ := solI_bind_eq_pure h
  have hra := memoryRefOrValueFuel_eq ctx _ rt ra e _ _ he ha; subst ra
  dsimp only at hb; split at hb
  · cases hb; rfl
  · cases hb; rfl
  · exact exprEvalFuel_eq _ ctx rt r1 e v he hb

private theorem assignVarGeneral_keeps {ctx : Context} {noAlias : String → Prop}
    {rt : Runtime} {x : String} {e : CExpr} {r : Result}
    (hxAlias : rt.lookupStorageBase? x = none) (he : noStateMutExprE e = true)
    (hna : NoStorageAliasIn noAlias rt.locals)
    (h : (do
      let __do_lift ← (if (LValue.var x).wantsMemoryRefRhs rt then Expr.evalMemoryRefPreserving ctx rt e
        else Expr.eval ctx rt e).caught
      match __do_lift with
      | .ok (value, runtime') => do
        let __do_lift ← ((LValue.var x).resolveWithRuntime ctx runtime').caught
        match __do_lift with
        | .ok (resolved, runtime'') =>
          match (if (match e with | .storageRead _ _ _ => true | .var name => (rt.lookupStorageBase? name).isSome | _ => false) then
              match resolved with
              | .storageField name => Runtime.storeStorageFieldWithDeepClear ctx runtime'' name value false
              | _ => match resolved.asStoragePath? with
                | some (base, indexes) => Runtime.storeStorageBasePathWithDeepClear ctx runtime'' base indexes value false
                | none => ResolvedLValue.write ctx runtime'' resolved value
            else ResolvedLValue.write ctx runtime'' resolved value) with
          | .ok updated => pure (Result.normal updated)
          | .error err => pure (Result.reverted rt err)
        | .error err => pure (Result.reverted rt err)
      | .error err => pure (Result.reverted rt err)) = pure r) :
    ResKeepsState rt.state noAlias r := by
  obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
  rcases solI_caught_eq_pure h1 with ⟨⟨v, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · have hr1 : r1 = rt := by
      split at hev
      · exact evalMemRefPres_eq he hev
      · exact exprEvalFuel_eq _ ctx rt r1 _ v he hev
    subst r1
    obtain ⟨res2, h3, h4⟩ := solI_bind_eq_pure h2
    rcases solI_caught_eq_pure h3 with ⟨⟨rlv, r2⟩, hres, rfl⟩ | ⟨_, rfl⟩
    · simp only [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue,
        Expr.resolveLValueFuel, hxAlias] at hres
      split at hres
      · cases hres; dsimp only at h4; split at h4
        · rename_i u hu; cases h4
          simp only [ResolvedLValue.asStoragePath?, ResolvedLValue.write, ite_self] at hu
          cases h1' : rt.assignLocal? x v <;> rw [h1'] at hu <;> cases hu
          exact ⟨assignLocal?_state h1', noAlias_assignLocal? hna h1'⟩
        · cases h4; trivial
      · cases hres
    · cases h4; trivial
  · cases h2; trivial

private theorem assignVarE_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {x : String} {e : CExpr} {r : Result}
    (hxStor : ctx.storageField? x = none) (hxImm : ctx.immutableField? x = none)
    (hxNoA : noAlias x) (he : noStateMutExprE e = true) (hna : NoStorageAliasIn noAlias rt.locals)
    (h : Stmt.eval (n + 1) table ctx rt (.assign (.var x) e) = pure r) :
    ResKeepsState rt.state noAlias r := by
  have hxAlias := lookupStorageBase?_none_of_noAlias hna hxNoA
  rw [Stmt.eval] at h; dsimp only at h
  split at h
  · split at h
    · split at h
      · rename_i u hu; cases h
        exact ⟨assignLocalRaw?_state hu, noAlias_assignLocalRaw? hna hu (fun _ => trivial)⟩
      · cases h; trivial
    · exact assignVarGeneral_keeps hxAlias he hna h
  · exact assignVarGeneral_keeps hxAlias he hna h

private theorem varDecl_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {ty : Ty} {x : String} {init : Option CExpr} {r : Result}
    (hna : NoStorageAliasIn noAlias rt.locals)
    (hm : match init with | none => True | some e => noStateMutExprE e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.varDecl ty x init) = pure r) :
    ResKeepsState rt.state noAlias r := by
  cases init with
  | none =>
      simp [Stmt.eval] at h; cases h
      exact ⟨rfl, noAlias_declareLocal hna (fun _ => by cases ty <;> simp [Ty.defaultValue, NotStorageRefVal])⟩
  | some e =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
      rcases solI_caught_eq_pure h1 with ⟨⟨v, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
      · have hr1 := exprEvalFuel_eq _ ctx rt r1 e v hm hev; subst r1
        dsimp only at h2; cases hc : ty.coerceValue? v with
        | none => rw [hc] at h2; cases h2; trivial
        | some cv => rw [hc] at h2; cases h2; exact ⟨rfl, noAlias_declareLocal hna (fun _ => coerceValue?_not_storageRef ty hc)⟩
      · cases h2; trivial

theorem noAlias_pushScope {noAlias : String → Prop} {rt : Runtime}
    (hna : NoStorageAliasIn noAlias rt.locals) : NoStorageAliasIn noAlias rt.pushScope.locals := by
  intro f hf; rcases List.mem_cons.mp hf with rfl | hf'
  · intro _ hkv; cases hkv
  · exact hna f hf'

private theorem popScope_keeps {noAlias : String → Prop} {st : State} {r1 : Result}
    (hs : ResKeepsState st noAlias r1) : ResKeepsState st noAlias (r1.mapRuntime Runtime.popScope) := by
  cases r1 with
  | normal rt1 | returned rt1 _ =>
      refine ⟨hs.1, fun f hf => hs.2 f ?_⟩
      cases hloc : rt1.locals with
      | nil => simp [Runtime.popScope, hloc] at hf
      | cons _ tl => simp [Runtime.popScope, hloc] at hf; exact List.mem_cons_of_mem _ hf
  | _ => trivial

private theorem evalRefArg_eq {ctx : Context} {rt rt' : Runtime} {e : CExpr} {v : Value}
    (hm : noStateMutExprE e = true) (h : Expr.evalRefArg ctx rt e = pure (v, rt')) : rt' = rt := by
  cases e with
  | var x =>
      simp only [Expr.evalRefArg] at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; rfl
        · exact exprEvalFuel_eq _ ctx rt rt' (.var x) v hm h
  | _ => exact exprEvalFuel_eq _ ctx rt rt' _ v hm h

private theorem forceValue_notStorageRef {cl : AbiCleanup} {a v : Value}
    (hold : NotStorageRefVal a) (h : cl.forceValue a = .ok v) : NotStorageRefVal v := by
  unfold AbiCleanup.forceValue at h
  split at h
  · cases h; exact hold
  · split at h <;> cases h

private theorem evalRefArg_notStorageRef {ctx : Context} {noAlias : String → Prop} {rt rt' : Runtime}
    {x : String} {v : Value} (hx : noAlias x) (hna : NoStorageAliasIn noAlias rt.locals)
    (h : Expr.evalRefArg ctx rt (.var x) = pure (v, rt')) : NotStorageRefVal v := by
  have hal := lookupStorageBase?_none_of_noAlias hna hx
  simp only [Expr.evalRefArg, hal] at h
  cases hmr : rt.lookupMemoryRef? x with
  | some id => rw [hmr] at h; cases h; simp [NotStorageRefVal]
  | none =>
      rw [hmr] at h; simp only [Expr.eval, Expr.evalFuel, hal] at h
      split at h
      · rename_i val hl
        obtain ⟨_, hmat, hp⟩ := solI_bind_eq_pure h; cases hp
        have hold := lookupLocal?_notStorageRef hna hx hl
        cases val with
        | storageRef _ | storageSlotRef _ _ => exact False.elim hold
        | memoryRef id => simp [Runtime.lookupMemoryRef?, hl] at hmr
        | abiLazy cl a =>
            simp only [Runtime.derefMemoryValue, liftM, monadLift, MonadLift.monadLift] at hmat
            cases hfv : cl.forceValue a with
            | error _ => rw [hfv] at hmat; cases hmat
            | ok w => rw [hfv] at hmat; cases hmat; exact forceValue_notStorageRef (by simpa [NotStorageRefVal] using hold) hfv
        | _ =>
            simp only [Runtime.derefMemoryValue, liftM, monadLift, MonadLift.monadLift] at hmat
            cases hmat; exact hold
      · cases h

theorem evalRefArgListFuel_props {ctx : Context} {storNames noAliasL noAliasG : List String} :
    ∀ (fuel : Nat) (ps : List BindingDecl) (es : List CExpr) (rt rt' : Runtime) (vs : List Value),
      ps.length = es.length → es.all noStateMutExprE = true →
      (∀ x, storNames.contains x = false → ctx.storageField? x = none) →
      (∀ p ∈ ps.zip es, noAliasG.contains p.1.name = false ∨
        (p.1.isStorageRef = false ∧ (match p.1.ty with | .uint256 | .address | .bool => true | _ => false) = true ∧
          (match p.2 with | .var x => noAliasL.contains x && !storNames.contains x | _ => false) = true)) →
      NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals →
      Expr.evalRefArgListFuel fuel ctx rt es = pure (vs, rt') →
      rt' = rt ∧ vs.length = ps.length ∧
      ∀ p ∈ ps.zip vs, noAliasG.contains p.1.name = false ∨
        ((match p.1.ty with | .uint256 | .address | .bool => true | _ => false) = true ∧ NotStorageRefVal p.2)
  | 0, _, _, _, _, _, _, _, _, _, _, h => by rw [Expr.evalRefArgListFuel] at h; cases h
  | _ + 1, [], [], _, _, _, _, _, _, _, _, h => by simp [Expr.evalRefArgListFuel] at h; cases h; exact ⟨rfl, rfl, nofun⟩
  | _ + 1, [], _ :: _, _, _, _, hlen, _, _, _, _, _ | _ + 1, _ :: _, [], _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | k + 1, b :: ps, e :: es, rt, rt', _, hlen, hm, hStor, hpa, hna, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm; simp only [Expr.evalRefArgListFuel] at h
      obtain ⟨⟨v, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
      have hr1 := evalRefArg_eq hm.1 h1; subst r1
      obtain ⟨⟨vs', r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; cases h4
      obtain ⟨hr2, hlv, htail⟩ := evalRefArgListFuel_props k ps es rt r2 vs'
        (Nat.succ.inj hlen) hm.2 hStor (fun p hp => hpa p (List.mem_cons_of_mem _ hp)) hna h3
      refine ⟨hr2, by simp [hlv], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · rcases hpa (b, e) List.mem_cons_self with hno | ⟨_, hty, hvar⟩
        · exact Or.inl hno
        · cases e <;> try cases hvar
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvar
          exact Or.inr ⟨hty, evalRefArg_notStorageRef hvar.1 hna h1⟩
      · exact htail p hp'

private theorem notStorageRef_coerceScalar {ty : Ty} :
    ∀ {v v' : Value},
      (match ty with | .uint256 | .address | .bool => true | _ => false) = true →
      ty.coerceValue? v = some v' → NotStorageRefVal v'
  | .abiLazy _ a, v', hty, h => by
      cases ty <;> try cases hty
      all_goals
        simp only [Ty.coerceValue?] at h
        obtain ⟨w, hw, hc⟩ := Option.bind_eq_some_iff.mp h
        cases hc; simp only [NotStorageRefVal]; exact notStorageRef_coerceScalar rfl hw
  | .word _, v', hty, h | .fixedBytes _ _, v', hty, h | .int _, v', hty, h
  | .bytes _, v', hty, h | .memoryRef _, v', hty, h | .storageRef _, v', hty, h
  | .storageSlotRef _ _, v', hty, h | .externalFunction _ _, v', hty, h
  | .internalFunction _, v', hty, h | .fixedArray _, v', hty, h
  | .dynamicArray _, v', hty, h | .tuple _, v', hty, h => by
      cases ty <;> try cases hty <;> simp [Ty.coerceValue?] at h <;>
        try (rcases h with ⟨_, rfl⟩; simp [NotStorageRefVal]) <;>
        try (subst h; simp [NotStorageRefVal])

private theorem bindArgsRef_notStorageRef {noAliasG : List String} :
    ∀ {ps : List BindingDecl} {vs : List Value} {f : Frame},
      (∀ p ∈ ps.zip vs, noAliasG.contains p.1.name = false ∨
        ((match p.1.ty with | .uint256 | .address | .bool => true | _ => false) = true ∧ NotStorageRefVal p.2)) →
      BindingDecl.bindArgsRef? ps vs = some f →
      ∀ kv ∈ f, noAliasG.contains kv.1 = true → NotStorageRefVal kv.2
  | [], [], _, _, h, kv, hkv, _ => by simp [BindingDecl.bindArgsRef?] at h; subst h; cases hkv
  | p :: ps, v :: vs, _, hps, h, kv, hkv, hnx => by
      simp only [BindingDecl.bindArgsRef?, bind, Option.bind] at h
      cases h1 : p.bindArgRef? v with
      | none => rw [h1] at h; cases h
      | some hd =>
          rw [h1] at h
          cases h2 : BindingDecl.bindArgsRef? ps vs with
          | none => rw [h2] at h; cases h
          | some tl =>
              rw [h2] at h; cases h
              rcases List.mem_cons.mp hkv with rfl | htl
              · unfold BindingDecl.bindArgRef? at h1
                split at h1
                · cases h1; trivial
                · cases h1
                  rcases hps (p, _) List.mem_cons_self with hno | ⟨_, hns⟩
                  · dsimp only at hno hnx; rw [hno] at hnx; cases hnx
                  · exact hns
                · cases h1
                  rcases hps (p, _) List.mem_cons_self with hno | ⟨_, hns⟩
                  · dsimp only at hno hnx; rw [hno] at hnx; cases hnx
                  · exact hns
                · unfold BindingDecl.bindArg? at h1
                  cases hc : p.ty.coerceValue? v <;> rw [hc] at h1 <;> simp at h1
                  rcases hps (p, v) List.mem_cons_self with hno | ⟨hty, _⟩
                  · rw [← h1] at hnx; dsimp only at hno hnx; rw [hno] at hnx; cases hnx
                  · rw [← h1]; exact notStorageRef_coerceScalar hty hc
              · exact bindArgsRef_notStorageRef (fun q hq => hps q (List.mem_cons_of_mem _ hq)) h2 kv htl hnx
  | [], _ :: _, _, _, h, _, _, _ => by simp [BindingDecl.bindArgsRef?] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [BindingDecl.bindArgsRef?] at h

theorem noAlias_enterInternal {noAliasG : List String} {G : InternalFunction} {rt : Runtime}
    {vs : List Value} {p : Runtime × LocalEnv}
    (hpar : ∀ q ∈ G.params.zip vs, noAliasG.contains q.1.name = false ∨
      ((match q.1.ty with | .uint256 | .address | .bool => true | _ => false) = true ∧ NotStorageRefVal q.2))
    (hret : ∀ b ∈ G.returns, noAliasG.contains b.name = false ∨ b.isStorageRef = false)
    (hent : internalCallEnter? G vs rt = some p) :
    NoStorageAliasIn (fun x => noAliasG.contains x = true) p.1.locals ∧ p.1.state = rt.state ∧ p.2 = rt.locals := by
  unfold internalCallEnter? at hent; split at hent <;> cases hent
  rename_i f0 hinit; refine ⟨?_, rfl, rfl⟩
  intro f hf kv hkv hnx; simp at hf; subst hf
  unfold InternalFunction.initialFrame? at hinit
  cases hb : BindingDecl.bindArgsRef? G.params vs with
  | none => rw [hb] at hinit; cases hinit
  | some argFrame =>
      rw [hb] at hinit; simp only [Option.some.injEq] at hinit; subst hinit
      rcases List.mem_append.mp hkv with h1 | h2
      · exact bindArgsRef_notStorageRef hpar hb kv h1 hnx
      · simp [InternalFunction.returnDefaultBindings] at h2
        rcases h2 with ⟨b, hb', rfl⟩
        rcases hret b hb' with hc | hc
        · have hk : (b.defaultBinding).1 = b.name := by unfold BindingDecl.defaultBinding; split <;> rfl
          rw [hk, hc] at hnx; cases hnx
        · unfold BindingDecl.defaultBinding; simp only [hc, Bool.false_eq_true, ↓reduceIte]
          cases b.ty <;> simp [Ty.defaultValue, NotStorageRefVal]

private theorem captureReturn_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {outs : List String} {body : CStmt} {r : Result}
    (hbody : ∀ r1, Stmt.eval n table ctx rt body = pure r1 → ResKeepsState rt.state noAlias r1)
    (h : Stmt.eval (n + 1) table ctx rt (.captureReturn outs body) = pure r) :
    ResKeepsState rt.state noAlias r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h
  have hs := hbody r1 h1
  cases r1 with
  | returned rt1 vs =>
      dsimp only at h2; split at h2
      · cases h2; exact hs
      · cases ha : rt1.assignNamedValues? outs vs with
        | none => rw [ha] at h2; cases h2; trivial
        | some u => rw [ha] at h2; cases h2; exact ⟨(assignNamedValues?_state _ _ ha).trans hs.1, noAlias_assignNamedValues? _ _ hs.2 ha⟩
  | _ => cases h2; exact hs

private theorem storageAliasFrom_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAliasL : List String} {rt : Runtime} {a b : String} {r : Result}
    (hm : noAliasL.contains a = false) (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasFrom a b) = pure r) :
    ResKeepsState rt.state (fun x => noAliasL.contains x = true) r := by
  simp [Stmt.eval] at h; split at h <;> cases h
  · exact ⟨rfl, noAlias_declareLocal hna (fun hx => by rw [hm] at hx; cases hx)⟩
  · trivial

private theorem assign_keeps {table : FunctionTable} {ctx : Context} {k n : Nat}
    {storNames immNames noAliasL : List String} {rt : Runtime} {lv : LValue} {e : CExpr} {r : Result}
    (hStor : ∀ x, storNames.contains x = false → ctx.storageField? x = none)
    (hImm : ∀ x, immNames.contains x = false → ctx.immutableField? x = none)
    (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (hm : noStateMutCStmtE table storNames immNames noAliasL (k + 1) (.assign lv e) = true)
    (h : Stmt.eval (n + 1) table ctx rt (.assign lv e) = pure r) :
    ResKeepsState rt.state (fun x => noAliasL.contains x = true) r := by
  cases lv with
  | var x =>
      simp only [noStateMutCStmtE, Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact assignVarE_keeps (hStor x hm.1.1.1) (hImm x hm.1.1.2) hm.1.2 hm.2 hna h
  | _ => simp [noStateMutCStmtE] at hm

private theorem evalListFuel_eq {ctx : Context} : ∀ (fuel : Nat) (es : List CExpr)
    (rt rt' : Runtime) (vs : List Value), es.all noStateMutExprE = true →
    Expr.evalListFuel fuel ctx rt es = pure (vs, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by rw [Expr.evalListFuel] at h; cases h
  | _ + 1, [], _, _, _, _, h => by simp [Expr.evalListFuel] at h; cases h; rfl
  | k + 1, e :: es, rt, rt', _, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm; simp only [Expr.evalListFuel] at h
      obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
      have hr1 := exprEvalFuel_eq _ ctx rt r1 e _ hm.1 h1; subst r1
      obtain ⟨⟨_, r2⟩, h3, h4⟩ := solI_bind_eq_pure h2; cases h4
      exact evalListFuel_eq k es rt r2 _ hm.2 h3

private theorem requireCustom_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {cond : CExpr} {errName : String} {args : List CExpr} {r : Result}
    (hc : noStateMutExprE cond = true) (hargs : args.all noStateMutExprE = true)
    (hna : NoStorageAliasIn noAlias rt.locals)
    (h : Stmt.eval (n + 1) table ctx rt (.requireCustom cond errName args) = pure r) :
    ResKeepsState rt.state noAlias r := by
  rw [Stmt.eval] at h; dsimp only at h
  obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
  rcases solI_caught_eq_pure h1 with ⟨⟨v, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · have hr1 := exprEvalFuel_eq _ ctx rt r1 cond v hc hev; subst r1; dsimp only at h2
    obtain ⟨res2, h3, h4⟩ := solI_bind_eq_pure h2
    rcases solI_caught_eq_pure h3 with ⟨⟨avs, r2⟩, hev2, rfl⟩ | ⟨_, rfl⟩
    · have hr2 := evalListFuel_eq _ args rt r2 avs hargs hev2; subst r2; dsimp only at h4
      cases hw : v.expectWord with
      | error _ => rw [hw] at h4; cases h4; trivial
      | ok w =>
          rw [hw] at h4; dsimp only at h4; split at h4
          · cases h4; exact ⟨rfl, hna⟩
          · split at h4 <;> cases h4 <;> trivial
    · cases h4; trivial
  · cases h2; trivial

private theorem storageAliasSlot_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAliasL : List String} {rt : Runtime} {a : String} {slot : Word} {lay : StorageLayout} {r : Result}
    (hm : noAliasL.contains a = false) (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignSlot a slot lay) = pure r) :
    ResKeepsState rt.state (fun x => noAliasL.contains x = true) r := by
  simp [Stmt.eval] at h; split at h <;> cases h
  · rename_i u hu; exact ⟨assignStorageRefValue?_state hu, by
      unfold Runtime.assignStorageRefValue? at hu
      split at hu <;> (try cases hu) <;> exact noAlias_assignLocalRaw? hna hu (fun hx => by rw [hm] at hx; cases hx)⟩
  · trivial

private theorem storageAliasSlotOf_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAliasL : List String} {rt : Runtime} {a : String} {e : CExpr} {lay : StorageLayout} {r : Result}
    (ha : noAliasL.contains a = false) (he : noStateMutExprE e = true)
    (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignSlotOf a e lay) = pure r) :
    ResKeepsState rt.state (fun x => noAliasL.contains x = true) r := by
  rw [Stmt.eval] at h; dsimp only at h
  obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
  rcases solI_caught_eq_pure h1 with ⟨⟨v, rt'⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · have hrt : rt' = rt := exprEvalFuel_eq _ ctx rt rt' e v he hev; subst hrt
    dsimp only at h2
    cases hex : v.expectWord with
    | error _ => rw [hex] at h2; cases h2; trivial
    | ok slot =>
        rw [hex] at h2; dsimp only at h2
        cases hu : rt'.assignStorageRefValue? a (.storageSlotRef slot lay) with
        | none => rw [hu] at h2; cases h2; trivial
        | some u =>
            rw [hu] at h2; cases h2
            exact ⟨assignStorageRefValue?_state hu, by
              unfold Runtime.assignStorageRefValue? at hu
              split at hu <;> (try cases hu) <;> exact noAlias_assignLocalRaw? hna hu (fun hx => by rw [ha] at hx; cases hx)⟩
  · cases h2; trivial

private theorem returnValues_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {es : List CExpr} {r : Result}
    (hm : es.all noStateMutExprE = true)
    (hna : NoStorageAliasIn noAlias rt.locals) (h : Stmt.eval (n + 1) table ctx rt (.returnValues es) = pure r) :
    ResKeepsState rt.state noAlias r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
  rcases solI_caught_eq_pure h1 with ⟨⟨vs, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · have hr1 := evalReturnListFuel_eq _ es rt r1 vs hm hev; subst r1; cases h2; exact ⟨rfl, hna⟩
  · cases h2; trivial

private theorem ifElse_keeps {table : FunctionTable} {ctx : Context} {n : Nat}
    {noAlias : String → Prop} {rt : Runtime} {c : CExpr} {t e : CStmt} {r : Result}
    (hc : noStateMutExprE c = true)
    (ht : ∀ r', Stmt.eval n table ctx rt t = pure r' → ResKeepsState rt.state noAlias r')
    (he : ∀ r', Stmt.eval n table ctx rt e = pure r' → ResKeepsState rt.state noAlias r')
    (h : Stmt.eval (n + 1) table ctx rt (.ifElse c t e) = pure r) :
    ResKeepsState rt.state noAlias r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h
  rcases solI_caught_eq_pure h1 with ⟨⟨v, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · have hr1 := exprEvalFuel_eq _ ctx rt r1 c v hc hev; subst r1; dsimp only at h2
    cases h2' : v.expectWord with
    | error _ => rw [h2'] at h2; cases h2; trivial
    | ok _ =>
        rw [h2'] at h2; dsimp only at h2; split at h2
        · exact ht r h2
        · exact he r h2
  · cases h2; trivial

private theorem internalCall_keeps {table : FunctionTable} {storNames immNames noAliasL outs : List String}
    {k n : Nat} {ctx : Context} {rt : Runtime} {g : String} {args : List CExpr} {r : Result}
    (hStor : ∀ x, storNames.contains x = false → ctx.storageField? x = none)
    (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (hm : noStateMutCStmtE table storNames immNames noAliasL (k + 1) (.internalCall outs g args) = true)
    (ih : ∀ (G : InternalFunction) (rt1 : Runtime) (r2 : Result),
      NoStorageAliasIn (fun x => (calleeNoAliasC storNames immNames G.body).contains x = true) rt1.locals →
      noStateMutCStmtE table storNames immNames (calleeNoAliasC storNames immNames G.body) k G.body = true →
      Stmt.eval n table { ctx with checked := true } rt1 G.body = pure r2 →
      ResKeepsState rt1.state (fun x => (calleeNoAliasC storNames immNames G.body).contains x = true) r2)
    (h : Stmt.eval (n + 1) table ctx rt (.internalCall outs g args) = pure r) :
    ResKeepsState rt.state (fun x => noAliasL.contains x = true) r := by
  simp only [noStateMutCStmtE, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hm
  rw [Stmt.eval] at h; dsimp only at h
  cases hg : table.lookup? g with | none => rw [hg] at hm; simp at hm | some G =>
  rw [hg] at hm h; dsimp only at hm h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨res, h1, h2⟩ := solI_bind_eq_pure h; rcases solI_caught_eq_pure h1 with ⟨⟨vs, r1⟩, hev, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨hr1, _, hvs⟩ := evalRefArgListFuel_props _ G.params args rt r1 vs hm.2.1.1.1
      (List.all_eq_true.mpr hm.1.2) hStor
      (fun q hq => by rcases hm.2.1.1.2 q hq with h | ⟨⟨h1, h2⟩, h3⟩; exacts [Or.inl h, Or.inr ⟨h1, h2, h3⟩]) hna hev; subst r1; dsimp only at h2
    cases hent : internalCallEnter? G vs rt with | none => rw [hent] at h2; cases h2; trivial | some p =>
    rw [hent] at h2; dsimp only at h2; obtain ⟨r2, h3, h4⟩ := solI_bind_eq_pure h2
    obtain ⟨hnaC, hst1, hst2⟩ := noAlias_enterInternal hvs hm.2.1.2 hent
    have hs2 := ih G p.1 r2 hnaC hm.2.2 h3
    rw [hst1] at hs2; exact internalCallFinish_keeps (fun o ho hno => by rw [hm.1.1 o ho] at hno; cases hno) (hst2 ▸ hna) hs2 h4
  · cases h2; trivial

mutual
private theorem stmtEval_state (table : FunctionTable) (storNames immNames : List String) :
    ∀ (k n : Nat) (noAliasL : List String) (ctx : Context) (rt : Runtime) (s : CStmt) (r : Result),
      (∀ x, storNames.contains x = false → ctx.storageField? x = none) →
      (∀ x, immNames.contains x = false → ctx.immutableField? x = none) →
      NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals →
      noStateMutCStmtE table storNames immNames noAliasL k s = true →
      Stmt.eval n table ctx rt s = pure r → ResKeepsState rt.state (fun x => noAliasL.contains x = true) r
  | 0, _, _, _, _, _, _, _, _, _, hm, _ => by simp [noStateMutCStmtE] at hm
  | _ + 1, 0, _, _, _, _, _, _, _, _, _, h => by rw [Stmt.eval] at h; cases h
  | k + 1, n + 1, noAliasL, ctx, rt, s, r, hStor, hImm, hna, hm, h => by
      cases s with
      | skip => simp [Stmt.eval] at h; cases h; exact ⟨rfl, hna⟩
      | requireCustom _ _ _ => simp only [noStateMutCStmtE, Bool.and_eq_true] at hm; exact requireCustom_keeps hm.1 hm.2 hna h
      | storageAlias a _ =>
          simp only [noStateMutCStmtE, Bool.not_eq_true'] at hm; simp [Stmt.eval] at h; cases h
          exact ⟨rfl, noAlias_declareLocal hna (fun hx => by rw [hm] at hx; cases hx)⟩
      | storageAliasFrom _ _ => simp only [noStateMutCStmtE, Bool.not_eq_true'] at hm; exact storageAliasFrom_keeps hm hna h
      | storageAliasAssignSlot _ _ _ => simp only [noStateMutCStmtE, Bool.not_eq_true'] at hm; exact storageAliasSlot_keeps hm hna h
      | storageAliasAssignSlotOf _ _ _ => simp only [noStateMutCStmtE, Bool.and_eq_true, Bool.not_eq_true'] at hm; exact storageAliasSlotOf_keeps hm.1 hm.2 hna h
      | revert _ _ | revertBytes _ =>
          rw [Stmt.eval] at h; dsimp only at h; obtain ⟨res, _, h2⟩ := solI_bind_eq_pure h
          cases res with | error _ => cases h2; trivial | ok _ => repeat (first | cases h2; trivial | split at h2)
      | varDecl _ _ init => exact varDecl_keeps hna (by cases init <;> simp [noStateMutCStmtE] at hm <;> exact hm) h
      | assign _ _ => exact assign_keeps hStor hImm hna hm h
      | returnValues _ => exact returnValues_keeps hm hna h
      | block ss =>
          simp only [noStateMutCStmtE] at hm; rw [Stmt.eval] at h; dsimp only at h
          obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h; cases h2
          exact popScope_keeps (stmtEvalList_state table storNames immNames k n noAliasL ctx rt.pushScope ss r1 hStor hImm (noAlias_pushScope hna) hm h1)
      | ifElse _ t e =>
          simp only [noStateMutCStmtE, Bool.and_eq_true] at hm
          exact ifElse_keeps hm.1.1 (fun r' h' => stmtEval_state table storNames immNames k n noAliasL ctx rt t r' hStor hImm hna hm.1.2 h')
            (fun r' h' => stmtEval_state table storNames immNames k n noAliasL ctx rt e r' hStor hImm hna hm.2 h') h
      | captureReturn _ body =>
          simp only [noStateMutCStmtE, Bool.and_eq_true] at hm
          exact captureReturn_keeps (fun r1 h1 => stmtEval_state table storNames immNames k n noAliasL ctx rt body r1 hStor hImm hna hm.2 h1) h
      | internalCall _ _ _ =>
          exact internalCall_keeps hStor hna hm
            (fun G rt1 r2 hnaC hmC h3 => stmtEval_state table storNames immNames k n _ { ctx with checked := true } rt1 G.body r2 hStor hImm hnaC hmC h3) h
      | _ => simp [noStateMutCStmtE] at hm

private theorem stmtEvalList_state (table : FunctionTable) (storNames immNames : List String) :
    ∀ (k n : Nat) (noAliasL : List String) (ctx : Context) (rt : Runtime) (ss : List CStmt) (r : Result),
      (∀ x, storNames.contains x = false → ctx.storageField? x = none) →
      (∀ x, immNames.contains x = false → ctx.immutableField? x = none) →
      NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals →
      ss.all (noStateMutCStmtE table storNames immNames noAliasL k) = true →
      Stmt.evalList n table ctx rt ss = pure r →
      ResKeepsState rt.state (fun x => noAliasL.contains x = true) r
  | _, _, _, _, rt, [], r, _, _, hna, _, h => by simp [Stmt.evalList] at h; cases h; exact ⟨rfl, hna⟩
  | k, n, noAliasL, ctx, rt, s :: ss, r, hStor, hImm, hna, hm, h => by
      simp only [List.all_cons, Bool.and_eq_true] at hm; rw [Stmt.evalList] at h
      obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h
      have hs1 := stmtEval_state table storNames immNames k n noAliasL ctx rt s r1 hStor hImm hna hm.1 h1
      cases r1 with
      | normal rt1 =>
          have hs2 := stmtEvalList_state table storNames immNames k n noAliasL ctx rt1 ss r hStor hImm hs1.2 hm.2 h2
          cases r with
          | normal rt2 | returned rt2 _ => exact ⟨hs2.1.trans hs1.1, hs2.2⟩
          | _ => trivial
      | _ => cases h2; exact hs1
end

/-- Public wrapper: any `noStateMutCStmtE` statement leaves `rt.state` unchanged on normal exit
    when `NoStorageAliasIn` holds for `noAliasL`. -/
theorem stmtEvals_noStateMutE {table : FunctionTable} {ctx : Context} {noAliasL : List String}
    {k : Nat} {s : CStmt}
    (hm : noStateMutCStmtE table (ctx.storageFields.map (·.name)) (ctx.immutableFields.map (·.name)) noAliasL k s = true)
    {rt rt' : Runtime} (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : StmtEvals table ctx rt s (.normal rt')) :
    rt'.state = rt.state ∧ NoStorageAliasIn (fun x => noAliasL.contains x = true) rt'.locals := by
  obtain ⟨n, hn⟩ := h
  have hStor : ∀ x, (ctx.storageFields.map (·.name)).contains x = false → ctx.storageField? x = none := by
    intro x hx; simp only [Context.storageField?]
    cases hf : ctx.storageFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : StorageField => f.name == x) hf)
        have : (ctx.storageFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  have hImm : ∀ x, (ctx.immutableFields.map (·.name)).contains x = false → ctx.immutableField? x = none := by
    intro x hx; simp only [Context.immutableField?]
    cases hf : ctx.immutableFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : ImmutableField => f.name == x) hf)
        have : (ctx.immutableFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  exact stmtEval_state table _ _ k n noAliasL ctx rt s (.normal rt') hStor hImm hna hm hn

/-- List version of `stmtEvals_noStateMutE`. -/
theorem stmtListEvals_noStateMutE {table : FunctionTable} {ctx : Context} {noAliasL : List String}
    {k : Nat} {ss : List CStmt}
    (hm : ss.all (noStateMutCStmtE table (ctx.storageFields.map (·.name)) (ctx.immutableFields.map (·.name)) noAliasL k) = true)
    {rt rt' : Runtime} (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : StmtListEvals table ctx rt ss (.normal rt')) :
    rt'.state = rt.state ∧ NoStorageAliasIn (fun x => noAliasL.contains x = true) rt'.locals := by
  obtain ⟨n, hn⟩ := h
  have hStor : ∀ x, (ctx.storageFields.map (·.name)).contains x = false → ctx.storageField? x = none := by
    intro x hx; simp only [Context.storageField?]
    cases hf : ctx.storageFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : StorageField => f.name == x) hf)
        have : (ctx.storageFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  have hImm : ∀ x, (ctx.immutableFields.map (·.name)).contains x = false → ctx.immutableField? x = none := by
    intro x hx; simp only [Context.immutableField?]
    cases hf : ctx.immutableFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : ImmutableField => f.name == x) hf)
        have : (ctx.immutableFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  exact stmtEvalList_state table _ _ k n noAliasL ctx rt ss (.normal rt') hStor hImm hna hm hn

/-- Return-exit version of `stmtEvals_noStateMutE`. -/
theorem stmtEvals_noStateMutE_ret {table : FunctionTable} {ctx : Context} {noAliasL : List String}
    {k : Nat} {s : CStmt}
    (hm : noStateMutCStmtE table (ctx.storageFields.map (·.name)) (ctx.immutableFields.map (·.name)) noAliasL k s = true)
    {rt rt' : Runtime} {vs : List Value}
    (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : StmtEvals table ctx rt s (.returned rt' vs)) :
    rt'.state = rt.state ∧ NoStorageAliasIn (fun x => noAliasL.contains x = true) rt'.locals := by
  obtain ⟨n, hn⟩ := h
  have hStor : ∀ x, (ctx.storageFields.map (·.name)).contains x = false → ctx.storageField? x = none := by
    intro x hx; simp only [Context.storageField?]
    cases hf : ctx.storageFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : StorageField => f.name == x) hf)
        have : (ctx.storageFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  have hImm : ∀ x, (ctx.immutableFields.map (·.name)).contains x = false → ctx.immutableField? x = none := by
    intro x hx; simp only [Context.immutableField?]
    cases hf : ctx.immutableFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : ImmutableField => f.name == x) hf)
        have : (ctx.immutableFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  exact stmtEval_state table _ _ k n noAliasL ctx rt s (.returned rt' vs) hStor hImm hna hm hn

/-- Return-exit version of `stmtListEvals_noStateMutE`. -/
theorem stmtListEvals_noStateMutE_ret {table : FunctionTable} {ctx : Context} {noAliasL : List String}
    {k : Nat} {ss : List CStmt}
    (hm : ss.all (noStateMutCStmtE table (ctx.storageFields.map (·.name)) (ctx.immutableFields.map (·.name)) noAliasL k) = true)
    {rt rt' : Runtime} {vs : List Value}
    (hna : NoStorageAliasIn (fun x => noAliasL.contains x = true) rt.locals)
    (h : StmtListEvals table ctx rt ss (.returned rt' vs)) :
    rt'.state = rt.state ∧ NoStorageAliasIn (fun x => noAliasL.contains x = true) rt'.locals := by
  obtain ⟨n, hn⟩ := h
  have hStor : ∀ x, (ctx.storageFields.map (·.name)).contains x = false → ctx.storageField? x = none := by
    intro x hx; simp only [Context.storageField?]
    cases hf : ctx.storageFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : StorageField => f.name == x) hf)
        have : (ctx.storageFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  have hImm : ∀ x, (ctx.immutableFields.map (·.name)).contains x = false → ctx.immutableField? x = none := by
    intro x hx; simp only [Context.immutableField?]
    cases hf : ctx.immutableFields.find? (fun f => f.name == x) with
    | none => rfl
    | some f =>
        have hmem := List.mem_of_find?_eq_some hf
        have hbeq : f.name = x := beq_iff_eq.mp (List.find?_some (p := fun f : ImmutableField => f.name == x) hf)
        have : (ctx.immutableFields.map (·.name)).contains x = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨f, hmem, hbeq⟩)
        rw [this] at hx; cases hx
  exact stmtEvalList_state table _ _ k n noAliasL ctx rt ss (.returned rt' vs) hStor hImm hna hm hn

end VeritySolidCore.Direct.Bytes
