-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.MemFrame

/-!
# Soundness of `frameS` under any answerer (`VscExt.MemFrameSound`)

Proves memory-frame L1 + L2 + L3 in answerer form (`StmtEvalsA` / `runAns ans`):
* `frameS_eval`: any statement accepted by `frameS table P sp k` with `sp ⊆ P`, `SPInv sp rt`,
  and `rt.locals ≠ []` satisfies `ResF P rt r` on any completed outcome `r`;
* `frameS_kept`: specialized to `.normal rt'` and `sp = []` (or arbitrary `sp` with `SPInv`),
  giving `Kept P rt rt'` (`MemFrame rt rt'` + same frame count + `KeepsX` for every `x ∈ P`).
-/

namespace VscExt

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

/-! ## Leaf statement cases (answerer form) -/

private theorem varDecl_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {ty : Ty} {y : String} {oe : Option CExpr}
    (hy : y ∉ P) (hL : rt.locals ≠ []) (hm : match oe with | none => True | some e => pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.varDecl ty y oe)) = .ok r) : ResF P rt r := by
  cases oe with
  | none => rw [Stmt.eval] at h; cases h; exact kept_declare hy hL
  | some e =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
      cases v1 with
      | error _ => cases h2; trivial
      | ok p =>
          rcases p with ⟨val, r1⟩
          have hrt := evalFuelA hm (runAns_caught_elim h1); subst r1; dsimp only at h2
          cases hc : ty.coerceValue? val with
          | none => simp only [hc] at h2; cases h2; trivial
          | some _ => simp only [hc] at h2; cases h2; exact kept_declare hy hL

private theorem memDecl_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {ty : Ty} {y : String} {oe : Option CExpr}
    (hy : y ∉ P) (hL : rt.locals ≠ []) (hm : match oe with | none => True | some e => pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.memoryVarDecl ty y oe)) = .ok r) : ResF P rt r := by
  cases oe with
  | none =>
      rw [Stmt.eval] at h; dsimp only at h; split at h <;> cases h
      · rename_i u hu; exact kept_declareMemoryLocal hy hL hu
      · trivial
  | some e =>
      rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
      cases v1 with
      | error _ => cases h2; trivial
      | ok p =>
          rcases p with ⟨a, b, r1⟩
          have hr1 := mrovA ctx ans _ hm (runAns_caught_elim h1); subst r1
          cases a with
          | some _ => dsimp only at h2; cases h2; exact kept_declare hy hL
          | none =>
              cases b with
              | some _ =>
                  dsimp only at h2; split at h2 <;> cases h2
                  · rename_i u hu; exact kept_declareMemoryLocal hy hL hu
                  · trivial
              | none =>
                  dsimp only at h2; obtain ⟨v2, h3, h4⟩ := runAns_bind_ok h2
                  cases v2 with
                  | error _ => cases h4; trivial
                  | ok q =>
                      rcases q with ⟨_, r2⟩
                      have hr2 := evalFuelA hm (runAns_caught_elim h3); subst r2; dsimp only at h4
                      split at h4 <;> cases h4
                      · rename_i u hu; exact kept_declareMemoryLocal hy hL hu
                      · trivial

private theorem localize_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {ty : Ty} {y : String} (hy : y ∉ P)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.memoryLocalize ty y)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> cases h
  · rename_i u hu
    unfold Runtime.localizeMemoryLocal at hu; split at hu
    · cases hu; exact Kept.refl P rt
    · rename_i ov _ _; cases hc : ty.coerceValue? ov with
      | none => simp [hc] at hu
      | some cv => simp only [hc] at hu; exact (kept_storedAlloc rt cv).trans (kept_assignRaw hy hu)
    · cases hu
  · trivial

private theorem requireCustom_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {c : CExpr} {err : String} {es : List CExpr}
    (hc : pureE c = true) (hes : es.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.requireCustom c err es)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨_, r1⟩
  have hrt := evalFuelA hc (runAns_caught_elim h1); subst r1; dsimp only at h2
  obtain ⟨v2, h3, h4⟩ := runAns_bind_ok h2
  cases v2 <;> (try cases h4; trivial)
  rename_i q; rcases q with ⟨_, r2⟩
  have hrt2 := evalListFuelA hes (runAns_caught_elim h3); subst r2; dsimp only at h4
  split at h4 <;> (try cases h4; trivial)
  split_ifs at h4
  · cases h4; exact Kept.refl P rt
  · split at h4 <;> (cases h4; trivial)

private theorem returnValues_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {es : List CExpr} (hes : es.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.returnValues es)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨_, r1⟩
      have hrt := evalReturnListA ctx ans _ hes (runAns_caught_elim h1); subst r1
      cases h2; exact Kept.refl P rt

private theorem revert_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {nm : String} {es : List CExpr}
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.revert nm es)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨_, _, h2⟩ := runAns_bind_ok h
  repeat' (first | (cases h2; trivial) | (split at h2))

private theorem sched_pureE {es : List CExpr} (hes : es.all pureE = true) (l : List Nat) :
    (l.filterMap fun i => es[i]?).all pureE = true := by
  rw [List.all_eq_true] at hes ⊢
  intro e he; obtain ⟨_, _, hi⟩ := List.mem_filterMap.mp he
  exact hes e (List.mem_of_getElem? hi)

private theorem emitEvent_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {nm : String} {es : List CExpr}
    (hes : es.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.emitEvent nm es)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨_, r1⟩
      have hr1 := evalListFuelA (sched_pureE hes _) (runAns_caught_elim h1); subst r1; dsimp only at h2
      split at h2 <;> (try (cases h2; trivial))
      split at h2
      · rename_i u hu; cases h2; exact Kept.of_keeps (emitEvent_keeps hu)
      · cases h2; trivial

/-! ## Storage-alias statements -/

private theorem storageAlias_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {y t : String} (hy : y ∉ P) (hL : rt.locals ≠ [])
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAlias y t)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; cases h; exact kept_declare hy hL

private theorem storageAliasFrom_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {y s : String} (hy : y ∉ P) (hL : rt.locals ≠ [])
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasFrom y s)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; split at h
  · cases h; exact kept_declare hy hL
  · cases h; trivial

private theorem storageAliasAssignFrom_A {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {P : List String} {rt : Runtime} {r : Result} {y s : String} (hy : y ∉ P)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasAssignFrom y s)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> (try cases h; trivial)
  split at h <;> (try cases h; trivial)
  rename_i u ha; cases h; exact kept_assignStorageRef hy ha

private theorem storageAliasAssignSlot_A {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {P : List String} {rt : Runtime} {r : Result} {y : String} {w : Word} {lay : StorageLayout}
    (hy : y ∉ P) (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasAssignSlot y w lay)) = .ok r) :
    ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> (try cases h; trivial)
  rename_i u ha; cases h; exact kept_assignStorageRef hy ha

private theorem storageAliasPath_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {y t : String} {is : List CExpr} (hy : y ∉ P)
    (hL : rt.locals ≠ []) (his : is.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasPath y t is)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨_, r1⟩
      have hrt := evalListFuelA his (runAns_caught_elim h1); subst r1; dsimp only at h2
      split at h2 <;> cases h2
      · exact kept_declare hy hL
      · trivial

private theorem storageAliasFromPath_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {y s : String} {is : List CExpr} (hy : y ∉ P)
    (hL : rt.locals ≠ []) (his : is.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasFromPath y s is)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; split at h; swap; · cases h; trivial
  obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨_, r1⟩
      have hrt := evalListFuelA his (runAns_caught_elim h1); subst r1; dsimp only at h2
      split at h2 <;> cases h2
      · exact kept_declare hy hL
      · trivial

private theorem storageAliasAssignFromPath_A {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {n : Nat} {P : List String} {rt : Runtime} {r : Result} {y s : String} {is : List CExpr} (hy : y ∉ P)
    (his : is.all pureE = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.storageAliasAssignFromPath y s is)) = .ok r) :
    ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; split at h; swap; · cases h; trivial
  obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨_, r1⟩
      have hrt := evalListFuelA his (runAns_caught_elim h1); subst r1; dsimp only at h2
      split at h2 <;> (try cases h2; trivial)
      split at h2 <;> cases h2
      · rename_i u ha; exact kept_assignStorageRef hy ha
      · trivial

/-! ## Assignment cases (`var x`, `storage f`, `p[w]` through storage pointer) -/

private theorem store_A {ctx : Context} {ss : Bool} {t : ResolvedLValue} {v : Value} {rt u : Runtime}
    (P : List String) (ht : isStorageT t = true ∨ ∃ x, t = .local x ∧ x ∉ P)
    (hu : assignStore ctx ss t v rt = .ok u) : Kept P rt u := by
  rcases ht with hs | ⟨x, rfl, hx⟩
  · exact Kept.of_keeps (assignWrite_keeps hs hu)
  · have : rt.assignLocal? x v = some u := by
      cases hw : rt.assignLocal? x v with
      | none => cases ss <;> simp [assignStore, ResolvedLValue.asStoragePath?, ResolvedLValue.write, hw] at hu
      | some u' =>
          cases ss <;> simp [assignStore, ResolvedLValue.asStoragePath?, ResolvedLValue.write, hw] at hu <;>
            simp [hu]
    exact kept_assignLocal hx this

private theorem rhs_A {ctx : Context} {ans : Answerer} {rt r1 : Runtime} {b : Bool} {e : CExpr} {v : Value}
    (hm : pureE e = true)
    (h : runAns ans (if b = true then Expr.evalMemoryRefPreserving ctx rt e else Expr.eval ctx rt e).caught =
      .ok (.ok (v, r1))) : r1 = rt := by
  have h' := runAns_caught_elim h; split at h'
  · exact evalMemRefA hm h'
  · exact evalFuelA hm h'

private theorem resolveVar_A {ctx : Context} {ans : Answerer} {rt r2 : Runtime} {x : String}
    {t : ResolvedLValue}
    (h : runAns ans ((LValue.var x).resolveWithRuntime ctx rt).caught = .ok (.ok (t, r2))) :
    r2 = rt ∧ (isStorageT t = true ∨ t = .local x) := by
  have h' := runAns_caught_elim h
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr] at h'
  rw [Expr.resolveLValueFuel] at h'; split at h'
  · cases h'; exact ⟨rfl, Or.inl rfl⟩
  · cases h'; exact ⟨rfl, Or.inl rfl⟩
  · split at h'
    · cases h'; exact ⟨rfl, Or.inr rfl⟩
    · cases h'

private theorem resolveStorage_A {ctx : Context} {ans : Answerer} {rt r2 : Runtime} {f : String}
    {t : ResolvedLValue}
    (h : runAns ans ((LValue.storage f).resolveWithRuntime ctx rt).caught = .ok (.ok (t, r2))) :
    r2 = rt ∧ isStorageT t = true := by
  have h' := runAns_caught_elim h
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr, Expr.resolveLValueFuel] at h'
  cases h'; exact ⟨rfl, rfl⟩

private theorem resolveVarSP_A {ctx : Context} {ans : Answerer} {fuel : Nat} {rt r2 : Runtime}
    {y : String} {t : ResolvedLValue} {v : Value} (hy : rt.lookupLocal? y = some v) (hv : isSPtr v = true)
    (h : runAns ans (Expr.resolveLValueFuel fuel ctx rt (.var y)) = .ok (t, r2)) :
    r2 = rt ∧ ((∃ nm, t = .storageField nm) ∨ ∃ s l, t = .storageSlotPath s l []) := by
  cases fuel with
  | zero => rw [Expr.resolveLValueFuel] at h; cases h
  | succ _ =>
      rw [Expr.resolveLValueFuel] at h; try dsimp only at h
      have hb : rt.lookupStorageBase? y ≠ none := by
        unfold Runtime.lookupStorageBase?; rw [hy]; cases v <;> simp [isSPtr] at hv <;> simp
      split at h
      · cases h; exact ⟨rfl, Or.inl ⟨_, rfl⟩⟩
      · cases h; exact ⟨rfl, Or.inr ⟨_, _, rfl⟩⟩
      · exact absurd ‹_› hb

private theorem resolveIdx_A {ctx : Context} {ans : Answerer} {rt r2 : Runtime} {y : String} {w : Word}
    {t : ResolvedLValue} {v : Value} (hy : rt.lookupLocal? y = some v) (hv : isSPtr v = true)
    (h : runAns ans ((LValue.index (.var y) (.word w)).resolveWithRuntime ctx rt).caught = .ok (.ok (t, r2))) :
    r2 = rt ∧ isStorageT t = true := by
  have h' := runAns_caught_elim h
  simp only [LValue.resolveWithRuntime, Expr.resolveLValue, LValue.toExpr] at h'
  rw [Expr.resolveLValueFuel] at h'; dsimp only at h'
  obtain ⟨⟨bt, r1⟩, h1, h2⟩ := runAns_bind_ok h'
  obtain ⟨hr1, hbt⟩ := resolveVarSP_A hy hv h1; subst r1
  obtain ⟨⟨_, r3⟩, h3, h4⟩ := runAns_bind_ok h2
  have hr3 := evalFuelA (e := .word w) rfl h3; subst r3
  rcases hbt with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> (dsimp only at h4; cases h4; exact ⟨rfl, rfl⟩)

private theorem tail_A {ans : Answerer} {P : List String} {rt : Runtime} {r : Result}
    {rhs : SolI (Value × Runtime)} {res : Runtime → SolI (ResolvedLValue × Runtime)}
    {st : ResolvedLValue → Value → Runtime → Except RevertData Runtime}
    (hrhs : ∀ v r1, runAns ans rhs.caught = .ok (.ok (v, r1)) → r1 = rt)
    (hres : ∀ t r2, runAns ans (res rt).caught = .ok (.ok (t, r2)) →
      r2 = rt ∧ (isStorageT t = true ∨ ∃ x, t = .local x ∧ x ∉ P))
    (hst : ∀ t v u, (isStorageT t = true ∨ ∃ x, t = .local x ∧ x ∉ P) → st t v rt = .ok u →
      Kept P rt u)
    (h : runAns ans (do
      let d ← rhs.caught
      match d with
      | .ok (value, runtime') => do
          let d2 ← (res runtime').caught
          match d2 with
          | .ok (resolved, runtime'') =>
              match st resolved value runtime'' with
              | .ok updated => pure (Result.normal updated)
              | .error err => pure (Result.reverted rt err)
          | .error err => pure (Result.reverted rt err)
      | .error err => pure (Result.reverted rt err)) = .ok r) : ResF P rt r := by
  obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨val, r1⟩; have hr1 := hrhs _ _ h1; subst r1; dsimp only at h2
      obtain ⟨v2, h3, h4⟩ := runAns_bind_ok h2
      cases v2 with
      | error _ => cases h4; trivial
      | ok q =>
          rcases q with ⟨t, r2⟩; obtain ⟨hr2, ht⟩ := hres t r2 h3; subst r2; dsimp only at h4
          split at h4
          · rename_i u hu; cases h4; exact hst t val u ht hu
          · cases h4; trivial

private theorem assignVar_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {x : String} {e : CExpr} (hx : x ∉ P)
    (hm : pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign (.var x) e)) = .ok r) : ResF P rt r := by
  have hres : ∀ t r2, runAns ans ((LValue.var x).resolveWithRuntime ctx rt).caught = .ok (.ok (t, r2)) →
      r2 = rt ∧ (isStorageT t = true ∨ ∃ x', t = .local x' ∧ x' ∉ P) := fun _ _ h3 =>
    (resolveVar_A h3).imp_right fun ht => ht.imp_right fun heq => ⟨x, heq, hx⟩
  have hst : ∀ t v u, (isStorageT t = true ∨ ∃ x', t = .local x' ∧ x' ∉ P) →
      ∀ ss, assignStore ctx ss t v rt = .ok u → Kept P rt u := fun _ _ _ ht _ hu => store_A P ht hu
  rw [Stmt.eval] at h; dsimp only at h; split at h
  · rename_i _ _ heq; cases heq; split at h
    · split at h
      · rename_i u hu; cases h; exact kept_assignRaw hx hu
      · cases h; trivial
    · exact tail_A (fun _ _ h1 => rhs_A hm h1) hres (fun t v u ht hu => hst t v u ht _ hu) h
  · exact tail_A (fun _ _ h1 => rhs_A hm h1) hres (fun t v u ht hu => hst t v u ht _ hu) h

private theorem assignStorage_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {f : String} {e : CExpr} (hm : pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign (.storage f) e)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  exact tail_A (fun _ _ h1 => rhs_A hm h1)
    (fun _ _ h3 => (resolveStorage_A h3).imp_right Or.inl)
    (fun _ _ _ ht hu => store_A (ss := _) P ht hu) h

private theorem assignIdx_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {y : String} {w : Word} {e : CExpr} {v : Value}
    (hy : rt.lookupLocal? y = some v) (hv : isSPtr v = true) (hm : pureE e = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign (.index (.var y) (.word w)) e)) = .ok r) :
    ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  exact tail_A (fun _ _ h1 => rhs_A hm h1)
    (fun _ _ h3 => (resolveIdx_A hy hv h3).imp_right Or.inl)
    (fun _ _ _ ht hu => store_A (ss := _) P ht hu) h

/-! ## Control flow, internal calls, and external calls (L2) -/

private theorem ifElse_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {c : CExpr} {t e : CStmt} (hc : pureE c = true)
    (ht : runAns ans (Stmt.eval n table ctx rt t) = .ok r → ResF P rt r)
    (he : runAns ans (Stmt.eval n table ctx rt e) = .ok r → ResF P rt r)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.ifElse c t e)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨_, r1⟩
  have hrt := evalFuelA hc (runAns_caught_elim h1); subst r1; dsimp only at h2
  split at h2 <;> (try cases h2; trivial)
  split_ifs at h2
  · exact ht h2
  · exact he h2

private theorem captureReturn_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {outs : List String} {body : CStmt}
    (hout : outsOK P outs = true)
    (hb : ∀ r1, runAns ans (Stmt.eval n table ctx rt body) = .ok r1 → ResF P rt r1)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.captureReturn outs body)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
  have hs := hb r1 h1
  cases r1 with
  | returned rt1 vs =>
      dsimp only at h2; split at h2; · cases h2; exact hs
      · cases ha : rt1.assignNamedValues? outs vs with
        | none => simp only [ha] at h2; cases h2; trivial
        | some u => simp only [ha] at h2; cases h2; exact (show Kept P rt rt1 from hs).trans (kept_assignNamed hout ha)
  | _ => cases h2; exact hs

private theorem callAssign_A {ans : Answerer} {P : List String} {rt rtB : Runtime} {outs : List String}
    {ws : List Value} {r : Result} (hout : outsOK P outs = true) (hs : Kept P rt rtB)
    (h : runAns ans (internalCallAssign rtB outs ws) = .ok r) : ResF P rt r := by
  unfold internalCallAssign at h; split at h
  · cases h; exact hs
  · split at h <;> cases h
    · rename_i u hu; exact hs.trans (kept_assignNamedRef hout hu)
    · trivial

private theorem callFinish_A {ans : Answerer} {P : List String} {rt rtIn : Runtime} {G : InternalFunction}
    {outs : List String} {r1 r : Result} (hout : outsOK P outs = true) (hs1 : ResF [] rtIn r1)
    (hIn : MemFrame rt rtIn) (h : runAns ans (internalCallFinish G outs rt.locals r1) = .ok r) :
    ResF P rt r := by
  cases r1 with
  | reverted _ _ | broke _ | continued _ | selfdestructed _ => cases h; trivial
  | normal _ =>
      dsimp only [internalCallFinish] at h; split at h
      · exact callAssign_A hout (Kept.restore (hIn.trans hs1.1)) h
      · cases h; trivial
  | returned _ _ =>
      dsimp only [internalCallFinish] at h; split at h
      · exact callAssign_A hout (Kept.restore (hIn.trans hs1.1)) h
      · cases h; trivial

private theorem internalCall_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {outs : List String} {fn : String}
    {args : List CExpr} {G : InternalFunction} (hout : outsOK P outs = true)
    (hargs : args.all noStateMutExprE = true) (hlu : table.lookup? fn = some G)
    (hbody : ∀ rt0 r1, rt0.locals ≠ [] →
      runAns ans (Stmt.eval n table { ctx with checked := true } rt0 G.body) = .ok r1 → ResF [] rt0 r1)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.internalCall outs fn args)) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := runAns_bind_ok h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨vs, r1⟩
      have hp := runAns_caught_elim h1; simp only [Expr.evalRefArgList] at hp
      have hrt := evalRefArgListA _ args hargs hp; subst r1; simp only [hlu] at h2
      cases hen : internalCallEnter? G vs rt with
      | none => simp only [hen] at h2; cases h2; trivial
      | some pIn =>
          obtain ⟨rtIn, savedLocals⟩ := pIn; simp only [hen] at h2
          unfold internalCallEnter? at hen; split at hen <;> cases hen
          obtain ⟨r1, hb1, hb2⟩ := runAns_bind_ok h2
          exact callFinish_A hout (hbody _ r1 (List.cons_ne_nil _ _) hb1) (MemFrame.of_eq rfl rfl) hb2

private theorem findMatch_nil (raw : List Byte) : TryCatchClause.findMatch? raw [] = none := by
  unfold TryCatchClause.findMatch?; cases revertClassify raw <;> rfl

private theorem afterCall_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {rets : List BindingDecl} {cls : List AbiCleanup}
    {body : CStmt} {cr : LowLevelCallResult} {st : State}
    (hb : ∀ rt0 r1, rt0.locals ≠ [] → runAns ans (Stmt.eval n table ctx rt0 body) = .ok r1 → ResF P rt0 r1)
    (h : runAns ans (if cr.success = true then
          match abiDecodeValuesExcept? (rets.map BindingDecl.ty) (cr.output.map normByte) with
          | .ok decoded =>
              if AbiCleanups.acceptOrUnspecified cls decoded = true then
                match BindingDecl.bindArgs? rets decoded with
                | some frame => do
                    let result ← Stmt.eval n table ctx
                      (({ rt with state := st }.recordExternalInteraction
                        (ExternalInteraction.lowLevelCall cr)).withFrame frame) body
                    pure (result.mapRuntime Runtime.popScope)
                | none => pure (Result.reverted ({ rt with state := st }.recordExternalInteraction
                    (ExternalInteraction.lowLevelCall cr)) RevertData.typeMismatch)
              else pure (Result.reverted ({ rt with state := st }.recordExternalInteraction
                    (ExternalInteraction.lowLevelCall cr)) RevertData.empty)
          | .error rd => pure (Result.reverted ({ rt with state := st }.recordExternalInteraction
                    (ExternalInteraction.lowLevelCall cr)) rd)
        else
          match TryCatchClause.findMatch? (cr.output.map normByte) [] with
          | some (frame, body) => do
              let result ← Stmt.eval n table ctx
                (({ rt with state := st }.recordExternalInteraction
                  (ExternalInteraction.lowLevelCall cr)).withFrame frame) body
              pure (result.mapRuntime Runtime.popScope)
          | none => pure (Result.reverted ({ rt with state := st }.recordExternalInteraction
              (ExternalInteraction.lowLevelCall cr)) (RevertData.fromRawBytes (cr.output.map normByte)))) =
        .ok r) : ResF P rt r := by
  split at h
  · split at h <;> (try (cases h; trivial))
    split at h <;> (try (cases h; trivial))
    split at h <;> (try (cases h; trivial))
    obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h; cases h2
    have hs := ResF.popAny (hb _ r1 (List.cons_ne_nil _ _) h1)
    exact ResF.trans (Kept.of_eq rfl rfl rfl) hs
  · rw [findMatch_nil] at h; cases h; trivial

private theorem tryExternalCall_A {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {P : List String} {rt : Runtime} {r : Result} {kind : LowLevelCallKind} {t cd v : CExpr}
    {gf ct : Bool} {rets : List BindingDecl} {cls : List AbiCleanup} {body : CStmt}
    (hT : pureE t = true) (hC : pureE cd = true) (hV : pureE v = true)
    (hb : ∀ rt0 r1, rt0.locals ≠ [] → runAns ans (Stmt.eval n table ctx rt0 body) = .ok r1 → ResF P rt0 r1)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt
      (.tryExternalCall kind t cd v none gf ct rets cls body [])) = .ok r) : ResF P rt r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h; swap; · cases h; trivial
  rename_i _ r1 ht; have := byCtx_pureE hT ht; subst this
  split at h; swap; · cases h; trivial
  split at h; swap; · cases h; trivial
  rename_i _ ro heq1
  have hro : ro = r1 := by
    split at heq1
    · split at heq1
      · cases heq1; exact byCtx_pureE hV ‹_›
      · cases heq1
    · cases heq1
  subst hro
  split at h; swap; · cases h; trivial
  rename_i hcd; have := byCtx_pureE hC hcd; subst this
  split at h; swap; · cases h; trivial
  split at h; · cases h; trivial
  obtain ⟨⟨_, _⟩, _, h2⟩ := runAns_bind_ok h
  exact afterCall_A hb h2

/-! ## The fuel induction and headline frame theorems -/

private theorem lookup_declare_self (L : LocalEnv) (y : String) (v : Value) :
    LocalEnv.lookup? (LocalEnv.declare L y v) y = some v := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]

private theorem aliasFrom_sptr {table : FunctionTable} {ctx : Context} {ans : Answerer} {n : Nat}
    {rt rt1 : Runtime} {y s : String}
    (h : runAns ans (Stmt.eval n table ctx rt (.storageAliasFrom y s)) = .ok (.normal rt1)) :
    ∃ v, rt1.lookupLocal? y = some v ∧ isSPtr v = true := by
  cases n with
  | zero => rw [Stmt.eval] at h; cases h
  | succ _ =>
      rw [Stmt.eval] at h; dsimp only at h; split at h
      · rename_i base _; cases h
        exact ⟨base.toRefValue, lookup_declare_self _ _ _, by cases base <;> rfl⟩
      · cases h

private theorem aliasDecl_some {s : CStmt} {y : String} (h : aliasDecl? s = some y) :
    ∃ src, s = .storageAliasFrom y src := by
  cases s <;> simp [aliasDecl?] at h; subst h; exact ⟨_, rfl⟩

private def SoundAt (table : FunctionTable) (k : Nat) : Prop :=
  ∀ (n : Nat) (ctx : Context) (ans : Answerer) (P sp : List String) (rt : Runtime) (s : CStmt) (r : Result),
    frameS table P sp k s = true → (∀ y ∈ sp, y ∈ P) → SPInv sp rt → rt.locals ≠ [] →
    runAns ans (Stmt.eval n table ctx rt s) = .ok r → ResF P rt r

private def SoundLAt (table : FunctionTable) (k : Nat) : Prop :=
  ∀ (n : Nat) (ctx : Context) (ans : Answerer) (P sp : List String) (rt : Runtime) (ss : List CStmt)
    (r : Result), frameLWith (fun P' sp' s => frameS table P' sp' k s) P sp ss = true →
    (∀ y ∈ sp, y ∈ P) → SPInv sp rt → rt.locals ≠ [] →
    runAns ans (Stmt.evalList n table ctx rt ss) = .ok r → ResF P rt r

private theorem soundL_of {table : FunctionTable} {k : Nat} (hS : SoundAt table k) : SoundLAt table k := by
  intro n ctx ans P sp rt ss
  induction ss generalizing P sp rt with
  | nil => intro r _ _ _ _ h; rw [Stmt.evalList] at h; cases h; exact Kept.refl P rt
  | cons s ss ih =>
      intro r hm hsp hI hL h
      simp only [frameLWith, Bool.and_eq_true] at hm
      rw [Stmt.evalList] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h
      have hs1 := hS n ctx ans P sp rt s r1 hm.1 hsp hI hL h1
      cases r1 with
      | normal rt1 =>
          have hk : Kept P rt rt1 := hs1
          cases hal : aliasDecl? s with
          | none =>
              simp only [hal] at hm
              exact ResF.trans hk (ih P sp rt1 r hm.2 hsp (hI.of_kept hk hsp) (Kept.ne_nil hk hL) h2)
          | some y =>
              simp only [hal] at hm; obtain ⟨src, rfl⟩ := aliasDecl_some hal
              have hI' : SPInv (y :: sp) rt1 := by
                intro z hz; rcases List.mem_cons.mp hz with rfl | hz
                · exact aliasFrom_sptr h1
                · exact hI.of_kept hk hsp z hz
              have hr := ih (y :: P) (y :: sp) rt1 r hm.2
                (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz
                                · exact List.mem_cons_self
                                · exact List.mem_cons_of_mem _ (hsp z hz)) hI' (Kept.ne_nil hk hL) h2
              exact ResF.trans hk (ResF.mono hr (fun z hz => List.mem_cons_of_mem _ hz))
      | _ => cases h2; exact hs1

private def isAliasStmt : CStmt → Bool
  | .storageAlias _ _ | .storageAliasFrom _ _ | .storageAliasPath _ _ _ | .storageAliasFromPath _ _ _
  | .storageAliasAssignFrom _ _ | .storageAliasAssignSlot _ _ _ | .storageAliasAssignFromPath _ _ _ => true
  | _ => false

private def needsCase : CStmt → Bool
  | .assign _ _ | .internalCall _ _ _ | .tryExternalCall _ _ _ _ _ _ _ _ _ _ _ | .block _
  | .unchecked _ | .ifElse _ _ _ | .captureReturn _ _ | .varDecl _ _ _ | .memoryVarDecl _ _ _ => true
  | _ => false

private theorem step_alias {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {r : Result} {s : CStmt} (hL : rt.locals ≠ [])
    (hs : isAliasStmt s = true) (hm : frameS table P sp (k + 1) s = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt s) = .ok r) : ResF P rt r := by
  cases s <;> simp only [isAliasStmt] at hs <;> (try cases hs) <;>
    simp only [frameS, Bool.and_eq_true, Bool.not_eq_true'] at hm <;>
    first
    | exact storageAlias_A (not_mem_of_contains_false hm) hL h
    | exact storageAliasFrom_A (not_mem_of_contains_false hm) hL h
    | exact storageAliasPath_A (not_mem_of_contains_false hm.1) hL hm.2 h
    | exact storageAliasFromPath_A (not_mem_of_contains_false hm.1) hL hm.2 h
    | exact storageAliasAssignFrom_A (not_mem_of_contains_false hm) h
    | exact storageAliasAssignSlot_A (not_mem_of_contains_false hm) h
    | exact storageAliasAssignFromPath_A (not_mem_of_contains_false hm.1) hm.2 h

private theorem step_leaf {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {r : Result} {s : CStmt}
    (hs : isAliasStmt s = false) (hc : needsCase s = false) (hm : frameS table P sp (k + 1) s = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt s) = .ok r) : ResF P rt r := by
  cases s <;> simp only [isAliasStmt, needsCase] at hs hc <;> (try cases hs) <;> (try cases hc) <;>
    simp only [frameS, Bool.and_eq_true, Bool.not_eq_true'] at hm <;>
    first
    | (rw [Stmt.eval] at h; cases h; exact Kept.refl P rt)
    | exact localize_A (not_mem_of_contains_false hm) h
    | exact requireCustom_A hm.1 hm.2 h
    | exact revert_A h
    | exact emitEvent_A hm h
    | exact returnValues_A hm h
    | cases hm

private theorem step_assign {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {r : Result} {lv : LValue} {e : CExpr}
    (hm : frameS table P sp (k + 1) (.assign lv e) = true) (hI : SPInv sp rt)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt (.assign lv e)) = .ok r) : ResF P rt r := by
  cases lv with
  | var _ =>
      simp only [frameS, Bool.and_eq_true, Bool.not_eq_true'] at hm
      exact assignVar_A (not_mem_of_contains_false hm.1) hm.2 h
  | storage _ =>
      simp only [frameS] at hm; exact assignStorage_A hm h
  | index b i =>
      cases b with
      | var y =>
          cases i with
          | word _ =>
              simp only [frameS, Bool.and_eq_true] at hm
              obtain ⟨_, hv, hs⟩ := hI y (List.contains_iff_mem.mp hm.1)
              exact assignIdx_A hv hs hm.2 h
          | _ => simp [frameS] at hm
      | _ => simp [frameS] at hm
  | _ => simp [frameS] at hm

private theorem step_calls {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {r : Result} {s : CStmt} (hS : SoundAt table k)
    (hc : (∃ outs fn args, s = .internalCall outs fn args) ∨
      ∃ kind t cd v g gf ct rets cls body cl, s = .tryExternalCall kind t cd v g gf ct rets cls body cl)
    (hm : frameS table P sp (k + 1) s = true)
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt s) = .ok r) : ResF P rt r := by
  rcases hc with ⟨_, fn, _, rfl⟩ | ⟨_, _, _, _, g, _, _, _, _, _, cl, rfl⟩
  · simp only [frameS, Bool.and_eq_true] at hm
    cases hlu : table.lookup? fn with
    | none => simp only [hlu] at hm; cases hm.2
    | some G =>
        simp only [hlu] at hm
        exact internalCall_A hm.1.1 hm.1.2 hlu (fun rt0 r1 h0 hb =>
          hS n _ ans [] [] rt0 G.body r1 hm.2 (fun _ h => by cases h) (SPInv.nil rt0) h0 hb) h
  · cases g with
    | some _ => simp [frameS] at hm
    | none =>
        cases cl with
        | cons _ _ => simp [frameS] at hm
        | nil =>
            simp only [frameS, Bool.and_eq_true] at hm
            obtain ⟨⟨⟨⟨hT, hC⟩, hV⟩, _⟩, hB⟩ := hm
            exact tryExternalCall_A hT hC hV (fun rt0 r1 h0 hb =>
              hS n ctx ans P [] rt0 _ r1 hB (fun _ h => by cases h) (SPInv.nil rt0) h0 hb) h

private theorem step_case {table : FunctionTable} {k : Nat} (hS : SoundAt table k) (hSL : SoundLAt table k)
    {ctx : Context} {ans : Answerer} {n : Nat} {P sp : List String} {rt : Runtime} {r : Result}
    {s : CStmt} (hc : needsCase s = true) (hm : frameS table P sp (k + 1) s = true)
    (hsp : ∀ y ∈ sp, y ∈ P) (hI : SPInv sp rt) (hL : rt.locals ≠ [])
    (h : runAns ans (Stmt.eval (n + 1) table ctx rt s) = .ok r) : ResF P rt r := by
  cases s <;> simp only [needsCase] at hc <;> (try cases hc)
  case assign => exact step_assign hm hI h
  case internalCall => exact step_calls hS (Or.inl ⟨_, _, _, rfl⟩) hm h
  case tryExternalCall => exact step_calls hS (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩) hm h
  case block ss =>
    rw [Stmt.eval] at h; obtain ⟨r1, h1, h2⟩ := runAns_bind_ok h; cases h2; simp only [frameS] at hm
    exact ResF.popAny (f := []) (hSL n ctx ans P sp rt.pushScope ss r1 hm hsp (SPInv.push hI) (List.cons_ne_nil _ _) h1)
  case unchecked b =>
    rw [Stmt.eval] at h; simp only [frameS] at hm; exact hS n _ ans P sp rt b r hm hsp hI hL h
  case ifElse c t e =>
    simp only [frameS, Bool.and_eq_true] at hm
    exact ifElse_A hm.1.1 (hS n ctx ans P sp rt t r hm.1.2 hsp hI hL) (hS n ctx ans P sp rt e r hm.2 hsp hI hL) h
  case captureReturn outs b =>
    simp only [frameS, Bool.and_eq_true] at hm
    exact captureReturn_A hm.1 (fun r1 h1 => hS n ctx ans P sp rt b r1 hm.2 hsp hI hL h1) h
  case varDecl _ _ oe =>
    cases oe with
    | none => simp only [frameS, Bool.not_eq_true'] at hm; exact varDecl_A (not_mem_of_contains_false hm) hL trivial h
    | some _ => simp only [frameS, Bool.and_eq_true, Bool.not_eq_true'] at hm; exact varDecl_A (not_mem_of_contains_false hm.1) hL hm.2 h
  case memoryVarDecl _ _ oe =>
    cases oe with
    | none => simp only [frameS, Bool.not_eq_true'] at hm; exact memDecl_A (not_mem_of_contains_false hm) hL trivial h
    | some _ => simp only [frameS, Bool.and_eq_true, Bool.not_eq_true'] at hm; exact memDecl_A (not_mem_of_contains_false hm.1) hL hm.2 h

private theorem sound_step {table : FunctionTable} {k : Nat} (hS : SoundAt table k) (hSL : SoundLAt table k) :
    SoundAt table (k + 1) := by
  intro n ctx ans P sp rt s r hm hsp hI hL h
  cases n with
  | zero => rw [Stmt.eval] at h; cases h
  | succ _ =>
      cases hal : isAliasStmt s
      · cases hcs : needsCase s
        · exact step_leaf hal hcs hm h
        · exact step_case hS hSL hcs hm hsp hI hL h
      · exact step_alias hL hal hm h

private theorem sound_all (table : FunctionTable) : ∀ k, SoundAt table k
  | 0 => fun _ _ _ _ _ _ _ _ hm => by simp [frameS] at hm
  | k + 1 => sound_step (sound_all table k) (soundL_of (sound_all table k))

/-- **Frame soundness (any result, arbitrary storage-pointer set `sp ⊆ P`).** -/
theorem frameS_eval {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {s : CStmt} {r : Result}
    (hm : frameS table P sp k s = true) (hsp : ∀ y ∈ sp, y ∈ P) (hI : SPInv sp rt)
    (hL : rt.locals ≠ []) (h : runAns ans (Stmt.eval n table ctx rt s) = .ok r) : ResF P rt r :=
  sound_all table k n ctx ans P sp rt s r hm hsp hI hL h

/-- **Frame soundness for statement lists (any result).** -/
theorem frameL_eval {table : FunctionTable} {ctx : Context} {ans : Answerer} {n k : Nat}
    {P sp : List String} {rt : Runtime} {ss : List CStmt} {r : Result}
    (hm : frameLWith (fun P' sp' s => frameS table P' sp' k s) P sp ss = true)
    (hsp : ∀ y ∈ sp, y ∈ P) (hI : SPInv sp rt) (hL : rt.locals ≠ [])
    (h : runAns ans (Stmt.evalList n table ctx rt ss) = .ok r) : ResF P rt r :=
  soundL_of (sound_all table k) n ctx ans P sp rt ss r hm hsp hI hL h

/-- **Headline frame theorem (L1 + L2 + L3, answerer form, with storage pointers `sp ⊆ P`).** -/
theorem frameS_kept_sp {table : FunctionTable} {ctx : Context} {ans : Answerer} {P sp : List String}
    {k : Nat} {rt rt' : Runtime} {s : CStmt} (hm : frameS table P sp k s = true)
    (hsp : ∀ y ∈ sp, y ∈ P) (hI : SPInv sp rt) (hL : rt.locals ≠ [])
    (h : StmtEvalsA ans table ctx rt s (.normal rt')) : Kept P rt rt' := by
  obtain ⟨n, hn⟩ := h
  exact frameS_eval hm hsp hI hL (hn n (le_refl _))

/-- **Headline frame theorem (L1 + L2 + L3, answerer form, `sp = []`).** -/
theorem frameS_kept {table : FunctionTable} {ctx : Context} {ans : Answerer} {P : List String}
    {k : Nat} {rt rt' : Runtime} {s : CStmt} (hm : frameS table P [] k s = true) (hL : rt.locals ≠ [])
    (h : StmtEvalsA ans table ctx rt s (.normal rt')) : Kept P rt rt' :=
  frameS_kept_sp hm (fun _ h => by cases h) (SPInv.nil rt) hL h

end VscExt
