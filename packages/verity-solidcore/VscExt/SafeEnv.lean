-- Generic library content. See README.md, section "Environment reads".
import VscExt.SafeX

/-!
# Environment reads in a byte-level-lifted statement (`VscExt.SafeEnv`)

The library lifts a source-level statement judgment to the byte level when SolidCore's step can
only change the state through a storage write (`StateEnvStep`). Its syntactic test on expressions,
`noStateMutExprE`, has no case for `Expr.env` (`block.timestamp`, `block.number`, `chainid`, …),
so a store of `uintN(block.timestamp)` into a packed lane, accepted at the source level by the
library's `storePacked`, was rejected at the byte level.

`envPure e`: `e` is an environment read under any chain of casts and unary operators, or a
`noStateMutExprE` expression. SolidCore evaluates `Expr.env w` to `pure (Value.word (w.eval ctx),
rt)` (or, for `gasleft`, after an `emitGasleft` request, also with the runtime unchanged), so
evaluating `e` leaves the runtime unchanged (`evalFuel_envPure`, by induction on the fuel; every
other expression form is the library's `exprEvalFuel_eq`).

`envSafe s`: `s` is `lv = e` (`noStateMutExprE lv`, `envPure e`) or `T x = e` (`envPure e`).
Its safety (`stmtEval_envSafe`) copies the library's `assign` / `varDecl` cases with `envPure`
for the right-hand side; the write itself is the library's `assignWrite_safe`.
`stmtOK_to_mutOKAE_env` is the library's single-statement lift with `envSafe`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes
open private ResStateEnvSafe solI_caught_ok assignWrite_safe from VeritySolidCore.Direct.Bytes.StateEnvSafeC
open private castOp_pure_eq memoryRefOrValueFuel_eq from VeritySolidCore.Direct.Bytes.NoStateMutC

set_option autoImplicit false

/-- An environment read under casts / unary operators, or a library-pure expression. -/
def envPure : CExpr → Bool
  | .env _ => true
  | .castOp _ _ a => envPure a
  | .unary _ a => envPure a
  | e => noStateMutExprE e

/-- Evaluating an `envPure` expression leaves the runtime unchanged. -/
theorem evalFuel_envPure (ctx : Context) : ∀ (fuel : Nat) (rt rt' : Runtime) (e : CExpr) (v : Value),
    envPure e = true → Expr.evalFuel fuel ctx rt e = pure (v, rt') → rt' = rt
  | 0, _, _, _, _, _, h => by cases h
  | k + 1, rt, rt', e, v, hm, h => by
      cases e with
      | env w =>
          simp only [Expr.evalFuel] at h
          split at h
          · obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h; cases hp; rfl
          · cases h; rfl
      | castOp _ _ a =>
          simp only [envPure] at hm; simp only [Expr.evalFuel] at h
          obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
          have hr1 := evalFuel_envPure ctx k rt r1 a _ hm h1; subst r1; exact castOp_pure_eq h2
      | unary _ a =>
          simp only [envPure] at hm; simp only [Expr.evalFuel] at h
          obtain ⟨⟨_, r1⟩, h1, h2⟩ := solI_bind_eq_pure h
          obtain ⟨_, _, hp⟩ := solI_bind_eq_pure h2; cases hp
          exact evalFuel_envPure ctx k rt r1 a _ hm h1
      | _ => exact exprEvalFuel_eq (k + 1) ctx rt rt' _ v (by simpa [envPure] using hm) h

theorem memRefOrValue_envPure (ctx : Context) : ∀ (fuel : Nat) (rt r1 : Runtime) (e : CExpr)
    (res1 : Option Nat) (res2 : Option Value), envPure e = true →
    Expr.memoryRefOrValueFuel fuel ctx rt e = pure (res1, res2, r1) → r1 = rt
  | 0, _, _, _, _, _, _, h => by rw [Expr.memoryRefOrValueFuel] at h; cases h
  | k + 1, rt, r1, e, res1, res2, hm, h => by
      cases e with
      | env _ | castOp _ _ _ | unary _ _ =>
          simp only [Expr.memoryRefOrValueFuel] at h
          obtain ⟨⟨_, r0⟩, h1, h2⟩ := solI_bind_eq_pure h; cases h2
          exact evalFuel_envPure ctx k rt r0 _ _ hm h1
      | _ => exact memoryRefOrValueFuel_eq ctx (k + 1) rt r1 _ res1 res2 (by simpa [envPure] using hm) h

theorem evalMemRefPres_envPure {ctx : Context} {rt r1 : Runtime} {e : CExpr} {v : Value}
    (he : envPure e = true) (h : Expr.evalMemoryRefPreserving ctx rt e = pure (v, r1)) : r1 = rt := by
  simp only [Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue] at h
  obtain ⟨⟨_, _, ra⟩, ha, hb⟩ := solI_bind_eq_pure h
  have hra := memRefOrValue_envPure ctx _ rt ra e _ _ he ha; subst ra
  dsimp only at hb; split at hb
  · cases hb; rfl
  · cases hb; rfl
  · exact evalFuel_envPure ctx _ rt r1 e v he hb

private theorem varDecl_safeY {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {ty : Ty} {x : String} {e : CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage) (hm : envPure e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.varDecl ty x (some e)) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h; obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨val, r1⟩
      have hrt := evalFuel_envPure ctx _ rt r1 e val hm (solI_caught_ok h1)
      subst r1; dsimp only at h2
      cases hc : ty.coerceValue? val with
      | none => simp only [hc] at h2; cases h2; trivial
      | some _ => simp only [hc] at h2; cases h2; exact StateEnvStep.refl hWF

private theorem assign_rhs_safeY {ctx : Context} {rt : Runtime} {lv : LValue} {e : CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hlv : noStateMutExprE lv.toExpr = true) (he : envPure e = true)
    (h : (do
      let rhs ← (if lv.wantsMemoryRefRhs rt then Expr.evalMemoryRefPreserving ctx rt e else Expr.eval ctx rt e).caught
      match rhs with
      | Except.ok (value, runtime') => do
          let target ← (lv.resolveWithRuntime ctx runtime').caught
          match target with
          | Except.ok (resolved, runtime'') =>
              match (if (match e with | .storageRead _ _ _ => true | .var name => (rt.lookupStorageBase? name).isSome | _ => false) = true then
                match resolved with
                | .storageField name => Runtime.storeStorageFieldWithDeepClear ctx runtime'' name value false
                | _ => match resolved.asStoragePath? with
                  | some (base, indexes) => Runtime.storeStorageBasePathWithDeepClear ctx runtime'' base indexes value false
                  | none => resolved.write ctx runtime'' value
                else resolved.write ctx runtime'' value) with
              | Except.ok updated => pure (Result.normal updated)
              | Except.error err => pure (Result.reverted rt err)
          | Except.error err => pure (Result.reverted rt err)
      | Except.error err => pure (Result.reverted rt err)) = pure r) :
    ResStateEnvSafe rt.state r := by
  obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 with
  | error _ => cases h2; trivial
  | ok p =>
      rcases p with ⟨val, r1⟩
      have hp1 := solI_caught_ok h1
      have hrt1 : r1 = rt := by
        split_ifs at hp1
        · exact evalMemRefPres_envPure he hp1
        · exact evalFuel_envPure ctx _ rt r1 e val he hp1
      subst r1; dsimp only at h2; obtain ⟨v2, h3, h4⟩ := solI_bind_eq_pure h2
      cases v2 with
      | error _ => cases h4; trivial
      | ok q =>
          rcases q with ⟨res, r2⟩
          have hp2 := solI_caught_ok h3
          simp only [LValue.resolveWithRuntime, Expr.resolveLValue] at hp2
          have hrt2 : r2 = rt := resolveLValueFuel_eq _ ctx rt r2 lv.toExpr res hlv hp2
          subst r2; dsimp only at h4
          split at h4
          · rename_i hw; cases h4; exact assignWrite_safe hWF hw
          · cases h4; trivial

private theorem assign_safeY {table : FunctionTable} {ctx : Context} {n : Nat}
    {rt : Runtime} {lv : LValue} {e : CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage)
    (hlv : noStateMutExprE lv.toExpr = true) (he : envPure e = true)
    (h : Stmt.eval (n + 1) table ctx rt (.assign lv e) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  cases lv with
  | var x =>
      cases e with
      | var y =>
          dsimp only at h; split at h
          · split at h
            · rename_i u ha; cases h
              have hst : u.state = rt.state := by
                unfold Runtime.assignLocalRaw? at ha; split at ha <;> cases ha; rfl
              dsimp only [ResStateEnvSafe]; rw [hst]; exact StateEnvStep.refl hWF
            · cases h; trivial
          · exact assign_rhs_safeY hWF hlv he h
      | _ => exact assign_rhs_safeY hWF hlv he h
  | _ => exact assign_rhs_safeY hWF hlv he h

/-- An assignment or a declaration whose right-hand side may read the environment. -/
def envSafe : CStmt → Bool
  | .assign lv e => noStateMutExprE lv.toExpr && envPure e
  | .varDecl _ _ (some e) => envPure e
  | _ => false

private theorem stmtEval_envSafe {table : FunctionTable} {ctx : Context} {rt : Runtime} {cs : CStmt}
    {r : Result} : ∀ (n : Nat), StorageMap.WF rt.state.storage → envSafe cs = true →
      Stmt.eval n table ctx rt cs = pure r → ResStateEnvSafe rt.state r
  | 0, _, _, h => by rw [Stmt.eval] at h; cases h
  | n + 1, hWF, hm, h => by
      cases cs with
      | assign _ _ => simp only [envSafe, Bool.and_eq_true] at hm; exact assign_safeY hWF hm.1 hm.2 h
      | varDecl _ _ oe =>
          cases oe with
          | none => simp [envSafe] at hm
          | some _ => exact varDecl_safeY hWF (by simpa [envSafe] using hm) h
      | _ => simp [envSafe] at hm

theorem stmtEvals_envSafe {table : FunctionTable} {ctx : Context} {rt rt' : Runtime} {cs : CStmt}
    (hWF : StorageMap.WF rt.state.storage) (hm : envSafe cs = true)
    (he : StmtEvals table ctx rt cs (.normal rt')) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_envSafe n hWF hm hn

theorem stmtEvals_envSafe_ret {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {vs : List Value} {cs : CStmt} (hWF : StorageMap.WF rt.state.storage) (hm : envSafe cs = true)
    (he : StmtEvals table ctx rt cs (.returned rt' vs)) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_envSafe n hWF hm hn

/-- The library's single-statement lift (`stmtOK_to_mutOKAE_ea`) with `envSafe`. -/
theorem stmtOK_to_mutOKAE_env {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List VeritySolidCore.Direct.MStmt} {s : CStmt}
    (hOK : StmtOK X S S' ft rv md ms s) (hfrSV : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms)
    (hmM : mutSafeMStmts X.fields ms = true) (hmC : envSafe s = true) :
    StmtOKAE X A gas ans true cap cap [] sv S S' ft rv md ms s := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := stmtOK_to_mutOKA (A := A) (gas := gas) (cap := cap) (ans := ans) hOK hmM
    (fun _ _ hWF he => stmtEvals_envSafe hWF hmC he)
    (fun _ _ _ hWF he => stmtEvals_envSafe_ret hWF hmC he) d0 d rt hR.base
  refine ⟨r, hC, hO, fun _ => ?_⟩
  cases hM : execStmtList X.oracle X.fields d ms with
  | «continue» d' =>
      cases r with
      | normal rt' =>
          rw [hM] at hO
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact ⟨fun v hv => by
            rw [execStmtList_preserves_unwritten_binding (hfrSV v hv) hM,
                hO.1.2.1.env.this.trans hR.base.srel.env.this.symm]
            exact hR.svOK v hv, (fun _ _ _ _ h => by simp at h), fun a => by rw [hc]; exact hR.code256 a⟩
      | returned _ _ =>
          obtain ⟨hc, _, _, _, _⟩ := execStmtList_mutSafe ms hmM hR.base.coh hM
          exact fun a => by rw [hc]; exact hR.code256 a
      | _ => trivial
  | _ => trivial

end VscExt
