-- Generic library content. See README.md, section W2.
import VscExt.Public
import VeritySolidCore.Direct.Bytes.StateEnvSafeC

/-!
# Storage-pointer preludes at the byte level (`VscExt.SafeX`)

A function that reaches a struct member through a mapping keeps a *storage-pointer prelude*:
an internal accessor `function _get(K k) internal view returns (S storage r) { r = _root().m[k]; }`
(or `r = m[k];` for a state-variable root), its call, and the alias declarations around it. In
SolidCore the accessor body is

```
storageAlias h uninit; h := _root();            -- ERC-7201 root (captureReturn of a getter), or
storageAliasFrom h root;                        -- a state-variable root
storageAliasAssignFromPath r h [i₁, …, k];      -- r = h.member…[k]
return;
```

The library lifts request-free, state-preserving statements to the byte level with
`stateEnvSafeCStmtE` (`mutPure`, `mutPureList`), which has no case for
`storageAliasAssignFromPath`, so the prelude (and every statement after it) stayed at the
source level. `stateEnvSafeX` is `stateEnvSafeCStmtE` with these re-pointing cases added (and written by
structural recursion on the fuel, so that the kernel evaluates it):

* `storageAliasAssignFromPath r h idxs` (ERC-7201 / pointer root) and `storageAliasAssignPath r f idxs`
  (state-variable root `f`) are safe when every index is `noStateMutExprE`;
* `storageAliasAssignFrom r h` is safe.

SolidCore's step for it (`Interpreter.lean`, `Stmt.storageAliasAssignFromPath`): look up `h`'s
storage base, evaluate the indices (unchanged runtime, by `noStateMutExprE`), resolve the path
(`bindStorageRef`, pure), and re-point the local `r` (`assignStorageRefValue?`, which changes
locals only). Every failure is a revert. So the state is unchanged: `StateEnvStep.refl`
(`aliasAssignFromPath_safe`). Every other case reuses the library's helper for that case.

`stmtListOK_to_mutOKAEX` / `stmtOK_to_mutOKAEX` are the library's `stmtListOK_to_mutOKAE_ea` /
`stmtOK_to_mutOKAE_ea` with `stateEnvSafeX` in place of `stateEnvSafeCStmtE`. They are used by the
certificates `LCX.mutList`, `StX.mutPureX` and `StX.mutPure2X` (`VscExt.CertX`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open private ResStateEnvSafe solI_caught_ok popScope_safe varDecl_safe assign_safe emitEvent_safe
  revert_safe returnValues_safe requireCustom_safe storageAliasSlotOf_safe storageAliasFromPath_safe
  storageAliasSlot_safe captureReturn_safe ifElse_safe internalCall_safe
  from VeritySolidCore.Direct.Bytes.StateEnvSafeC
open private assignStorageRefValue?_state from VeritySolidCore.Direct.Bytes.NoStateMutC

set_option autoImplicit false

/-- `stateEnvSafeCStmtE` plus `storageAliasAssignFromPath` with request-free indices. Unlike the
    library's checker (well-founded mutual recursion), this one is structural in the fuel `k`, so
    the kernel evaluates it (`rfl` / `decide`). -/
def stateEnvSafeX (table : FunctionTable) : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip => true
  | _ + 1, .varDecl _ _ none => true
  | _ + 1, .varDecl _ _ (some e) => noStateMutExprE e
  | _ + 1, .assign lv e => noStateMutExprE lv.toExpr && noStateMutExprE e
  | _ + 1, .emitEvent _ es => es.all noStateMutExprE
  | _ + 1, .revert _ es => es.all noStateMutExprE
  | _ + 1, .returnValues es => es.all noStateMutExprE
  | _ + 1, .requireCustom c _ es => noStateMutExprE c && es.all noStateMutExprE
  | _ + 1, .storageAlias _ _ => true
  | _ + 1, .storageAliasFrom _ _ => true
  | _ + 1, .storageAliasAssignSlot _ _ _ => true
  | _ + 1, .storageAliasAssignSlotOf _ e _ => noStateMutExprE e
  | k + 1, .block ss => ss.all (stateEnvSafeX table k)
  | k + 1, .unchecked b => stateEnvSafeX table k b
  | k + 1, .ifElse c t e => noStateMutExprE c && stateEnvSafeX table k t && stateEnvSafeX table k e
  | _ + 1, .storageAliasFromPath _ _ idxs => idxs.all noStateMutExprE
  | _ + 1, .storageAliasAssignFromPath _ _ idxs => idxs.all noStateMutExprE
  | _ + 1, .storageAliasAssignPath _ _ idxs => idxs.all noStateMutExprE
  | _ + 1, .storageAliasAssignFrom _ _ => true
  | k + 1, .captureReturn _ body => stateEnvSafeX table k body
  | k + 1, .internalCall _ fn args =>
      args.all noStateMutExprE &&
      match table.lookup? fn with
      | some G => stateEnvSafeX table k G.body
      | none => false
  | _ + 1, _ => false

/-- List version of `stateEnvSafeX`. -/
def stateEnvSafeXs (table : FunctionTable) (k : Nat) (ss : List CStmt) : Bool := ss.all (stateEnvSafeX table k)

/-- SolidCore's `storageAliasAssignFromPath` leaves the state unchanged (or reverts). -/
private theorem aliasAssignFromPath_safe {n : Nat} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {a b : String} {idxs : List CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage) (he : idxs.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignFromPath a b idxs) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> (try cases h; trivial)
  obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨vs, r1⟩
  have hrt := exprEvalList_noStateMutE_eq he (solI_caught_ok h1)
  subst r1; dsimp only at h2
  split at h2 <;> (try cases h2; trivial)
  split at h2 <;> (try cases h2; trivial)
  rename_i u ha; cases h2
  dsimp only [ResStateEnvSafe]; rw [assignStorageRefValue?_state ha]; exact StateEnvStep.refl hWF

/-- `storageAliasAssignPath r f idxs` (re-point `r` at `f[i₁]…` for a state variable `f`) leaves
    the state unchanged (or reverts). -/
private theorem aliasAssignPath_safe {n : Nat} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {a b : String} {idxs : List CExpr} {r : Result}
    (hWF : StorageMap.WF rt.state.storage) (he : idxs.all noStateMutExprE = true)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignPath a b idxs) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  obtain ⟨v1, h1, h2⟩ := solI_bind_eq_pure h
  cases v1 <;> (try cases h2; trivial)
  rename_i p; rcases p with ⟨vs, r1⟩
  have hrt := exprEvalList_noStateMutE_eq he (solI_caught_ok h1)
  subst r1; dsimp only at h2
  split at h2 <;> (try cases h2; trivial)
  split at h2 <;> (try cases h2; trivial)
  rename_i u ha; cases h2
  dsimp only [ResStateEnvSafe]; rw [assignStorageRefValue?_state ha]; exact StateEnvStep.refl hWF

/-- `storageAliasAssignFrom r h` (re-point `r` at `h`'s storage base) leaves the state unchanged. -/
private theorem aliasAssignFrom_safe {n : Nat} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {a b : String} {r : Result} (hWF : StorageMap.WF rt.state.storage)
    (h : Stmt.eval (n + 1) table ctx rt (.storageAliasAssignFrom a b) = pure r) :
    ResStateEnvSafe rt.state r := by
  rw [Stmt.eval] at h; dsimp only at h
  split at h <;> (try cases h; trivial)
  split at h <;> (try cases h; trivial)
  rename_i u ha; cases h
  dsimp only [ResStateEnvSafe]; rw [assignStorageRefValue?_state ha]; exact StateEnvStep.refl hWF

mutual
private theorem stmtEval_safeX (table : FunctionTable) :
    ∀ (k n : Nat) (ctx : Context) (rt : Runtime) (cs : CStmt) (r : Result),
      StorageMap.WF rt.state.storage → stateEnvSafeX table k cs = true →
      Stmt.eval n table ctx rt cs = pure r → ResStateEnvSafe rt.state r
  | 0, _, _, _, _, _, _, hm, _ => by simp [stateEnvSafeX] at hm
  | _ + 1, 0, _, _, _, _, _, _, h => by rw [Stmt.eval] at h; cases h
  | k + 1, n + 1, ctx, rt, cs, r, hWF, hm, h => by
      cases cs with
      | skip => simp [Stmt.eval] at h; cases h; exact StateEnvStep.refl hWF
      | varDecl _ _ oe => exact varDecl_safe hWF (by cases oe <;> simp [stateEnvSafeX] at hm ⊢; exact hm) h
      | assign _ _ => simp only [stateEnvSafeX, Bool.and_eq_true] at hm; exact assign_safe hWF hm.1 hm.2 h
      | emitEvent _ _ => exact emitEvent_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | revert _ _ => exact revert_safe h
      | returnValues _ => exact returnValues_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | requireCustom _ _ _ =>
          simp only [stateEnvSafeX, Bool.and_eq_true] at hm; exact requireCustom_safe hWF hm.1 hm.2 h
      | storageAlias _ _ => simp [Stmt.eval] at h; cases h; exact StateEnvStep.refl hWF
      | storageAliasFrom _ _ =>
          simp [Stmt.eval] at h; split at h
          · cases h; exact StateEnvStep.refl hWF
          · cases h; trivial
      | storageAliasFromPath _ _ _ => exact storageAliasFromPath_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | storageAliasAssignFromPath _ _ _ =>
          exact aliasAssignFromPath_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | storageAliasAssignPath _ _ _ => exact aliasAssignPath_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | storageAliasAssignFrom _ _ => exact aliasAssignFrom_safe hWF h
      | storageAliasAssignSlot _ _ _ => exact storageAliasSlot_safe hWF h
      | storageAliasAssignSlotOf _ _ _ => exact storageAliasSlotOf_safe hWF (by simpa [stateEnvSafeX] using hm) h
      | block ss =>
          rw [Stmt.eval] at h; dsimp only at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h; cases h2
          simp only [stateEnvSafeX] at hm
          exact popScope_safe (stmtEvalList_safeX table k n ctx rt.pushScope ss r1 hWF hm h1)
      | unchecked b =>
          rw [Stmt.eval] at h; dsimp only at h
          exact stmtEval_safeX table k n { ctx with checked := false } rt b r hWF (by simpa [stateEnvSafeX] using hm) h
      | ifElse _ _ _ =>
          simp only [stateEnvSafeX, Bool.and_eq_true] at hm
          exact ifElse_safe hm.1.1 (stmtEval_safeX table k n ctx rt _ r hWF hm.1.2)
            (stmtEval_safeX table k n ctx rt _ r hWF hm.2) h
      | captureReturn _ _ =>
          exact captureReturn_safe (fun r1 h1 => stmtEval_safeX table k n ctx rt _ r1 hWF
            (by simpa [stateEnvSafeX] using hm) h1) h
      | internalCall _ fn _ =>
          simp only [stateEnvSafeX, Bool.and_eq_true] at hm
          cases hlu : table.lookup? fn with
          | none => simp only [hlu] at hm; cases hm.2
          | some G =>
              simp only [hlu] at hm
              exact internalCall_safe hWF hm.1 hlu (fun rt0 r1 hw0 hb0 =>
                stmtEval_safeX table k n { ctx with checked := true } rt0 G.body r1 hw0 hm.2 hb0) h
      | _ => simp [stateEnvSafeX] at hm

private theorem stmtEvalList_safeX (table : FunctionTable) :
    ∀ (k n : Nat) (ctx : Context) (rt : Runtime) (cs : List CStmt) (r : Result),
      StorageMap.WF rt.state.storage → stateEnvSafeXs table k cs = true →
      Stmt.evalList n table ctx rt cs = pure r → ResStateEnvSafe rt.state r
  | _, _, _, rt, [], r, hWF, _, h => by simp [Stmt.evalList] at h; cases h; exact StateEnvStep.refl hWF
  | k, n, ctx, rt, c :: cs, r, hWF, hm, h => by
      simp only [stateEnvSafeXs, List.all_cons, Bool.and_eq_true] at hm
      rw [Stmt.evalList] at h; obtain ⟨r1, h1, h2⟩ := solI_bind_eq_pure h
      have hs1 := stmtEval_safeX table k n ctx rt c r1 hWF hm.1 h1
      cases r1 with
      | normal rt1 =>
          have hs2 := stmtEvalList_safeX table k n ctx rt1 cs r hs1.1 hm.2 h2
          cases r with
          | reverted _ _ | selfdestructed _ => trivial
          | normal _ | returned _ _ | broke _ | continued _ => exact hs1.trans hs2
      | _ => cases h2; exact hs1
end

theorem stmtEvals_safeX {table : FunctionTable} {ctx : Context} {rt rt' : Runtime} {cs : CStmt}
    (hWF : StorageMap.WF rt.state.storage) (hm : stateEnvSafeX table 24 cs = true)
    (he : StmtEvals table ctx rt cs (.normal rt')) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_safeX table 24 n ctx rt cs (.normal rt') hWF hm hn

theorem stmtEvals_safeX_ret {table : FunctionTable} {ctx : Context} {rt rt' : Runtime} {vs : List Value}
    {cs : CStmt} (hWF : StorageMap.WF rt.state.storage) (hm : stateEnvSafeX table 24 cs = true)
    (he : StmtEvals table ctx rt cs (.returned rt' vs)) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEval_safeX table 24 n ctx rt cs (.returned rt' vs) hWF hm hn

theorem stmtListEvals_safeX {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {cs : List CStmt} (hWF : StorageMap.WF rt.state.storage) (hm : stateEnvSafeXs table 24 cs = true)
    (he : StmtListEvals table ctx rt cs (.normal rt')) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEvalList_safeX table 24 n ctx rt cs (.normal rt') hWF hm hn

theorem stmtListEvals_safeX_ret {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {vs : List Value} {cs : List CStmt} (hWF : StorageMap.WF rt.state.storage)
    (hm : stateEnvSafeXs table 24 cs = true)
    (he : StmtListEvals table ctx rt cs (.returned rt' vs)) : StateEnvStep rt.state rt'.state := by
  obtain ⟨n, hn⟩ := he
  exact stmtEvalList_safeX table 24 n ctx rt cs (.returned rt' vs) hWF hm hn

/-- **Byte-level lift** of a source-level list judgment whose model side is `mutSafeMStmts` and
    whose SolidCore side is `stateEnvSafeXs` (no tracked non-alias set, as the library's
    `mutPureList`). -/
theorem stmtListOK_to_mutOKAEX {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : List CStmt}
    (hOK : StmtListOK X S S' ft rv md ms cs) (hfrSV : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms)
    (hmM : mutSafeMStmts X.fields ms = true) (hmC : stateEnvSafeXs X.table 24 cs = true) :
    StmtListOKAE X A gas ans true cap cap [] sv S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := stmtListOK_to_mutOKA (A := A) (gas := gas) (cap := cap) (ans := ans) hOK hmM
    (fun _ _ hWF he => stmtListEvals_safeX hWF hmC he)
    (fun _ _ _ hWF he => stmtListEvals_safeX_ret hWF hmC he) d0 d rt hR.base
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

/-- Statement version of `stmtListOK_to_mutOKAEX` (the library's `stmtOK_to_mutOKAE_ea` with
    `stateEnvSafeX`). -/
theorem stmtOK_to_mutOKAEX {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer}
    {sv : List String} {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {s : CStmt}
    (hOK : StmtOK X S S' ft rv md ms s) (hfrSV : ∀ v ∈ sv, v ∉ stmtListAssignedVars ms)
    (hmM : mutSafeMStmts X.fields ms = true) (hmC : stateEnvSafeX X.table 24 s = true) :
    StmtOKAE X A gas ans true cap cap [] sv S S' ft rv md ms s := by
  intro d0 d rt hR
  obtain ⟨r, hC, hO⟩ := stmtOK_to_mutOKA (A := A) (gas := gas) (cap := cap) (ans := ans) hOK hmM
    (fun _ _ hWF he => stmtEvals_safeX hWF hmC he)
    (fun _ _ _ hWF he => stmtEvals_safeX_ret hWF hmC he) d0 d rt hR.base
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

end VeritySolidCore.Direct.Bytes

