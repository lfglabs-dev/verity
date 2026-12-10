import VeritySolidCore.Direct.LocalRules

/-!
# A captured return

A modifier around a function with a return value lowers to `captureReturn [r] (block [return e])`:
SolidCore catches the return, assigns the named return `r` and falls through; the imported model
has no statement for it (its own `return` comes at the end of the body, `NamedEntry.lean`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## A captured literal return -/

theorem popScope_pushScope (rt : Runtime) : rt.pushScope.popScope = rt := by
  simp [Runtime.pushScope, Runtime.popScope]

theorem stmtEvals_captureLit {table : FunctionTable} {ctx : Context} {rt : Runtime} {r : String}
    {k w0 : Nat} {L' : LocalEnv} (hk : k < 2 ^ 256)
    (hx : rt.lookupLocal? r = some (Value.word w0))
    (hL : LocalEnv.assign? rt.locals r (Value.word k) = some L') :
    StmtEvals table ctx rt (.captureReturn [r] (.block [.returnValues [.word k]]))
      (.normal { rt with locals := L' }) := by
  have he := exprEvals_word ctx rt.pushScope k
  rw [normWord_of_lt hk] at he
  have hret := stmtEvals_returnValues (table := table)
    (exprReturnListEvals_cons (fun x hx => by cases hx) he (exprReturnListEvals_nil _ _))
  obtain ⟨n, hn⟩ := (stmtEvals_block (stmtListEvals_singleton hret)).mono
  refine ⟨n + 1, ?_⟩
  rw [Stmt.eval]
  simp only [hn n (Nat.le_refl _), Result.mapRuntime, popScope_pushScope]
  simp [Runtime.assignNamedValues?, Runtime.assignLocal?, hx, Value.coerceLike?, hL,
    solidcore_simps]

/-- **A captured literal return**: `r` (a word local) then holds the constant `k`. -/
theorem stmtOK_captureLit {md : Mode} {r : String} {k : Nat} (hk : k < 2 ^ 256)
    (hr : S.holdsWord r = true) :
    StmtOK X S ((S.dropC r).addEnv (r, .lit k)) true false md []
      (.captureReturn [r] (.block [.returnValues [.word k]])) := by
  intro d0 d rt hR
  obtain ⟨w0, hw0⟩ := hR.word_of_holds hr
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.word k) hw0
  refine ⟨_, stmtEvals_captureLit hk hw0 hL, ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, (hR.assignC hL hlk).addEnv (by simpa [Runtime.lookupLocal?, EnvW.val] using hx'),
    Shape.assign hL⟩

theorem stmtEvals_captureLitFB {table : FunctionTable} {ctx : Context} {rt : Runtime} {r : String}
    {n k w0 : Nat} {L' : LocalEnv} (hk : k < 2 ^ 256)
    (hx : rt.lookupLocal? r = some (Value.fixedBytes n w0))
    (hL : LocalEnv.assign? rt.locals r (Value.fixedBytes n k) = some L') :
    StmtEvals table ctx rt (.captureReturn [r] (.block [.returnValues [.word k]]))
      (.normal { rt with locals := L' }) := by
  have he := exprEvals_word ctx rt.pushScope k
  rw [normWord_of_lt hk] at he
  have hret := stmtEvals_returnValues (table := table)
    (exprReturnListEvals_cons (fun x hx => by cases hx) he (exprReturnListEvals_nil _ _))
  obtain ⟨n', hn⟩ := (stmtEvals_block (stmtListEvals_singleton hret)).mono
  refine ⟨n' + 1, ?_⟩
  rw [Stmt.eval]
  simp only [hn n' (Nat.le_refl _), Result.mapRuntime, popScope_pushScope]
  simp [Runtime.assignNamedValues?, Runtime.assignLocal?, hx, Value.coerceLike?, hL,
    solidcore_simps]

/-- **A captured literal return into a `bytesN` named return**: `r` then holds `fixedBytes n k`. -/
theorem stmtOK_captureLitFB {md : Mode} {r : String} {n w0 k : Nat} (hk : k < 2 ^ 256)
    (hr : (r, n, w0) ∈ S.fb) :
    StmtOK X S ((S.dropC r).addFB (r, n, k)) true false md []
      (.captureReturn [r] (.block [.returnValues [.word k]])) := by
  intro d0 d rt hR
  have hw0 := hR.fb _ hr
  obtain ⟨L', hL, hx', hlk⟩ := localEnv_assign (v := Value.fixedBytes n k) hw0
  refine ⟨_, stmtEvals_captureLitFB hk hw0 hL, ?_⟩
  rw [execStmtList_nil]
  exact ⟨rfl, (hR.assignC hL hlk).addFB (by simpa [Runtime.lookupLocal?] using hx'),
    Shape.assign hL⟩

end VeritySolidCore.Direct
