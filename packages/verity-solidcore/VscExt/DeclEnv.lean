-- Generic library content. See README.md, section W3.
import VscExt.CertMul

/-!
# Environment-bound declarations at the byte level (`VscExt.DeclEnv`)

`T x = e;` where the model has **no** statement for it: `x` is bound in the scope as an
environment value `w` (`EnvW`: a literal, a context field, …) and `e` is checked against
`w.mexpr` by a library expression certificate. Typical case: a constant-condition ternary
`T x = (k ? a : b);` (`ECert.ternaryConst`), which via-IR folds away but SolidCore evaluates.

The library has the source-level rule (`StC.declEnv`, `stmtOK_declEnv`). Its byte-level lifts
(`mutPure` / `readPure`) need `noStateMutExprE e`, which has no `Expr.ternary` case, so the
declaration and every statement after it were rejected. Here the lift is written from
SolidCore's actual step (`stmtEvals_varDecl_some`: one `declareLocal`, state unchanged) as
`StmtOKStep`, then lifted by `stmtOKStep_to_AE`.

Side conditions (checked by `chkDeclEnv`):
* the model list is empty;
* `chkExpr c [] w.mexpr e = some (b, true)`: `e` never reverts and evaluates to `w`'s value with a
  `b`-bit range fact. For `ternaryConst`: the condition is a constant `k < 2²⁵⁶`, the branch taken
  is `if k = 0 then else-branch else then-branch`, and that branch is checked against `w.mexpr`;
* `w.ok` (the environment value is well formed) and `tyFits T b`.

The scope after it: `(S.dropC x).addEnv (x, w)`, i.e. `x` holds `w`'s value. The statement falls
through, keeps the environment, and leaves the capability unchanged.
-/

namespace VeritySolidCore.Direct.Ext

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

set_option autoImplicit false

variable {X : DCtx} {S : DScope}

/-- `T x = e;` with no model statement, `x` bound to the environment value `w`, with
    SolidCore's step (state unchanged, one word local declared). -/
theorem stmtOKStep_declEnvX {md : Mode} {ty : Ty} {x : String} {w : EnvW} {ce : CExpr} {bits : Nat}
    (h : ExprOK X S [] w.mexpr ce bits true) (hw : w.ok = true) (hty : tyFits ty bits = true) :
    StmtOKStep X S ((S.dropC x).addEnv (x, w)) true false md [] (.varDecl ty x (some ce)) := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hvb, hce⟩ := h.cont hR
  rw [execStmtList_nil] at hx1; cases hx1
  rw [EnvW.eval hR.env hw] at hv; cases hv
  refine ⟨_, stmtEvals_varDecl_some hce (tyFits_coerce hty hvb), ?_, ?_⟩
  · rw [execStmtList_nil]
    exact ⟨rfl, ((hR.mono (S.dropC_le x)).declare _ (S.not_mem_cnames_dropC x)).addEnv
      (lookup_declareLocal _ _ _), shape_declareLocal _ hR.frames⟩
  · unfold RunStep
    refine ⟨fun rt' h => ?_, fun _ _ h => by cases h⟩
    cases h
    exact ⟨fun hWF => StateEnvStep.refl hWF, fun _ hna => noAlias_declareWord_pub hna⟩

/-- The checker: the side conditions listed in the module header. -/
def chkDeclEnv (st : DStatic) (A : DAssume) (S : DScope) (w : EnvW) (c : ECert)
    (ms : List MStmt) (cs : CStmt) : Option DScope := do
  let (ty, x, oe) ← CV.varDecl? cs
  let ce ← oe
  let (b, nr) ← chkExpr st A S c [] w.mexpr ce
  if ms.isEmpty && nr && w.ok && tyFits ty b then some ((S.dropC x).addEnv (x, w)) else none

/-- **Soundness**: the byte-level statement judgment, for any tracked non-alias set and any
    self-address variables (the model list is empty, so it writes none). -/
theorem chkDeclEnv_sound {st : DStatic} {A : DAssume} (hX : Conforms X st A) {Adv0 : Adv}
    {gas cap : Nat} {ans : Answerer} {noAlias sv : List String} {S' : DScope} {md : Mode}
    {ms : List MStmt} {cs : CStmt} {w : EnvW} {c : ECert}
    (h : chkDeclEnv st A S w c ms cs = some S') :
    StmtOKAE X Adv0 gas ans true cap cap noAlias sv S S' true false md ms cs := by
  simp only [chkDeclEnv, obind_eq_some] at h
  obtain ⟨⟨ty, x, oe⟩, hd, ce, hce, ⟨b, nr⟩, hc, hr⟩ := h
  split at hr; swap; · cases hr
  rename_i hcond; cases hr
  dsimp only at *
  subst hce
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hcond
  obtain ⟨⟨⟨rfl, rfl⟩, hw⟩, hty⟩ := hcond
  apply stmtOKStep_to_AE _ rfl (fun _ _ h => by simp at h)
  rw [CV.varDecl?_eq hd]
  exact stmtOKStep_declEnvX (chkExpr_sound hX c hc) hw hty

end VeritySolidCore.Direct.Ext
