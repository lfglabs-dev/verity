import VeritySolidCore.Direct.ArithRules2
import VeritySolidCore.Direct.CallRules

/-!
# Direct rules for control: `revert E(args)`

The importer writes `revert E(args)` (and `if (c) revert E(args)`) as a `requireError` whose
condition is the literal `0`; SolidCore keeps `revert E(args)`, which looks the error up in the
context's declarations and coerces the arguments to its field types. With word-typed fields
the coercion is the identity, and both sides revert with the same bytes (`ErrorAgrees`).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-- Every field of an error declaration is a word type. -/
def WordTys : List Ty → Prop
  | [] => True
  | t :: ts => (t = Ty.uint256 ∨ t = Ty.address) ∧ WordTys ts

theorem coerceTuple_words : ∀ {tys : List Ty} {ws : List Nat}, WordTys tys → tys.length = ws.length →
    Ty.coerceTupleValues? tys (ws.map Value.word) = some (ws.map Value.word)
  | [], [], _, _ => rfl
  | t :: ts, w :: ws, ⟨ht, hts⟩, hl => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp [Ty.coerceTupleValues?, coerce_word_of ht, coerceTuple_words hts hl]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem wordsFit_length : ∀ {bs ws : List Nat}, WordsFit bs ws → ws.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [wordsFit_length h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem argsOK_length : ∀ {es : List MExpr} {ces : List CExpr} {bs : List Nat},
    ArgsOK X S es ces bs → ces.length = bs.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨_, h⟩ => by simp [argsOK_length h]
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem declsOf_revert (n : String) (as : List CExpr) : declsOf (.revert n as) = [] := rfl

/-- **`revert E(args)`**, the model's `requireError(0, E, args)`. -/
theorem stmtOK_revertCustom {S' : DScope} {md : Mode} {name : String} {args : List MExpr}
    {cargs : List CExpr} {bits : List Nat} {decl : ErrorDecl}
    (hargs : ArgsOK X S args cargs bits) (hE : ErrorAgrees X name bits)
    (hdecl : X.ctx.errorDecl? name = some decl) (hf : WordTys decl.fields)
    (hlen : decl.fields.length = bits.length) :
    StmtOK X S S' false false md [.requireError (.literal 0) name args] (.revert name cargs) := by
  intro d0 d rt hR
  obtain ⟨ws, hws, hfit, hces⟩ := hargs.eval hR
  obtain ⟨bytes, hb, hrel⟩ := hE ws hfit
  refine ⟨_, stmtEvals_revert_custom hces (materializeForValueUseList_words _ _ ws) hdecl
    (coerceTuple_words hf (by rw [hlen, wordsFit_length hfit])), ?_⟩
  rw [execStmtList_singleton, exec_requireError_false (by rw [eval_literal]; rfl) hws
    (by rw [hR.errors]; exact hb)]
  exact hrel

end VeritySolidCore.Direct
