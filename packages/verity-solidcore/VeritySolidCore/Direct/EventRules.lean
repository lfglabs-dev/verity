import VeritySolidCore.Direct.ArithRules
import VeritySolidCore.Direct.CoreEvents

/-!
# Direct rule for `emit`

The model evaluates the argument preludes left to right, then `emit E(args)` appends a record
with the raw argument words. SolidCore evaluates the indexed arguments in reverse order, then
the others (solc's legacy schedule), and appends its encoded event. The rule requires every
argument to never revert (`ExprsOK`: at most one effectful argument, here none), so the two
schedules are indistinguishable; the arguments' model values must survive the later
arguments' preludes (the operand-order side condition of `exprOK_binary`).

`EventOK X E bits`: for argument words of the given widths, SolidCore's `Runtime.emitEvent`
succeeds and appends a log that is the EVM view of the model's record (`LogAgrees`).
`eventOK_of_decl` (`EventEncoding.lean`) discharges it from the two declarations and the
Keccak fact of the signature.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-- SolidCore's runtime after appending a log. -/
def withLog (rt : Runtime) (ce : Event) : Runtime :=
  { rt with state := { rt.state with
      events := SolidCore.Solidity.Shared.Log.append rt.state.events ce,
      worldMutatedSinceAdoption := true } }

/-- The model's record of `emit name(ws)` (Denote's event-less `emit`). -/
def modelEvent (name : String) (ws : List Nat) : Verity.Event :=
  { name, args := valuesAsEventArgs ws, indexedArgs := [] }

/-- **The event `name`, at argument words of widths `bits`, is the same EVM log.** -/
def EventOK (X : DCtx) (name : String) (bits : List Nat) : Prop :=
  ∃ decl, X.ctx.eventDecl? name = some decl ∧ decl.fields.length = bits.length ∧
    ∀ (rt : Runtime) (ws : List Nat), WordsFit bits ws → ∃ ce,
      rt.emitEvent X.ctx name (ws.map Value.word) = .ok (withLog rt ce) ∧
      LogAgrees X.oracle X.evs (modelEvent name ws) ce

/-- **Argument list judgment**: the preludes never revert, the related states stay related,
    and each model value is SolidCore's, obtained without effect. -/
def ExprsOK (X : DCtx) (S : DScope) (pre : List MStmt) (es : List MExpr) (ces : List CExpr)
    (bits : List Nat) : Prop :=
  ∀ d0 d rt, SRel X S d0 d rt → ∃ d', execStmtList X.oracle X.fields d pre = .continue d' ∧
    SRel X S d0 d' rt ∧ ∃ ws, evalExprList X.oracle X.fields d' es = some ws ∧ WordsFit bits ws ∧
      List.Forall₂ (fun ce w => ExprEvals X.ctx rt ce (Value.word w) rt) ces ws

theorem exprsOK_nil : ExprsOK X S [] [] [] [] := fun _ d _ hR =>
  ⟨d, execStmtList_nil _ _ _, hR, [], rfl, trivial, .nil⟩

theorem exprsOK_cons {p ps : List MStmt} {e : MExpr} {es : List MExpr} {ce : CExpr}
    {ces : List CExpr} {b : Nat} {bs : List Nat} (h : ExprOK X S p e ce b true)
    (hs : ExprsOK X S ps es ces bs)
    (hst : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps) e = true) :
    ExprsOK X S (p ++ ps) (e :: es) (ce :: ces) (b :: bs) := by
  intro d0 d rt hR
  obtain ⟨d1, hx1, hR1, v, hv, hb, hce⟩ := h.cont hR
  obtain ⟨d2, hx2, hR2, ws, hws, hfit, hces⟩ := hs d0 d1 rt hR1
  refine ⟨d2, by rw [execStmtList_append_continue _ hx1, hx2], hR2, v :: ws, ?_, ⟨hb, hfit⟩,
    .cons hce hces⟩
  rw [denoteEvalExprList_cons, eval_stable hR1 hR2 hx2 hst, hv, hws]

theorem exec_emit {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {name : String} {args : List MExpr} {vs : List Nat}
    (h : evalExprList oracle fields d args = some vs) :
    execStmt oracle fields d (.emit name args) =
      .continue { d with world := { d.world with
        events := d.world.events ++ [modelEvent name vs] } } := by
  unfold execStmt; rw [h]; rfl

/-- Both sides append related logs. -/
theorem SRel.emit {d0 d : DenoteState} {rt : Runtime} {e : Verity.Event} {ce : Event}
    (h : SRel X S d0 d rt) (hl : LogAgrees X.oracle X.evs e ce) :
    SRel X S d0 { d with world := { d.world with events := d.world.events ++ [e] } }
      (withLog rt ce) := by
  obtain ⟨a, b, c, e', f, g, i, j, k, m⟩ := h.env
  exact ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, ⟨a, b, c, e', f, g, i, j, k, m⟩,
    h.ctxEnv, h.errors, h.frames, h.refs, h.fb, h.imm, h.logs.snoc hl, h.fmp, h.cleanBool, h.smallArr⟩

theorem WordsFit.length_eq : ∀ {bs ws : List Nat}, WordsFit bs ws → bs.length = ws.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [WordsFit.length_eq h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- **`emit E(args)`**. -/
theorem stmtOK_emit {md : Mode} {pre : List MStmt} {name : String} {es : List MExpr}
    {ces : List CExpr} {bits : List Nat} (h : ExprsOK X S pre es ces bits)
    (hE : EventOK X name bits) :
    StmtOK X S S true false md (pre ++ [.emit name es]) (.emitEvent name ces) := by
  intro d0 d rt hR
  obtain ⟨d1, hx, hR1, ws, hws, hfit, hces⟩ := h d0 d rt hR
  obtain ⟨decl, hdecl, hlen, hemit⟩ := hE
  obtain ⟨ce, hce, hlog⟩ := hemit rt ws hfit
  refine ⟨_, stmtEvals_emitEvent hdecl (by rw [hlen, hfit.length_eq, hces.length_eq]) hces hce,
    ?_⟩
  rw [execStmtList_append_continue _ hx, execStmtList_singleton, exec_emit hws]
  exact ⟨rfl, hR1.emit hlog, Shape.refl _ _⟩

end VeritySolidCore.Direct
