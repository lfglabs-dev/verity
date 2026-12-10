import VeritySolidCore.Direct.CertExpr

/-!
# Direct rule for `unchecked { … }`

SolidCore's `Stmt.unchecked body` runs `body` with `checked := false`; the model has no
counterpart (the importer emits wrapping operators inside `unchecked`). The rule relates the
model slice to `body` in the unchecked context `X.unchk`, which differs from `X` only in the
mode: the state relation, the outcomes and the declared assumptions transfer unchanged.
Internal calls run their callee checked again (SolidCore resets the mode), so the call rules
(which require a checked caller) do not apply inside `unchecked`: rejected, not mis-certified.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core

set_option autoImplicit false

/-- The same function context, in unchecked mode. -/
def DCtx.unchk (X : DCtx) : DCtx := { X with ctx := { X.ctx with checked := false } }

variable {X : DCtx}

theorem SRel.unchk {S : DScope} {d0 d : DenoteState} {rt : Runtime} (h : SRel X S d0 d rt) :
    SRel X.unchk S d0 d rt :=
  ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors, h.frames, h.refs,
    h.fb, ⟨h.imm.1, fun ib hib => h.imm.2 ib hib⟩, h.logs, h.fmp, h.cleanBool, h.smallArr⟩

theorem SRel.ofUnchk {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    (h : SRel X.unchk S d0 d rt) : SRel X S d0 d rt :=
  ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors, h.frames, h.refs,
    h.fb, ⟨h.imm.1, fun ib hib => h.imm.2 ib hib⟩, h.logs, h.fmp, h.cleanBool, h.smallArr⟩

theorem OutRel.ofUnchk {S' : DScope} {d0 : DenoteState} {D : List String} {ft rv : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (h : OutRel X.unchk S' d0 D ft rv md rt o r) : OutRel X S' d0 D ft rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · exact ⟨h.1, h.2.1.ofUnchk, h.2.2⟩

theorem stmtEvals_unchecked {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {body : CStmt} {r : Result}
    (h : StmtEvals table { ctx with checked := false } rt body r) :
    StmtEvals table ctx rt (Stmt.unchecked body) r := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Stmt.eval]; exact hn⟩

/-- **`unchecked { body }`**: the body's judgment in the unchecked context. -/
theorem stmtOK_unchecked {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt}
    {body : CStmt} (h : StmtOK X.unchk S S' ft rv md ms body) (hd : declsOf body = []) :
    StmtOK X S S' ft rv md ms (Stmt.unchecked body) := by
  intro d0 d rt hR
  obtain ⟨r, hr, ho⟩ := h d0 d rt hR.unchk
  refine ⟨r, stmtEvals_unchecked hr, ?_⟩
  have : declsOf (Stmt.unchecked body) = declsOf body := by rw [hd]; rfl
  rw [this]
  exact ho.ofUnchk

/-- The declared assumptions hold in the unchecked context (none depends on the mode). -/
theorem Conforms.unchk {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    Conforms X.unchk { st with checked := false } A :=
  ⟨hX.fields, hX.errs, hX.P, hX.table, hX.evs, hX.layout, rfl, hX.keccak,
    fun e h => hX.errors e h, hX.reverts, fun e h => hX.events e h, hX.imms, hX.sub, hX.usesTime,
    hX.wordEncodeKeccak, hX.cleanBool, hX.arrayKeccak⟩

/-- The same function context, in checked mode (used when an internal call resets the mode). -/
def DCtx.chk (X : DCtx) : DCtx := { X with ctx := { X.ctx with checked := true } }

theorem SRel.chk {S : DScope} {d0 d : DenoteState} {rt : Runtime} (h : SRel X S d0 d rt) :
    SRel X.chk S d0 d rt :=
  ⟨h.storage, h.locals, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors, h.frames, h.refs,
    h.fb, ⟨h.imm.1, fun ib hib => h.imm.2 ib hib⟩, h.logs, h.fmp, h.cleanBool, h.smallArr⟩

theorem Conforms.chk {st : DStatic} {A : DAssume} (hX : Conforms X st A) :
    Conforms X.chk { st with checked := true } A :=
  ⟨hX.fields, hX.errs, hX.P, hX.table, hX.evs, hX.layout, rfl, hX.keccak,
    fun e h => hX.errors e h, hX.reverts, fun e h => hX.events e h, hX.imms, hX.sub, hX.usesTime,
    hX.wordEncodeKeccak, hX.cleanBool, hX.arrayKeccak⟩

end VeritySolidCore.Direct
