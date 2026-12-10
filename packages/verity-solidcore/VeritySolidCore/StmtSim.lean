import VeritySolidCore.ExprSim
import VeritySolidCore.Core.AbiSteps
import VeritySolidCore.Core.StateSteps

/-!
# Statement simulation for the core fragment

`stmt_sim` / `stmtList_sim` / `branch_sim` are proved by one mutual structural
recursion over `StmtCorr` / `StmtListCorr` / `BranchCorr`. The SolAST outcome
(`evalStmt`, at any fuel, with no modifier placeholder in scope) determines a
SolidCore result reached at some statement fuel (`StmtEvals`).

Hypotheses beyond the state relation:
* `hL`: the SolidCore context's layout is the layout the relation was built on;
* `hCE` (`CustomErrorsAgree`): for each error the relation lets the body raise (`errs`, a
  list of the SolAST contract's declarations), SolAST's oracle-computed
  revert bytes are SolidCore's encoding of its `RevertData.custom` value. This is
  where the Keccak oracle meets SolidCore's front-end selector (`DESIGN.md` §2.5).
-/

namespace VeritySolidCore.Bridge

open Compiler.Proofs.SolidityImport.SolAST
open Compiler.CompilationModel (ErrorDef)
open Compiler.CompilationModel.Denote (DenoteOracle)
open SolidCore.Solidity.Source (Context Runtime Value State RevertData StorageField Result
  FunctionTable LValue)
open VeritySolidCore.Core

/-! ## Outcome predicates -/

/-- What a normally completing fragment statement preserves. -/
structure ContOut (Γ : TyEnv) (st st' : SolState) (ctx : Context) (rt rt' : Runtime) : Prop where
  rel : StateRel Γ st' ctx rt'
  locals : rt'.locals = rt.locals
  slocals : st'.exec.locals = st.exec.locals
  checkpoint : st'.exec.checkpoint = st.exec.checkpoint

/-- The SolidCore side of a SolAST statement outcome; `run r` says "the SolidCore
    statement (or list) evaluates to `r`". -/
def StmtOut (P : SolidCore.Solidity.Source.Contract) (Γ : TyEnv) (rets : List SolType) (ctx : Context)
    (rt : Runtime) (st : SolState) (run : Result → Prop) : SolOutcome → Prop
  | .cont st' => ∃ rt', run (.normal rt') ∧ ContOut Γ st st' ctx rt rt'
  | .ret vals st' => ∃ rt' vs, run (.returned rt' vs) ∧ StorageRel st'.exec rt'.state ∧
      TypedVals rets vals vs
  | .rev bytes cp => ∃ rt' rd, run (.reverted rt' rd) ∧ RevertRel P bytes rd ∧
      cp = st.exec.checkpoint
  | .outOfFuel => True

theorem StmtOut.mono {P : SolidCore.Solidity.Source.Contract} {Γ : TyEnv} {rets : List SolType} {ctx : Context}
    {rt : Runtime} {st : SolState} {run run' : Result → Prop} (hm : ∀ r, run r → run' r) :
    ∀ {o : SolOutcome}, StmtOut P Γ rets ctx rt st run o → StmtOut P Γ rets ctx rt st run' o
  | .cont _, ⟨rt', h, hc⟩ => ⟨rt', hm _ h, hc⟩
  | .ret _ _, ⟨rt', vs, h, hs, hv⟩ => ⟨rt', vs, hm _ h, hs, hv⟩
  | .rev _ _, ⟨rt', rd, h, hr, hc⟩ => ⟨rt', rd, hm _ h, hr, hc⟩
  | .outOfFuel, _ => trivial

/-- Custom-error agreement (see module docstring). -/
def CustomErrorsAgree (oracle : DenoteOracle) (c : SolContract) (errs : List ErrorDef)
    (ctx : Context) (P : SolidCore.Solidity.Source.Contract) : Prop :=
  ∀ d ∈ errs, ∀ ws : List SWord, ws.length = d.params.length →
    ∃ cd, ctx.errorDecl? d.name = some cd ∧
      SolidCore.Solidity.Source.Ty.coerceTupleValues? cd.fields
        (ws.map (fun w => Value.word w.val)) = some (ws.map (fun w => Value.word w.val)) ∧
      RevertRel P ((Compiler.CompilationModel.Denote.customErrorBytes oracle c.errors d.name
        (ws.map (·.val))).getD []) (RevertData.custom d.name (ws.map (fun w => Value.word w.val)))

/-- The oracle's Keccak, applied to an error signature, yields the selector that
    SolidCore's front end computed for it (with its own pure Keccak). For the real
    Keccak oracle this is a fact about Keccak; it is stated as a hypothesis because
    neither side's Keccak reduces in the kernel (`DESIGN.md` §2.5, risk R4). -/
def ErrorSelectorAgrees (oracle : DenoteOracle) (signature : String) (selector : Nat) : Prop :=
  ((Compiler.CompilationModel.Denote.wordBytes (Compiler.CompilationModel.Denote.oracleBytesHash
      oracle signature.toUTF8.data.toList)).take 4).map UInt8.toNat =
    SolidCore.Solidity.Source.ABI.encodeSelector selector

/-! ## Frame lemmas -/

theorem localsRel_congr {Γ : TyEnv} {sx sx' : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState}
    {rt rt' : Runtime} (h : LocalsRel Γ sx rt) (hs : sx'.locals = sx.locals)
    (hr : rt'.locals = rt.locals) : LocalsRel Γ sx' rt' := by
  intro x ty hx
  obtain ⟨v, hv, hrel, hran⟩ := h x ty hx
  refine ⟨v, ?_, ?_, ?_⟩
  · simpa [Runtime.lookupLocal?, hr] using hv
  · simpa [Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState.getLocal,
      hs] using hrel
  · simpa [Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState.getLocal,
      hs] using hran

theorem ptrRel_congr {Γ : TyEnv} {sx sx' : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState}
    {rt rt' : Runtime} (h : PtrRel Γ sx rt) (hs : sx'.locals = sx.locals)
    (hr : rt'.locals = rt.locals) : PtrRel Γ sx' rt' := by
  intro b hb
  obtain ⟨hl, hx⟩ := h b hb
  refine ⟨by simpa [Runtime.lookupLocal?, hr] using hl, fun x h => ?_⟩
  simpa [Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState.getLocal, hs]
    using hx x h

theorem stateRel_pushScope {Γ : TyEnv} {st : SolState} {ctx : Context} {rt : Runtime}
    (h : StateRel Γ st ctx rt) : StateRel Γ st ctx rt.pushScope := by
  refine ⟨h.storage, h.transient, ?_, ?_, h.env⟩
  · intro x ty hx
    obtain ⟨v, hv, hrel, hran⟩ := h.locals x ty hx
    exact ⟨v, by simpa [Runtime.pushScope, Runtime.lookupLocal?,
      SolidCore.Solidity.Source.LocalEnv.lookup?, SolidCore.Solidity.Source.Frame.lookup?] using hv,
      hrel, hran⟩
  · intro b hb
    obtain ⟨hl, hx⟩ := h.ptrs b hb
    exact ⟨by simpa [Runtime.pushScope, Runtime.lookupLocal?,
      SolidCore.Solidity.Source.LocalEnv.lookup?, SolidCore.Solidity.Source.Frame.lookup?] using hl,
      hx⟩

/-- Running a list inside a SolidCore `block` (fresh scope, popped afterwards). -/
theorem block_out {P : SolidCore.Solidity.Source.Contract} {Γ : TyEnv} {rets : List SolType} {ctx : Context}
    {rt : Runtime} {st : SolState} {table : FunctionTable}
    {css : List SolidCore.Solidity.Source.Stmt} (hR : StateRel Γ st ctx rt) :
    ∀ {o : SolOutcome}, StmtOut P Γ rets ctx rt.pushScope st (StmtListEvals table ctx rt.pushScope css) o →
      StmtOut P Γ rets ctx rt st (StmtEvals table ctx rt (.block css)) o
  | .cont st', ⟨rt', h, hc⟩ =>
      ⟨rt'.popScope, stmtEvals_block h,
        { rel := ⟨hc.rel.storage, hc.rel.transient,
            localsRel_congr hR.locals hc.slocals (by simp [Runtime.popScope, hc.locals,
              Runtime.pushScope]),
            ptrRel_congr hR.ptrs hc.slocals (by simp [Runtime.popScope, hc.locals,
              Runtime.pushScope]), hc.rel.env⟩
          locals := by simp [Runtime.popScope, hc.locals, Runtime.pushScope]
          slocals := hc.slocals
          checkpoint := hc.checkpoint }⟩
  | .ret _ _, ⟨rt', vs, h, hs, hv⟩ => ⟨rt'.popScope, vs, stmtEvals_block h, hs, hv⟩
  | .rev _ _, ⟨rt', rd, h, hr, hc⟩ => ⟨rt'.popScope, rd, stmtEvals_block h, hr, hc⟩
  | .outOfFuel, _ => trivial

/-! ## Atom lists -/

theorem atom_not_memoryRef {L : Layout} {Γ : TyEnv} {e : SolExpr} {ce : CExpr} {ty : SolType}
    (h : AtomCorr L Γ e ce ty) {st : SolState} {ctx : Context} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) : ∀ x, ce = .var x → rt.lookupMemoryRef? x = none := by
  induction h with
  | var hv hty =>
      intro x hx
      cases hx
      obtain ⟨v, hl, hrel, -⟩ := hR.locals _ _ hv
      rw [valRel_word hty] at hrel; subst hrel
      simp [Runtime.lookupMemoryRef?, hl]
  | widen _ _ _ _ ih => exact ih
  | _ => intro x hx; cases hx

theorem atomList_sim {L : Layout} {Γ : TyEnv} {es : List SolExpr} {ces : List CExpr}
    (h : AtomListCorr L Γ es ces) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ∃ ws : List SWord, evalExprList fuel c oracle assumed st es = .ok ws st ∧
      ws.length = es.length ∧
      ExprListEvals ctx rt ces (ws.map (fun w => Value.word w.val)) rt ∧
      ExprReturnListEvals ctx rt ces (ws.map (fun w => Value.word w.val)) rt := by
  induction h with
  | nil => exact ⟨[], by simp, rfl, exprListEvals_nil ctx rt, exprReturnListEvals_nil ctx rt⟩
  | cons ha _ ih =>
      obtain ⟨w, hw, -, v, hv, hrel⟩ := atom_sim ha (fuel := fuel) (c := c) (oracle := oracle)
        (assumed := assumed) hL hMap hR
      obtain ⟨ws, hws, hlen, hl, hr⟩ := ih
      rw [valRel_uint256] at hrel; subst hrel
      exact ⟨w :: ws, by simp [hw, hws], by simp [hlen], exprListEvals_cons hv hl,
        exprReturnListEvals_cons (atom_not_memoryRef ha hR) hv hr⟩

/-! ## Storage writes -/

theorem storeFieldWord_scalarU256 {cs : State} {f : StorageField} {c : SWord} {w : Nat}
    (hs : ScalarU256At f c) : cs.storeFieldWord f w = cs.storeSlot c.val w := by
  simp [State.storeFieldWord, SolidCore.Solidity.Source.StorageField.isPacked,
    State.storeFieldSlot, hs.offset, hs.width, hs.persistent, hs.slot,
    SolidCore.Solidity.Source.wordBytes]

theorem storageRel_sstore {sx : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState}
    {cs : State} (h : StorageRel sx cs) (c w : SWord) :
    StorageRel (sx.sstore c w) (cs.storeSlot c.val w.val) := by
  intro q
  rw [loadSlot_storeSlot, norm_of_lt c.isLt, norm_of_lt q.isLt, norm_of_lt w.isLt]
  by_cases hq : q = c
  · subst hq; simp
  · have hv : c.val ≠ q.val := fun hv => hq (Fin.ext hv.symm)
    simp [hv, h q, hq]

/-- Typed atom lists (returned values): corresponding, in-range, and evaluated by
    SolidCore's return-list evaluator. -/
theorem tAtomList_sim {L : Layout} {Γ : TyEnv} {tys : List SolType} {es : List SolExpr}
    {ces : List CExpr} (h : TAtomListCorr L Γ tys es ces) {fuel : Nat} {c : SolContract}
    {oracle : DenoteOracle} {assumed : AssumedSemantics} {st : SolState} {ctx : Context}
    {rt : Runtime} (hL : ctx.storageFields = L)
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) (hR : StateRel Γ st ctx rt) :
    ∃ (ws : List SWord) (vs : List Value), evalExprList fuel c oracle assumed st es = .ok ws st ∧
      TypedVals tys ws vs ∧ ExprReturnListEvals ctx rt ces vs rt := by
  induction h with
  | nil => exact ⟨[], [], by simp, trivial, exprReturnListEvals_nil ctx rt⟩
  | cons ha _ ih =>
      obtain ⟨w, hw, hr, v, hv, hrel⟩ := atom_sim ha (fuel := fuel) (c := c) (oracle := oracle)
        (assumed := assumed) hL hMap hR
      obtain ⟨ws, vs, hws, htv, hret⟩ := ih
      exact ⟨w :: ws, v :: vs, by simp [hw, hws], ⟨hrel, hr, htv⟩,
        exprReturnListEvals_cons (atom_not_memoryRef ha hR) hv hret⟩

/-- Sequencing: a continuation outcome from an intermediate state is an outcome
    from the initial one. -/
theorem StmtOut.of_cont {P : SolidCore.Solidity.Source.Contract} {Γ : TyEnv} {rets : List SolType} {ctx : Context}
    {rt rt₁ : Runtime} {st st₁ : SolState} {run run' : Result → Prop}
    (hc : ContOut Γ st st₁ ctx rt rt₁) (hm : ∀ r, run r → run' r) :
    ∀ {o : SolOutcome}, StmtOut P Γ rets ctx rt₁ st₁ run o → StmtOut P Γ rets ctx rt st run' o
  | .cont _, ⟨rt', h, hc'⟩ => ⟨rt', hm _ h,
      { rel := hc'.rel, locals := hc'.locals.trans hc.locals,
        slocals := hc'.slocals.trans hc.slocals,
        checkpoint := hc'.checkpoint.trans hc.checkpoint }⟩
  | .ret _ _, ⟨rt', vs, h, hs, hv⟩ => ⟨rt', vs, hm _ h, hs, hv⟩
  | .rev _ _, ⟨rt', rd, h, hr, hcp⟩ => ⟨rt', rd, hm _ h, hr, hcp.trans hc.checkpoint⟩
  | .outOfFuel, _ => trivial

theorem contOut_refl {Γ : TyEnv} {st : SolState} {ctx : Context} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) : ContOut Γ st st ctx rt rt := ⟨hR, rfl, rfl, rfl⟩

theorem evalStmtList_single (fuel : Nat) (c : SolContract) (oracle : DenoteOracle)
    (assumed : AssumedSemantics) (st : SolState) (s : SolStmt) :
    evalStmtList fuel c oracle assumed none st [s] = evalStmt fuel c oracle assumed none st s := by
  rw [evalStmtList_cons]
  cases evalStmt fuel c oracle assumed none st s <;> simp

/-- The SolidCore side of a SolAST expression-list outcome on `ExprListCorr` lists:
    no state change on success, a panic on both sides otherwise. -/
def ExprListOut (ctx : Context) (rt : Runtime) (ces : List CExpr) (n : Nat) (st : SolState) :
    ExprOutcome → Prop
  | .ok ws st' => st' = st ∧ ws.length = n ∧
      ExprListEvals ctx rt ces (ws.map (fun w => Value.word w.val)) rt
  | .rev bytes cp => cp = st.exec.checkpoint ∧
      ∃ code, code < 2 ^ 256 ∧ bytes = Compiler.CompilationModel.Denote.panicBytes code ∧
        ExprListReverts ctx rt ces (RevertData.panic code)
  | .outOfFuel => True

/-- Expression-list simulation: both sides evaluate left to right, so the first
    reverting element decides the panic code on both sides. -/
theorem exprList_sim {L : Layout} {Γ : TyEnv} {es : List SolExpr} {ces : List CExpr}
    (h : ExprListCorr L Γ es ces) {fuel : Nat} {c : SolContract} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {st : SolState} {ctx : Context} {rt : Runtime}
    (hL : ctx.storageFields = L) (hMap : Γ.mappings = true → MappingSlotAgrees oracle)
    (hR : StateRel Γ st ctx rt) :
    ExprListOut ctx rt ces es.length st (evalExprList fuel c oracle assumed st es) := by
  induction h with
  | nil => rw [evalExprList_nil]; exact ⟨rfl, rfl, exprListEvals_nil ctx rt⟩
  | @cons e ce es' ces' he _ ih =>
      rw [evalExprList_cons]
      have hE := expr_sim he (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) hL hMap hR
      cases hOne : (evalExpr fuel c oracle assumed st e).toOne with
      | ok w st₁ =>
          rw [hOne] at hE
          obtain ⟨hst, v, hv, hrel⟩ := hE
          subst hst
          rw [valRel_uint256] at hrel; subst hrel
          dsimp only
          cases hT : evalExprList fuel c oracle assumed st₁ es' with
          | ok ws st₂ =>
              rw [hT] at ih
              obtain ⟨hst2, hlen, hl⟩ := ih
              exact ⟨hst2, by simp [hlen], exprListEvals_cons hv hl⟩
          | rev bytes cp =>
              rw [hT] at ih
              obtain ⟨hcp, code, hcode, hb, hr⟩ := ih
              exact ⟨hcp, code, hcode, hb, exprListReverts_cons hv hr⟩
          | outOfFuel => exact trivial
      | rev bytes cp =>
          rw [hOne] at hE
          obtain ⟨hcp, code, hcode, hb, hr⟩ := hE
          exact ⟨hcp, code, hcode, hb, exprListReverts_head hr⟩
      | outOfFuel => exact trivial

theorem expectWord_word (w : SWord) : (Value.word w.val).expectWord = .ok w.val := by
  simp [SolidCore.Solidity.Source.Value.expectWord, norm_of_lt w.isLt]

theorem wordTruthy_val (w : SWord) :
    SolidCore.Solidity.Source.wordTruthy w.val = decide (w.val ≠ 0) := by
  unfold SolidCore.Solidity.Source.wordTruthy
  rw [norm_of_lt w.isLt]
  by_cases h : w.val = 0 <;> simp [h]

section Sim

variable {P : SolidCore.Solidity.Source.Contract} {L : Layout} {Γ : TyEnv}
  {errs : List ErrorDef} {rets : List SolType} {table : FunctionTable} {fuel : Nat} {c : SolContract}
  {oracle : DenoteOracle} {assumed : AssumedSemantics} {ctx : Context}

mutual

/-- **Statement simulation** for the core fragment. -/
theorem stmt_sim {s : SolStmt} {cs : CStmt} (h : StmtCorr L Γ errs rets s cs)
    (hL : ctx.storageFields = L) (hCE : CustomErrorsAgree oracle c errs ctx P)
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) {st : SolState} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) :
    StmtOut P Γ rets ctx rt st (StmtEvals table ctx rt cs)
      (evalStmt fuel c oracle assumed none st s) := by
  match h with
  | .skip =>
      rw [evalStmt_skip]; exact ⟨rt, stmtEvals_skip table ctx rt, contOut_refl hR⟩
  | .block hs =>
      rw [evalStmt]
      exact block_out hR (stmtList_sim hs hL hCE hMap (stateRel_pushScope hR))
  | .ifElse (c := cond) (t := tb) (e := eb) hc ht he =>
      rw [evalStmt_ifStmt]
      have hE := expr_sim hc (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) hL hMap hR
      revert hE
      cases (evalExpr fuel c oracle assumed st cond).toOne with
      | ok w st₁ =>
          rintro ⟨rfl, v, hv, hrel⟩
          change v = Value.word w.val at hrel; subst hrel
          by_cases hw : w.val ≠ 0
          · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
            exact StmtOut.mono (fun r hr => stmtEvals_ifElse_true hv (expectWord_word w)
              (by simpa [wordTruthy_val] using hw) hr) (branch_sim ht hL hCE hMap hR)
          · simp only [hw, ↓reduceIte]
            exact StmtOut.mono (fun r hr => stmtEvals_ifElse_false hv (expectWord_word w)
              (by simpa [wordTruthy_val] using hw) hr) (branch_sim he hL hCE hMap hR)
      | rev bytes cp =>
          rintro ⟨hcp, code, hcode, rfl, hr⟩
          exact ⟨rt, _, stmtEvals_ifElse_cond_reverts hr, encodeRevertData_panic P hcode, hcp⟩
      | outOfFuel => intro; trivial
  | .revertCustom (name := name) (args := args) hDecl ha =>
      rw [evalStmt_revertError]
      obtain ⟨ws, hws, hlen, hl, _⟩ := atomList_sim ha (fuel := fuel) (c := c)
        (oracle := oracle) (assumed := assumed) hL hMap hR
      rw [hws]
      obtain ⟨d, hd, rfl, hdl⟩ := hDecl
      obtain ⟨cd, hcd, hco, hrev⟩ := hCE d hd ws (hlen.trans hdl.symm)
      have hm := materializeForValueUseList_words ctx rt (ws.map (·.val))
      simp only [List.map_map] at hm
      exact ⟨rt, _, stmtEvals_revert_custom hl hm hcd hco, hrev, rfl⟩
  | .requireCustom (cond := cond) (name := name) (args := args) hc hDecl ha =>
      rw [evalStmt]
      have hE := expr_sim hc (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) hL hMap hR
      cases hOne : (evalExpr fuel c oracle assumed st cond).toOne with
      | ok w st₁ =>
          rw [hOne] at hE
          obtain ⟨hst, v, hv, hrel⟩ := hE
          subst hst
          change v = Value.word w.val at hrel; subst hrel
          have hA := exprList_sim ha (fuel := fuel) (c := c) (oracle := oracle)
            (assumed := assumed) hL hMap hR
          dsimp only
          cases hT : evalExprList fuel c oracle assumed st₁ args with
          | ok ws st₂ =>
              rw [hT] at hA
              obtain ⟨hst2, hlen, hl⟩ := hA
              subst hst2
              dsimp only
              by_cases hw : w.val ≠ 0
              · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
                exact ⟨rt, stmtEvals_requireCustom_true hv hl (expectWord_word w)
                  (by simpa [wordTruthy_val] using hw), contOut_refl hR⟩
              · simp only [hw, ↓reduceIte]
                obtain ⟨d, hd, rfl, hdl⟩ := hDecl
                obtain ⟨_, _, _, hrev⟩ := hCE d hd ws (hlen.trans hdl.symm)
                have hm := materializeForValueUseList_words ctx rt (ws.map (·.val))
                simp only [List.map_map] at hm
                exact ⟨rt, _, stmtEvals_requireCustom_false hv hl (expectWord_word w)
                  (by simpa [wordTruthy_val] using hw) hm, hrev, rfl⟩
          | rev bytes cp =>
              rw [hT] at hA
              obtain ⟨hcp, code, hcode, hb, hr⟩ := hA
              subst hb
              exact ⟨rt, _, stmtEvals_requireCustom_args_revert hv hr,
                encodeRevertData_panic P hcode, hcp⟩
          | outOfFuel => exact trivial
      | rev bytes cp =>
          rw [hOne] at hE
          obtain ⟨hcp, code, hcode, hb, hr⟩ := hE
          subst hb
          exact ⟨rt, _, stmtEvals_requireCustom_cond_reverts hr, encodeRevertData_panic P hcode, hcp⟩
      | outOfFuel => exact trivial
  | .assertStmt (cond := cond) hc =>
      rw [evalStmt_assertStmt]
      have hE := expr_sim hc (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) hL hMap hR
      revert hE
      cases (evalExpr fuel c oracle assumed st cond).toOne with
      | ok w st₁ =>
          rintro ⟨rfl, v, hv, hrel⟩
          change v = Value.word w.val at hrel; subst hrel
          by_cases hw : w.val ≠ 0
          · simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte]
            exact ⟨rt, stmtEvals_assert_true hv (expectWord_word w)
              (by simpa [wordTruthy_val] using hw), contOut_refl hR⟩
          · simp only [hw, ↓reduceIte]
            exact ⟨rt, _, stmtEvals_assert_false hv (expectWord_word w)
              (by simpa [wordTruthy_val] using hw), encodeRevertData_panic P (by decide), rfl⟩
      | rev bytes cp =>
          rintro ⟨hcp, code, hcode, rfl, hr⟩
          exact ⟨rt, _, stmtEvals_assert_cond_reverts hr, encodeRevertData_panic P hcode, hcp⟩
      | outOfFuel => intro; trivial
  | .storeTop (c := slot) (f := f) (rhs := rhs) hf hs he hCast =>
      rw [evalStmt_storageWrite]
      simp only [evalExpr_topSlot, ExprOutcome.toOne_ok_singleton]
      have hE := expr_sim he (fuel := fuel) (c := c) (oracle := oracle) (assumed := assumed) hL hMap hR
      revert hE
      cases (evalExpr fuel c oracle assumed st rhs).toOne with
      | ok w st₁ =>
          rintro ⟨rfl, v, hv, hrel⟩
          change v = Value.word w.val at hrel; subst hrel
          simp only [packedWriteWord_none, SolType.clean_uint256]
          refine ⟨_, stmtEvals_assign hCast.not_var hCast.not_storageRead rfl hv
            (resolve_storage ctx rt f.name)
            (write_storage_scalar_uint256 (storageField?_of_fieldFor hL hf) hs.layout w.isLt), ?_⟩
          refine ⟨⟨?_, ?_, localsRel_congr hR.locals rfl rfl, ptrRel_congr hR.ptrs rfl rfl, hR.env⟩,
            rfl, rfl, rfl⟩
          · rw [storeFieldWord_scalarU256 hs]; exact storageRel_sstore hR.storage slot w
          · intro q
            rw [storeFieldWord_scalarU256 hs, loadTransientSlot_storeSlot]
            exact hR.transient q
      | rev bytes cp =>
          rintro ⟨hcp, code, hcode, rfl, hr⟩
          exact ⟨rt, _, stmtEvals_assign_rhs_reverts hCast.not_var hCast.not_storageRead rfl hr,
            encodeRevertData_panic P hcode, hcp⟩
      | outOfFuel => intro; trivial
  | .returnValues ha =>
      rw [evalStmt_returnStmts]
      obtain ⟨ws, vs, hws, htv, hr⟩ := tAtomList_sim ha (fuel := fuel) (c := c)
        (oracle := oracle) (assumed := assumed) hL hMap hR
      rw [hws]
      exact ⟨rt, _, stmtEvals_returnValues hr, hR.storage, htv⟩

/-- **Statement-list simulation** for the core fragment. -/
theorem stmtList_sim {ss : List SolStmt} {css : List CStmt} (h : StmtListCorr L Γ errs rets ss css)
    (hL : ctx.storageFields = L) (hCE : CustomErrorsAgree oracle c errs ctx P)
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) {st : SolState} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) :
    StmtOut P Γ rets ctx rt st (StmtListEvals table ctx rt css)
      (evalStmtList fuel c oracle assumed none st ss) := by
  match h with
  | .nil =>
      rw [evalStmtList_nil]; exact ⟨rt, stmtListEvals_nil table ctx rt, contOut_refl hR⟩
  | .cons (s := s) (cs := cs) (css := css') hs hss =>
      rw [evalStmtList_cons]
      have hS := stmt_sim hs hL hCE hMap hR
      revert hS
      cases evalStmt fuel c oracle assumed none st s with
      | cont st₁ =>
          rintro ⟨rt₁, h₁, hc⟩
          exact StmtOut.of_cont hc (fun r hr => stmtListEvals_cons_normal h₁ hr)
            (stmtList_sim hss hL hCE hMap hc.rel)
      | ret vals st₁ =>
          rintro ⟨rt', vs, h₁, hs', hv⟩
          exact ⟨rt', vs, stmtListEvals_cons_abrupt h₁ (fun _ h => nomatch h), hs', hv⟩
      | rev bytes cp =>
          rintro ⟨rt', rd, h₁, hr, hcp⟩
          exact ⟨rt', rd, stmtListEvals_cons_abrupt h₁ (fun _ h => nomatch h), hr, hcp⟩
      | outOfFuel => intro; trivial
  | .skipC hss =>
      exact StmtOut.mono (fun r hr => stmtListEvals_cons_normal (stmtEvals_skip table ctx rt) hr)
        (stmtList_sim hss hL hCE hMap hR)

/-- **Branch simulation** (the two arms of an `if`). -/
theorem branch_sim {ss : List SolStmt} {cs : CStmt} (h : BranchCorr L Γ errs rets ss cs)
    (hL : ctx.storageFields = L) (hCE : CustomErrorsAgree oracle c errs ctx P)
    (hMap : Γ.mappings = true → MappingSlotAgrees oracle) {st : SolState} {rt : Runtime}
    (hR : StateRel Γ st ctx rt) :
    StmtOut P Γ rets ctx rt st (StmtEvals table ctx rt cs)
      (evalStmtList fuel c oracle assumed none st ss) := by
  match h with
  | .empty =>
      rw [evalStmtList_nil]; exact ⟨rt, stmtEvals_skip table ctx rt, contOut_refl hR⟩
  | .single hs =>
      rw [evalStmtList_single]; exact stmt_sim hs hL hCE hMap hR
  | .block hss =>
      exact block_out hR (stmtList_sim hss hL hCE hMap (stateRel_pushScope hR))

end

end Sim

end VeritySolidCore.Bridge
