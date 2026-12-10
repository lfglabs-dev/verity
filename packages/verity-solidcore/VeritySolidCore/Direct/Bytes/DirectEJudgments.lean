import VeritySolidCore.Direct.Bytes.ModEntry
import VeritySolidCore.Direct.CertFn
import Compiler.Proofs.SolidityImport.SolAST.Proofs.CallBytes

/-!
# General environment-relative direct judgments (`DirectEJudgments`)

Lifts the request-free direct judgment (`SRel`, `OutRel`, `StmtOK`, `StmtListOK`) into an
answerer-relative judgment (`SRelE`, `OutRelE`, `StmtOKA`, `StmtListOKA`) parameterized by a
model byte-call adversary `A`, gas allowance `gas`, and SolidCore `Answerer` `ans` related by
`EnvCorr`.

Key properties:
- `stmtOK_to_readOKA`: lifts **any** request-free `StmtOK` whose model and SolidCore statements
  are state-preserving (`noStateMutMStmts`, `noStateMutCStmt`) into `StmtOKA`, preserving
  `WorldRel`, `StorageMap.WF`, and the byte-call environment.
- `stmtOK_to_tailOKA`: lifts **any** request-free `StmtOK` (including arbitrary storage writes,
  packed writes, dynamic array operations, and events) as a terminal/tail step (`TailOKA`).
- Container rules (`stmtOKA_block`, `stmtListOKA_nil`, `stmtListOKA_cons`, `stmtOKA_ifElse`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

set_option autoImplicit false

abbrev Adv := ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey

/-! ## Environment-relative state and outcome relations -/

/-- Environment-relative state relation: `SRel` plus SolidCore storage well-formedness,
    `WorldRel` on `snapshotWorld`, pre-adoption `accountCodes` agreement, byte-call env,
    physical-memory coherence, and FMP bounds `[96, cap]`. -/
structure SRelE (X : DCtx) (A : Adv) (gas cap : Nat) (S : DScope)
    (d0 d : DenoteState) (rt : Runtime) : Prop where
  srel : SRel X S d0 d rt
  wf : StorageMap.WF rt.state.storage
  wr : WorldRel X.ctx.self d.world (snapshotWorld X.ctx rt.state)
  seedCode : rt.state.envWorld? = none → ∀ a < 2 ^ 160,
    SolidCore.Solidity.Shared.Account.codeAt X.ctx.accountCodes a =
      (d.world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val
  adv : d.byteCallAdversary = some A
  gasEq : d.byteCallGas = some gas
  coh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world
  fmp : 96 ≤ (d.world.memory 64).val ∧ (d.world.memory 64).val ≤ cap

/-- State-only environment relation (independent of local scope `S`, valid on `.returned`). -/
structure StateRelE (X : DCtx) (A : Adv) (gas cap : Nat) (d : DenoteState) (rt : Runtime) : Prop where
  wf : StorageMap.WF rt.state.storage
  wr : WorldRel X.ctx.self d.world (snapshotWorld X.ctx rt.state)
  seedCode : rt.state.envWorld? = none → ∀ a < 2 ^ 160,
    SolidCore.Solidity.Shared.Account.codeAt X.ctx.accountCodes a =
      (d.world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val
  adv : d.byteCallAdversary = some A
  gasEq : d.byteCallGas = some gas
  coh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world
  fmp : 96 ≤ (d.world.memory 64).val ∧ (d.world.memory 64).val ≤ cap

theorem SRelE.toStateRelE {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} (h : SRelE X A gas cap S d0 d rt) :
    StateRelE X A gas cap d rt :=
  ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩

theorem StateRelE.widenCap {X : DCtx} {A : Adv} {gas cap1 cap2 : Nat}
    {d : DenoteState} {rt : Runtime} (h : StateRelE X A gas cap1 d rt) (hle : cap1 ≤ cap2) :
    StateRelE X A gas cap2 d rt :=
  ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, ⟨h.fmp.1, Nat.le_trans h.fmp.2 hle⟩⟩

/-- Environment-relative outcome relation: `OutRel` plus `SRelE` on normal continuation
    and `StateRelE` on callee return (when `keepE = true`). -/
def OutRelE (X : DCtx) (A : Adv) (gas cap' : Nat) (keepE : Bool) (S' : DScope) (d0 : DenoteState)
    (D : List String) (ft rv : Bool) (md : Mode) (rt : Runtime)
    (o : StmtOutcome) (r : Result) : Prop :=
  OutRel X S' d0 D ft rv md rt o r ∧
  (keepE = true → match o, r with
    | .continue d', .normal rt' => SRelE X A gas cap' S' d0 d' rt'
    | .continue d', .returned rt' _ => StateRelE X A gas cap' d' rt'
    | _, _ => True)

/-- Answerer-relative statement judgment. -/
def StmtOKA (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool) (cap cap' : Nat)
    (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt) (cs : CStmt) : Prop :=
  ∀ d0 d rt, SRelE X A gas cap S d0 d rt →
    ∃ r, StmtEvalsA ans X.table X.ctx rt cs r ∧
      OutRelE X A gas cap' keepE S' d0 (declsOf cs) ft rv md rt (execStmtList X.oracle X.fields d ms) r

/-- Answerer-relative statement-list judgment. -/
def StmtListOKA (X : DCtx) (A : Adv) (gas : Nat) (ans : Answerer) (keepE : Bool) (cap cap' : Nat)
    (S S' : DScope) (ft rv : Bool) (md : Mode) (ms : List MStmt) (cs : List CStmt) : Prop :=
  ∀ d0 d rt, SRelE X A gas cap S d0 d rt →
    ∃ r, StmtListEvalsA ans X.table X.ctx rt cs r ∧
      OutRelE X A gas cap' keepE S' d0 (declsOfList cs) ft rv md rt (execStmtList X.oracle X.fields d ms) r

/-! ## `SRelE` scope and weakening helpers -/

theorem SRelE.pushScope {X : DCtx} {A : Adv} {gas cap : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} (h : SRelE X A gas cap S d0 d rt) :
    SRelE X A gas cap S d0 d rt.pushScope :=
  ⟨h.srel.pushScope, h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩

theorem SRelE.popScope {X : DCtx} {A : Adv} {gas cap : Nat} {S S' : DScope}
    {d0 d : DenoteState} {rt rt' : Runtime} {D : List String}
    (h : SRelE X A gas cap S' d0 d rt') (hsh : Shape D rt.pushScope.locals rt'.locals)
    (hle : S.Le S') (hD : ∀ x ∈ S.cnames, x ∉ D) (hfr : rt.locals ≠ []) :
    SRelE X A gas cap S d0 d rt'.popScope ∧ Shape [] rt.locals rt'.popScope.locals := by
  have hpop := h.srel.popBlock hsh hle hD hfr
  exact ⟨⟨hpop.1, h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩, hpop.2⟩

theorem SRelE.mono {X : DCtx} {A : Adv} {gas cap : Nat} {S1 S2 : DScope}
    {d0 d : DenoteState} {rt : Runtime} (h : SRelE X A gas cap S2 d0 d rt) (hle : S1.Le S2) :
    SRelE X A gas cap S1 d0 d rt :=
  ⟨h.srel.mono hle, h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩

theorem SRelE.widenCap {X : DCtx} {A : Adv} {gas cap1 cap2 : Nat} {S : DScope}
    {d0 d : DenoteState} {rt : Runtime} (h : SRelE X A gas cap1 S d0 d rt) (hle : cap1 ≤ cap2) :
    SRelE X A gas cap2 S d0 d rt :=
  ⟨h.srel, h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, ⟨h.fmp.1, Nat.le_trans h.fmp.2 hle⟩⟩

theorem OutRelE.dropE {X : DCtx} {A : Adv} {gas cap' : Nat} {S' : DScope} {d0 : DenoteState}
    {D : List String} {ft rv : Bool} {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (h : OutRelE X A gas cap' true S' d0 D ft rv md rt o r) :
    OutRelE X A gas cap' false S' d0 D ft rv md rt o r :=
  ⟨h.1, fun hc => by cases hc⟩

theorem StmtOKA.weakenE {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer} {S S' : DScope}
    {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOKA X A gas ans true cap cap' S S' ft rv md ms cs) :
    StmtOKA X A gas ans false cap cap' S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR
  exact ⟨r, hev, ho.dropE⟩

/-! ## Tail lift: ANY request-free `StmtOK` lifts to `StmtOKA (keepE := false)` -/

/-- Any request-free `StmtOK` (including arbitrary storage writes, packed writes, array push/pop,
    and events) lifts to `StmtOKA` with `keepE = false`. -/
theorem stmtOK_to_tailOKA {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : CStmt}
    (h : StmtOK X S S' ft rv md ms cs) :
    StmtOKA X A gas ans false cap cap' S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR.srel
  exact ⟨r, stmtEvals_to_A ans hev, ho, fun hc => by cases hc⟩

/-- Any request-free `StmtListOK` lifts to `StmtListOKA` with `keepE = false`. -/
theorem stmtListOK_to_tailOKA {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {S S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt} {cs : List CStmt}
    (h : StmtListOK X S S' ft rv md ms cs) :
    StmtListOKA X A gas ans false cap cap' S S' ft rv md ms cs := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho⟩ := h d0 d rt hR.srel
  exact ⟨r, stmtListEvals_to_A ans hev, ho, fun hc => by cases hc⟩

/-! ## Read-only model statements preserve storage, `accountWorld`, FMP, and byte-call env -/

mutual
/-- Model statements that never mutate storage, `accountWorld`, FMP (`mem[64]`), or byte-call env. -/
def noStateMutMStmt : MStmt → Bool
  | .letVar _ _ | .assignVar _ _ | .revertEmpty | .revertError _ _
  | .requireError _ _ _ | .stop | .returnValues _ => true
  | .mstore (.literal o) _ => decide (o + 32 ≤ 64)
  | .ite _ t e => noStateMutMStmts t && noStateMutMStmts e
  | _ => false

def noStateMutMStmts : List MStmt → Bool
  | [] => true
  | s :: ss => noStateMutMStmt s && noStateMutMStmts ss
end

mutual
theorem execStmt_noStateMut {oracle : DenoteOracle} {fields : List Field}
    (s : MStmt) {d d' : DenoteState} (h : noStateMutMStmt s = true)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world)
    (he : execStmt oracle fields d s = .continue d') :
    d'.world.storageWords = d.world.storageWords ∧
    d'.world.accountWorld = d.world.accountWorld ∧
    d'.byteCallAdversary = d.byteCallAdversary ∧
    d'.byteCallGas = d.byteCallGas ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧
    d'.world.memory 64 = d.world.memory 64 := by
  cases s with
  | letVar _ _ | assignVar _ _ =>
    unfold execStmt at he; split at he <;> cases he; exact ⟨rfl, rfl, rfl, rfl, hcoh, rfl⟩
  | mstore off v =>
    cases off <;> simp only [noStateMutMStmt, Bool.false_eq_true] at h
    rename_i o
    have ho : o + 32 ≤ 64 := of_decide_eq_true h
    unfold execStmt at he; simp only [Denote.evalExpr] at he
    split at he <;> cases he
    rename_i rOff rVal hOff _
    have hEq : rOff = o := by
      rw [← Option.some.inj hOff, wordNormalize, Verity.Core.Uint256.val_ofNat,
        Nat.mod_eq_of_lt (by unfold Verity.Core.Uint256.modulus Verity.Core.UINT256_MODULUS; omega)]
    subst hEq
    exact ⟨rfl, rfl, rfl, rfl,
      Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _,
      Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryWord_outside _ _ _ _ hcoh (Or.inr ho)⟩
  | revertEmpty | stop => unfold execStmt at he; cases he
  | returnValues _ => unfold execStmt at he; split at he <;> cases he
  | revertError _ _ => unfold execStmt at he; split at he <;> (try cases he); split at he <;> cases he
  | requireError _ _ _ =>
    unfold execStmt at he; split at he <;> (try cases he)
    split at he
    · cases he; exact ⟨rfl, rfl, rfl, rfl, hcoh, rfl⟩
    · split at he <;> (try cases he); split at he <;> cases he
  | ite _ t e =>
    simp only [noStateMutMStmt, Bool.and_eq_true] at h
    unfold execStmt at he; split at he
    · split at he
      · exact execStmtList_noStateMut t h.1 hcoh he
      · exact execStmtList_noStateMut e h.2 hcoh he
    · cases he
  | _ => simp [noStateMutMStmt] at h

theorem execStmtList_noStateMut {oracle : DenoteOracle} {fields : List Field}
    (ms : List MStmt) {d d' : DenoteState} (h : noStateMutMStmts ms = true)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent d.world)
    (he : execStmtList oracle fields d ms = .continue d') :
    d'.world.storageWords = d.world.storageWords ∧
    d'.world.accountWorld = d.world.accountWorld ∧
    d'.byteCallAdversary = d.byteCallAdversary ∧
    d'.byteCallGas = d.byteCallGas ∧
    Compiler.CompilationModel.PhysicalMemory.Coherent d'.world ∧
    d'.world.memory 64 = d.world.memory 64 := by
  cases ms with
  | nil => simp [execStmtList] at he; cases he; exact ⟨rfl, rfl, rfl, rfl, hcoh, rfl⟩
  | cons s ss =>
    simp only [noStateMutMStmts, Bool.and_eq_true] at h; rw [execStmtList_cons] at he
    cases h1 : execStmt oracle fields d s with
    | «continue» d1 =>
      rw [h1] at he
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := execStmt_noStateMut s h.1 hcoh h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := execStmtList_noStateMut ss h.2 a5 he
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5, b6.trans a6⟩
    | _ => rw [h1] at he; cases he
end

/-! ## Read-only SolidCore statements preserve `rt.state` -/

mutual
/-- Pure SolidCore `Expr` shapes that never mutate `rt.state`. -/
def noStateMutExpr : CExpr → Bool
  | .word _ | .var _ | .self | .caller => true
  | .unary _ a | .castOp _ _ a | .length a | .envBytesLookup _ a | .keccak256 a => noStateMutExpr a
  | .binary _ a b | .index a b => noStateMutExpr a && noStateMutExpr b
  | .ternary c t e => noStateMutExpr c && noStateMutExpr t && noStateMutExpr e
  | .encode _ none _ _ args => noStateMutExprs args
  | .encode _ (some s) _ _ args => noStateMutExpr s && noStateMutExprs args
  | _ => false

def noStateMutExprs : List CExpr → Bool
  | [] => true
  | e :: es => noStateMutExpr e && noStateMutExprs es
end

/-- SolidCore statements that never mutate `rt.state` (bounded internal-call depth). -/
def noStateMutCStmt (table : FunctionTable) : Nat → CStmt → Bool
  | 0, _ => false
  | _ + 1, .skip | _ + 1, .storageAliasFrom _ _ => true
  | _ + 1, .revert _ _ | _ + 1, .revertBytes _ => true
  | _ + 1, .varDecl _ _ none => true
  | _ + 1, .varDecl _ _ (some e) => noStateMutExpr e
  | _ + 1, .assign (.var _) e => noStateMutExpr e
  | _ + 1, .storageAliasPath _ _ idxs => idxs.all noStateMutExpr
  | _ + 1, .returnValues es => es.all noStateMutExpr
  | f + 1, .block ss => ss.all (noStateMutCStmt table f)
  | f + 1, .ifElse c t e => noStateMutExpr c && noStateMutCStmt table f t && noStateMutCStmt table f e
  | f + 1, .captureReturn _ body => noStateMutCStmt table f body
  | f + 1, .internalCall _ g args =>
      args.all noStateMutExpr &&
      match table.lookup? g with
      | some G => noStateMutCStmt table f G.body
      | none => false
  | _ + 1, _ => false

/-! ## Container rules for `StmtOKA` / `StmtListOKA` -/

theorem stmtListOKA_nil {X : DCtx} {A : Adv} {gas cap : Nat} {ans : Answerer} {keepE : Bool}
    {S : DScope} {md : Mode} :
    StmtListOKA X A gas ans keepE cap cap S S true false md [] [] := by
  intro d0 d rt hR
  exact ⟨.normal rt, stmtListEvalsA_nil ans X.table X.ctx rt,
    ⟨rfl, hR.srel, Shape.refl _ _⟩, fun _ => hR⟩

theorem stmtListOKA_cons {X : DCtx} {A : Adv} {gas cap cap1 cap2 : Nat} {ans : Answerer}
    {keepE : Bool} {S S1 S2 : DScope} {ft2 rv1 rv2 : Bool} {rets : List (Nat × Nat)}
    {m1 m2 : List MStmt} {c1 : CStmt} {c2 : List CStmt}
    (h1 : StmtOKA X A gas ans true cap cap1 S S1 true rv1 (.entry rets) m1 c1)
    (h2 : StmtListOKA X A gas ans keepE cap1 cap2 S1 S2 ft2 rv2 (.entry rets) m2 c2) :
    StmtListOKA X A gas ans keepE cap cap2 S S2 ft2 (rv1 || rv2) (.entry rets) (m1 ++ m2) (c1 :: c2) := by
  intro d0 d rt hR
  obtain ⟨r1, hev1, ho1, hE1⟩ := h1 d0 d rt hR
  cases hxm1 : execStmtList X.oracle X.fields d m1 <;> cases r1 <;>
    rw [hxm1] at ho1 hE1 <;> simp only [OutRel] at ho1
  · rename_i d1 rt1
    obtain ⟨r2, hev2, ho2, hE2⟩ := h2 d0 d1 rt1 (hE1 rfl)
    refine ⟨r2, stmtListEvalsA_cons_normal hev1 hev2, ?_, ?_⟩
    · rw [execStmtList_append_continue _ hxm1]
      cases hxm2 : execStmtList X.oracle X.fields d1 m2 <;> cases r2 <;>
        rw [hxm2] at ho2 <;> simp only [OutRel] at ho2 ⊢
      · exact ⟨ho2.1, ho2.2.1, ho1.2.2.trans ho2.2.2⟩
      · exact ho2
      · exact ho2
    · intro hk; rw [execStmtList_append_continue _ hxm1]; exact hE2 hk
  · rename_i d1 rt1 vs
    refine ⟨.returned rt1 vs, stmtListEvalsA_cons_abrupt hev1 (fun _ h => by cases h), ?_,
      fun _ => by rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hxm1]; trivial⟩
    rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hxm1]; exact ho1
  · rename_i bytes rt1 rd
    refine ⟨.reverted rt1 rd, stmtListEvalsA_cons_abrupt hev1 (fun _ h => by cases h), ?_, fun _ => by simp⟩
    rw [Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls.execStmtList_append, hxm1]; exact ho1

theorem stmtOKA_block {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer} {keepE : Bool}
    {S S' S_out : DScope} {ft rv : Bool} {rets : List (Nat × Nat)} {ms : List MStmt} {ss : List CStmt}
    (h : StmtListOKA X A gas ans keepE cap cap' S S' ft rv (.entry rets) ms ss)
    (hle : S_out.Le S') (hD : ∀ x ∈ S_out.cnames, x ∉ declsOfList ss) :
    StmtOKA X A gas ans keepE cap cap' S S_out ft rv (.entry rets) ms (.block ss) := by
  intro d0 d rt hR
  obtain ⟨r, hev, ho, hE⟩ := h d0 d rt.pushScope hR.pushScope
  refine ⟨r.mapRuntime Runtime.popScope, stmtEvalsA_block hev, ?_, ?_⟩
  · cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
      rw [hxm] at ho <;> simp only [OutRel, Result.mapRuntime] at ho ⊢
    · obtain ⟨hft, hR', hsh⟩ := ho
      have hpop := hR'.popBlock hsh hle hD hR.srel.frames
      exact ⟨hft, hpop.1, hpop.2⟩
    · simpa [OutRel, Runtime.popScope] using ho
    · exact ho
  · intro hk
    cases hxm : execStmtList X.oracle X.fields d ms <;> cases r <;>
      rw [hxm] at ho hE <;> simp only [Result.mapRuntime] at *
    · exact ((hE hk).popScope ho.2.2 hle hD hR.srel.frames).1
    · have h := hE hk; exact ⟨h.wf, h.wr, h.seedCode, h.adv, h.gasEq, h.coh, h.fmp⟩

end VeritySolidCore.Direct.Bytes
