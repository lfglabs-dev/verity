import VeritySolidCore.Direct.ArrayRules3
import VeritySolidCore.Direct.CallRules
import VeritySolidCore.Direct.ControlRules

/-!
# Negated-`!= 0` boolean-call branch (`ArrayCallRules`)

Certifies the OpenZeppelin `EnumerableSet._add` pattern where SolidCore hoists a pure boolean
helper `bool h = _contains(set, value);` (returning `ce0 != 0`) and immediately branches on
`if (!h) ct else ce`, while the SolAST importer folds `!(v != 0)` into `!!(v == 0)` without
materialising `v != 0`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-- The SolidCore 3-statement hoisted `!g(p, v)` branch. -/
def iteNotCallStmts (h a0 pC a1 vC r g : String) (ct ce : CStmt) : List CStmt :=
  [.varDecl .bool h none,
   .block [.storageAliasFrom a0 pC,
           .varDecl (.fixedBytes 32) a1 (some (.var vC)),
           .varDecl .bool r none,
           .captureReturn [r] (.internalCall [r] g [.var a0, .var a1]),
           .assign (.var h) (.var r)],
   .ifElse (.unary .logicalNot (.var h)) ct ce]

/-- Callee body shape `block [skip, skip, skip, block [returnValues [ce0 != 0]]]`. -/
def neZeroRetBody (ce0 : CExpr) : CStmt :=
  .block [.skip, .skip, .skip, .block [.returnValues [.binary .ne ce0 (.word 0)]]]

private theorem exprEvals_neZero {ctx : Context} {rt : Runtime} {ce0 : CExpr} {v : Nat}
    (hev : ExprEvals ctx rt ce0 (Value.word v) rt) (hv : v < 2 ^ 256) :
    ExprEvals ctx rt (.binary .ne ce0 (.word 0)) (Value.word (if v ≠ 0 then 1 else 0)) rt := by
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have h1 := hev g (by simp [Expr.orderFuel] at hf; omega)
  have h2 := exprEvals_word ctx rt 0 g (by simp [Expr.orderFuel] at hf ⊢; omega)
  by_cases h0 : v = 0
  · subst h0; simp [h1, h2, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, normWord, solidcore_simps]
  · simp [h1, h2, h0, BinaryOp.apply, Value.forceAbiLazy, BinaryOp.preservesFixedBytesWidth,
      SolidCore.Solidity.Source.boolWord, wordEq, norm_of_lt hv, normWord, solidcore_simps]

private theorem stmtEvals_neZeroRetBody {ctx : Context} {rt : Runtime} {ce0 : CExpr} {v : Nat}
    (hev : ExprEvals ctx rt.pushScope.pushScope ce0 (Value.word v) rt.pushScope.pushScope)
    (hv : v < 2 ^ 256) :
    StmtEvals X.table ctx rt (neZeroRetBody ce0)
      (.returned rt [Value.word (if v ≠ 0 then 1 else 0)]) := by
  have hret : StmtEvals X.table ctx rt.pushScope.pushScope
      (.returnValues [.binary .ne ce0 (.word 0)])
      (.returned rt.pushScope.pushScope [Value.word (if v ≠ 0 then 1 else 0)]) :=
    ⟨1, by
      rw [Stmt.eval]
      simp [Expr.evalReturnList, Expr.listEvalFuel, Expr.evalReturnListFuel,
        Expr.evalReturnValue, (exprEvals_neZero hev hv).eval, Value.forceAbiLazy, solidcore_simps]⟩
  have hb1 : StmtEvals X.table ctx rt.pushScope (.block [.returnValues [.binary .ne ce0 (.word 0)]])
      (.returned rt.pushScope [Value.word (if v ≠ 0 then 1 else 0)]) := by
    simpa [Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using
      stmtEvals_block (stmtListEvals_singleton hret)
  have hsk : StmtEvals X.table ctx rt.pushScope .skip (.normal rt.pushScope) :=
    ⟨1, by rw [Stmt.eval]⟩
  simpa [neZeroRetBody, Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using
    stmtEvals_block (stmtListEvals_cons_normal hsk
      (stmtListEvals_cons_normal hsk
        (stmtListEvals_cons_normal hsk (stmtListEvals_singleton hb1))))

private theorem assign_top_declare {L : LocalEnv} {h : String} {v0 v1 : Value}
    (hne : L ≠ []) :
    LocalEnv.assign? (LocalEnv.declare L h v0) h v1 = some (LocalEnv.declare L h v1) := by
  cases L with
  | nil => exact absurd rfl hne
  | cons f rest => simp [LocalEnv.declare, LocalEnv.assign?, Frame.assign?]

private theorem assign_outer_3 {L : LocalEnv} {r a1 a0 h : String} {vr va1 va0 v0 v1 : Value}
    (hne : L ≠ []) (hrh : r ≠ h) (ha1h : a1 ≠ h) (ha0h : a0 ≠ h) :
    LocalEnv.assign? ([(r, vr), (a1, va1), (a0, va0)] :: LocalEnv.declare L h v0) h v1 =
      some ([(r, vr), (a1, va1), (a0, va0)] :: LocalEnv.declare L h v1) := by
  simp [LocalEnv.assign?, Frame.assign?, hrh, ha1h, ha0h, assign_top_declare hne]

private theorem eval_assign_outer_bool {rt0 rt1 r4 : Runtime} {h r a1 a0 : String}
    {va1 va0 : Value} {w : Nat} {L : LocalEnv}
    (hL : L ≠ []) (hrh : r ≠ h) (ha1h : a1 ≠ h) (ha0h : a0 ≠ h)
    (hrt0 : rt0 = { r4 with locals := LocalEnv.declare L h (Value.word 0) })
    (hrt1 : rt1 = { r4 with locals := LocalEnv.declare L h (Value.word w) })
    (hr4 : r4.locals = [(r, Value.word w), (a1, va1), (a0, va0)] :: rt0.locals) :
    StmtEvals X.table X.ctx r4 (.assign (.var h) (.var r))
      (.normal { r4 with locals := [(r, Value.word w), (a1, va1), (a0, va0)] :: rt1.locals }) := by
  have hr4r : r4.lookupLocal? r = some (Value.word w) := by
    simp [Runtime.lookupLocal?, hr4, LocalEnv.lookup?, Frame.lookup?]
  have hnbr : r4.lookupStorageBase? r = none := by simp [Runtime.lookupStorageBase?, hr4r]
  have hr4h : r4.lookupLocal? h = some (Value.word 0) := by
    cases L with
    | nil => exact absurd rfl hL
    | cons f rest => simp [Runtime.lookupLocal?, hr4, hrt0, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hrh, ha1h, ha0h]
  have hnbh : r4.lookupStorageBase? h = none := by simp [Runtime.lookupStorageBase?, hr4h]
  have hasg : r4.assignLocal? h (Value.word w) =
      some { r4 with locals := [(r, Value.word w), (a1, va1), (a0, va0)] :: rt1.locals } := by
    rw [Runtime.assignLocal?, hr4h]
    simp [Runtime.assignLocalRaw?, Value.coerceLike?, hr4, hrt0, hrt1, assign_outer_3 hL hrh ha1h ha0h]
    intro _ hc; cases hc
  exact ⟨1, by rw [Stmt.eval]; simp [Runtime.lookupMemoryRef?, hr4h, hr4r,
    LValue.wantsMemoryRefRhs, LValue.resolveWithRuntime, LValue.toExpr, Expr.orderFuel,
    Expr.resolveLValue, Expr.resolveLValueFuel, hnbh, hnbr, (exprEvals_var hnbr hr4r rfl).eval,
    ResolvedLValue.write, Runtime.storageMaterializedValue, Runtime.derefMemoryValueWithFuel,
    Value.abiLazyCount, hasg, solidcore_simps]⟩

private theorem evalRefArg_fb32 {ctx : Context} {rt : Runtime} {x : String} {w : Nat}
    (hx : rt.lookupLocal? x = some (Value.fixedBytes 32 w)) :
    Expr.evalRefArg ctx rt (.var x) = pure (Value.fixedBytes 32 w, rt) := by
  have hnb : rt.lookupStorageBase? x = none := by simp [Runtime.lookupStorageBase?, hx]
  simp [Expr.evalRefArg, hnb, Runtime.lookupMemoryRef?, hx, (exprEvals_var hnb hx rfl).eval, solidcore_simps]

private theorem callFinish_bool {G : InternalFunction} {b0 : BindingDecl} {r a1 a0 : String}
    {va1 va0 : Value} {L : LocalEnv} {r3 : Runtime} {frame : Frame} {v : Nat}
    (hGret : G.returns = [b0]) (hb0 : b0.ty = .bool)
    (hloc : r3.locals = [(r, Value.word 0), (a1, va1), (a0, va0)] :: L) :
    let bv := Value.word (if v ≠ 0 then 1 else 0)
    internalCallFinish G [r] r3.locals (.returned { r3 with locals := [frame] } [bv]) =
      pure (.normal { r3 with locals := [(r, bv), (a1, va1), (a0, va0)] :: L }) := by
  intro bv
  by_cases h0 : v = 0
  · subst h0
    simp [bv, internalCallFinish, hGret, hb0, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
      derefDeep_word, internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
      Runtime.assignLocal?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?,
      LocalEnv.assign?, Frame.assign?, Value.coerceLike?, Ty.coerceValue?, wordEq, normWord, solidcore_simps]
  · simp [bv, h0, internalCallFinish, hGret, hb0, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
      derefDeep_word, internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
      Runtime.assignLocal?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?,
      LocalEnv.assign?, Frame.assign?, Value.coerceLike?, Ty.coerceValue?, wordEq, normWord, solidcore_simps]

private theorem eval_callBlock_prefix {rt0 : Runtime} {p : PtrLink} {l : LocalLink}
    {a0 a1 r : String} {d0 d : DenoteState}
    (hR0 : SRel X S d0 d rt0) (hp : p ∈ S.ptrs) (hl : l ∈ S.locals) (hlfb : l.fb32 = true)
    (hlb : l.bits ≤ 256) (ha0l : a0 ≠ l.c) :
    let rP := rt0.pushScope
    let r1 := rP.declareLocal a0 (Value.storageSlotRef (p.slotAt d) p.layout)
    let r2 := r1.declareLocal a1 (Value.fixedBytes 32 (lookupValue d.bindings l.m))
    let r3 := r2.declareLocal r (Value.word 0)
    StmtEvals X.table X.ctx rP (.storageAliasFrom a0 p.c) (.normal r1) ∧
    StmtEvals X.table X.ctx r1 (.varDecl (.fixedBytes 32) a1 (some (.var l.c))) (.normal r2) ∧
    StmtEvals X.table X.ctx r2 (.varDecl .bool r none) (.normal r3) := by
  intro rP r1 r2 r3
  have hpush := hR0.pushScope
  have hpslot : rP.lookupStorageBase? p.c = some (.slot (p.slotAt d) p.layout) := by
    have hp' := (hpush.ptrs p hp).1; simp only [rP, Runtime.lookupStorageBase?, hp']
  have hs1 : StmtEvals X.table X.ctx rP (.storageAliasFrom a0 p.c) (.normal r1) :=
    ⟨1, by rw [Stmt.eval]; simp [r1, hpslot, StorageBase.toRefValue, Runtime.storageBaseAnchor, solidcore_simps]⟩
  have hl1 : r1.lookupLocal? l.c = some (Value.fixedBytes 32 (lookupValue d.bindings l.m)) := by
    have := (hpush.locals l hl).1; simp only [LocalLink.val, hlfb, ↓reduceIte] at this
    simpa [r1, Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_ne (Ne.symm ha0l)] using this
  have hnb1 : r1.lookupStorageBase? l.c = none := by simp [Runtime.lookupStorageBase?, hl1]
  have hlv256 : lookupValue d.bindings l.m < 2 ^ 256 := pow_mono_lt (hR0.locals l hl).2 hlb
  have hs2 : StmtEvals X.table X.ctx r1 (.varDecl (.fixedBytes 32) a1 (some (.var l.c))) (.normal r2) :=
    stmtEvals_varDecl_some (exprEvals_var hnb1 hl1 rfl) (by simp [Ty.coerceValue?, normWord_of_lt hlv256])
  have hs3 : StmtEvals X.table X.ctx r2 (.varDecl .bool r none) (.normal r3) :=
    ⟨1, by rw [Stmt.eval]; simp [r3, Ty.defaultValue, solidcore_simps]⟩
  exact ⟨hs1, hs2, hs3⟩

private theorem eval_callBlock_neZero {rt : Runtime} {G : InternalFunction}
    {p : PtrLink} {l : LocalLink} {b0 : BindingDecl} {frame : Frame}
    {h a0 a1 r g : String} {ce0 : CExpr} {d0 d : DenoteState} {v : Nat}
    (hR : SRel X S d0 d rt) (hp : p ∈ S.ptrs) (hl : l ∈ S.locals) (hlfb : l.fb32 = true) (hlb : l.bits ≤ 256)
    (hG : X.table.lookup? g = some G)
    (hfr : G.initialFrame? [Value.storageSlotRef (p.slotAt d) p.layout, Value.fixedBytes 32 (lookupValue d.bindings l.m)] = some frame)
    (hGret : G.returns = [b0]) (hb0 : b0.ty = .bool) (hGbody : G.body = neZeroRetBody ce0)
    (hh : h ∉ S.cnames) (ha0l : a0 ≠ l.c) (ha1 : a1 ≠ a0) (hr0 : r ≠ a0) (hr1 : r ≠ a1) (hrh : r ≠ h) (ha0h : a0 ≠ h) (ha1h : a1 ≠ h)
    (hev : ExprEvals { X.ctx with checked := true } ({ rt with locals := [frame] }).pushScope.pushScope ce0 (Value.word v) ({ rt with locals := [frame] }).pushScope.pushScope)
    (hv : v < 2 ^ 256) :
    let rt1 := rt.declareLocal h (Value.word (if v ≠ 0 then 1 else 0))
    StmtEvals X.table X.ctx rt (.varDecl .bool h none) (.normal (rt.declareLocal h (Value.word 0))) ∧
    StmtEvals X.table X.ctx (rt.declareLocal h (Value.word 0))
      (.block [.storageAliasFrom a0 p.c, .varDecl (.fixedBytes 32) a1 (some (.var l.c)),
               .varDecl .bool r none, .captureReturn [r] (.internalCall [r] g [.var a0, .var a1]),
               .assign (.var h) (.var r)]) (.normal rt1) := by
  intro rt1
  set rt0 := rt.declareLocal h (Value.word 0)
  have hdeclH : StmtEvals X.table X.ctx rt (.varDecl .bool h none) (.normal rt0) :=
    ⟨1, by rw [Stmt.eval]; simp [rt0, Ty.defaultValue, solidcore_simps]⟩
  obtain ⟨hs1, hs2, hs3⟩ := eval_callBlock_prefix (hR.declare (Value.word 0) hh) hp hl hlfb hlb ha0l
  set rP := rt0.pushScope
  set r1 := rP.declareLocal a0 (Value.storageSlotRef (p.slotAt d) p.layout)
  set r2 := r1.declareLocal a1 (Value.fixedBytes 32 (lookupValue d.bindings l.m))
  set r3 := r2.declareLocal r (Value.word 0)
  have hr3_a0 : r3.lookupLocal? a0 = some (Value.storageSlotRef (p.slotAt d) p.layout) := by
    simp [r3, r2, r1, Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_ne hr0.symm, lookup_declare_ne ha1.symm, lookup_declare_eq]
  have hr3_a1 : r3.lookupLocal? a1 = some (Value.fixedBytes 32 (lookupValue d.bindings l.m)) := by
    simp [r3, r2, Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_ne hr1.symm, lookup_declare_eq]
  have hargs : Expr.evalRefArgList X.ctx r3 [.var a0, .var a1] =
      pure ([Value.storageSlotRef (p.slotAt d) p.layout, Value.fixedBytes 32 (lookupValue d.bindings l.m)], r3) :=
    evalRefArgList_vals (xs := [a0, a1]) (vs := [Value.storageSlotRef (p.slotAt d) p.layout, Value.fixedBytes 32 (lookupValue d.bindings l.m)])
      ⟨evalRefArg_slot (by simp [Runtime.lookupStorageBase?, hr3_a0]), evalRefArg_fb32 hr3_a1, trivial⟩
  have hbody := stmtEvals_neZeroRetBody (X := X) hev hv; rw [← hGbody] at hbody
  set bv := Value.word (if v ≠ 0 then 1 else 0)
  set r4 : Runtime := { r3 with locals := [(r, bv), (a1, Value.fixedBytes 32 (lookupValue d.bindings l.m)), (a0, Value.storageSlotRef (p.slotAt d) p.layout)] :: rt0.locals }
  have hloc : r3.locals = [(r, Value.word 0), (a1, Value.fixedBytes 32 (lookupValue d.bindings l.m)), (a0, Value.storageSlotRef (p.slotAt d) p.layout)] :: rt0.locals := by
    simp [r3, r2, r1, rP, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare]
  have hs4 : StmtEvals X.table X.ctx r3 (.captureReturn [r] (.internalCall [r] g [.var a0, .var a1])) (.normal r4) :=
    stmtEvals_captureReturn (stmtEvals_internalCall hargs hG hfr hbody (callFinish_bool (r3 := r3) (frame := frame) (v := v) hGret hb0 hloc)) nofun
  set r5 : Runtime := { r4 with locals := [(r, bv), (a1, Value.fixedBytes 32 (lookupValue d.bindings l.m)), (a0, Value.storageSlotRef (p.slotAt d) p.layout)] :: rt1.locals }
  have hs5 : StmtEvals X.table X.ctx r4 (.assign (.var h) (.var r)) (.normal r5) := eval_assign_outer_bool hR.frames hrh ha1h ha0h rfl rfl rfl
  have hpop : r5.popScope = rt1 := by simp [r5, r4, r3, r2, r1, rP, rt0, rt1, Runtime.popScope, Runtime.pushScope, Runtime.declareLocal]
  exact ⟨hdeclH, by simpa [Result.mapRuntime, hpop] using stmtEvals_block (stmtListEvals_cons_normal hs1 (stmtListEvals_cons_normal hs2
    (stmtListEvals_cons_normal hs3 (stmtListEvals_cons_normal hs4 (stmtListEvals_singleton hs5)))))⟩

private theorem outRel_callee_sub {S1 S2 : DScope} {D1 D2 : List String} {rv : Bool}
    {cr : List (MExpr × Nat)} {d0 : DenoteState} {rt rt1 : Runtime} {o : StmtOutcome} {r : Result}
    (hsub : ∀ s ∈ S2.smallArr, s ∈ S1.smallArr)
    (h : OutRel X S1 d0 D1 false rv (.callee cr) rt1 o r) :
    OutRel X S2 d0 D2 false rv (.callee cr) rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢
  · exact absurd h.1 Bool.false_ne_true
  · obtain ⟨hrv, hc, hst, hE, herr, himm, hlog, hcb, hsa⟩ := h
    exact ⟨hrv, hc, hst, hE, herr, himm, hlog, hcb, fun s hs => hsa s (hsub s hs)⟩
  · exact h

def deadInitStmts : Option String → List MStmt
  | some z => [.letVar z (.literal 0)]
  | none => []

private theorem eval_not_bool_var {ctx : Context} {rt : Runtime} {h : String} {v : Nat} :
    let rt1 := rt.declareLocal h (Value.word (if v ≠ 0 then 1 else 0))
    ExprEvals ctx rt1 (.unary .logicalNot (.var h))
      (Value.word (if v = 0 then 1 else 0)) rt1 := by
  intro rt1
  have hhL : rt1.lookupLocal? h = some (Value.word (if v ≠ 0 then 1 else 0)) := by
    simp [rt1, Runtime.lookupLocal?, Runtime.declareLocal, lookup_declare_eq]
  have hhNB : rt1.lookupStorageBase? h = none := by simp [Runtime.lookupStorageBase?, hhL]
  have hvE : ExprEvals ctx rt1 (.var h) (Value.word (if v ≠ 0 then 1 else 0)) rt1 :=
    exprEvals_var hhNB hhL rfl
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have hvh := hvE g (by simp [Expr.orderFuel] at hf ⊢; omega)
  by_cases h0 : v = 0
  · subst h0; simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hvh ⊢
    simp [hvh, UnaryOp.apply, Value.forceAbiLazy, Value.expectWord, wordTruthy,
      SolidCore.Solidity.Source.boolWord, normWord, solidcore_simps]
  · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte] at hvh ⊢
    simp [hvh, UnaryOp.apply, Value.forceAbiLazy, Value.expectWord, wordTruthy,
      SolidCore.Solidity.Source.boolWord, normWord, solidcore_simps]

private theorem exec_iteNotCall_pre {d0 d1 : DenoteState} {rt1 : Runtime} {e : MExpr}
    {c : String} {dead : Option String} {v : Nat}
    (hR1 : SRel X { S with fmp := none } d0 d1 rt1)
    (hv : Denote.evalExpr X.oracle X.fields d1 e = some v)
    (hc : c ∉ S.mnames) (hd : ∀ z, dead = some z → z ∉ S.mnames ∧ z ≠ c) :
    ∃ d3, execStmtList X.oracle X.fields d1
        ([.letVar c (.logicalNot (.logicalNot (.eq e (.literal 0))))] ++ deadInitStmts dead) =
        .continue d3 ∧
      SRel X { S with fmp := none } d0 d3 rt1 ∧
      lookupValue d3.bindings c = (if v = 0 then 1 else 0) := by
  have hev : Denote.evalExpr X.oracle X.fields d1 (.logicalNot (.logicalNot (.eq e (.literal 0)))) =
      some (if v = 0 then 1 else 0) := by
    simp [Denote.evalExpr, hv, eval_literal, wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide)]
    by_cases h0 : v = 0 <;> simp [h0, Denote.boolWord]
  set d2 := { d1 with bindings := bindValue d1.bindings c (if v = 0 then 1 else 0) }
  have hletC : execStmtList X.oracle X.fields d1
      [.letVar c (.logicalNot (.logicalNot (.eq e (.literal 0))))] = .continue d2 := by
    rw [execStmtList_singleton, exec_letVar hev]
  have hR2 : SRel X { S with fmp := none } d0 d2 rt1 := hR1.bind _ hc
  cases hde : dead with
  | none => exact ⟨d2, by simpa [deadInitStmts] using hletC, hR2, lookupValue_bindValue_eq _ _ _⟩
  | some z =>
    obtain ⟨hz, hzc⟩ := hd z hde
    refine ⟨{ d2 with bindings := bindValue d2.bindings z 0 }, ?_, hR2.bind 0 hz, ?_⟩
    · rw [execStmtList_append_continue _ hletC, deadInitStmts, execStmtList_singleton,
        exec_letVar (eval_literal 0), wordNormalize_eq_of_lt (show 0 < 2 ^ 256 by decide)]
    · rw [lookupValue_bindValue_ne d2.bindings 0 hzc.symm, lookupValue_bindValue_eq]

private theorem iteNotCall_branch {cr : List (MExpr × Nat)} {preAll mt me : List MStmt}
    {ct ce : CStmt} {h c : String} {S1 S2 : DScope} {ft1 rv1 ft2 rv2 : Bool}
    {d0 d d3 : DenoteState} {rt rt1 : Runtime} {v : Nat}
    (hrt1 : rt1 = rt.declareLocal h (Value.word (if v ≠ 0 then 1 else 0)))
    (hpreAll : execStmtList X.oracle X.fields d preAll = .continue d3)
    (hc3 : lookupValue d3.bindings c = (if v = 0 then 1 else 0)) (hR3 : SRel X { S with fmp := none } d0 d3 rt1)
    (ht : StmtOK X { S with fmp := none } S1 ft1 rv1 (.callee cr) mt ct)
    (heB : StmtOK X { S with fmp := none } S2 ft2 rv2 (.callee cr) me ce)
    (hft : ft1 = false ∧ ft2 = false) (hrv : rv1 = rv2) :
    ∃ rB, StmtEvals X.table X.ctx rt1 (.ifElse (.unary .logicalNot (.var h)) ct ce) rB ∧
      OutRel X { S with fmp := none, smallArr := S1.smallArr.filter (S2.smallArr.contains ·) } d0
        (declsOf (.ifElse (.unary .logicalNot (.var h)) ct ce)) false rv1 (.callee cr) rt
        (execStmtList X.oracle X.fields d (preAll ++ [.ite (.localVar c) mt me])) rB := by
  have hnot := eval_not_bool_var (ctx := X.ctx) (rt := rt) (h := h) (v := v)
  by_cases h0 : v = 0
  · obtain ⟨rB, hrB, hoB⟩ := ht d0 d3 rt1 hR3
    refine ⟨rB, stmtEvals_ifElse_true (by simpa [hrt1, h0] using hnot) rfl (by decide) hrB, ?_⟩
    rw [execStmtList_append_continue _ hpreAll, execStmtList_singleton, exec_ite (by rw [eval_localVar, hc3])]
    simp only [h0, ↓reduceIte, bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true]
    rw [hft.1] at hoB; exact outRel_callee_sub (fun s hs => (List.mem_filter.mp hs).1) hoB
  · obtain ⟨rB, hrB, hoB⟩ := heB d0 d3 rt1 hR3
    refine ⟨rB, stmtEvals_ifElse_false (by simpa [hrt1, h0] using hnot) rfl rfl hrB, ?_⟩
    rw [execStmtList_append_continue _ hpreAll, execStmtList_singleton, exec_ite (by rw [eval_localVar, hc3])]
    simp only [h0, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
    rw [hft.2, ← hrv] at hoB; exact outRel_callee_sub (fun s hs => List.contains_iff_mem.mp (List.mem_filter.mp hs).2) hoB

/-- **Hoisted `!g(p, v)` branch** (`EnumerableSet._add`): `bool h = g(p, v); if (!h) ct else ce`
    against `pre ++ [letVar c (!!(e == 0))] ++ deadInitStmts dead ++ [ite c mt me]`. -/
theorem stmtListOK_iteNotCallEq0 {cr : List (MExpr × Nat)} {pre mt me : List MStmt} {e : MExpr}
    {ce0 : CExpr} {ct ce : CStmt} {G : InternalFunction} {p : PtrLink} {l : LocalLink}
    {p0 p1 b0 : BindingDecl} {h a0 a1 r g c : String} {dead : Option String}
    {S1 S2 : DScope} {ft1 rv1 ft2 rv2 : Bool}
    (hp : p ∈ S.ptrs) (hl : l ∈ S.locals) (hlfb : l.fb32 = true) (hlb : l.bits ≤ 256)
    (hG : X.table.lookup? g = some G) (hGp : G.params = [p0, p1]) (hp0 : p0.isStorageRef = true)
    (hp1 : p1.ty = .fixedBytes 32) (hGret : G.returns = [b0]) (hb0 : b0.ty = .bool)
    (hGbody : G.body = neZeroRetBody ce0) (hndG : p0.name ≠ p1.name)
    (hh : h ∉ S.cnames) (ha0l : a0 ≠ l.c) (ha1 : a1 ≠ a0) (hr0 : r ≠ a0) (hr1 : r ≠ a1)
    (hrh : r ≠ h) (ha0h : a0 ≠ h) (ha1h : a1 ≠ h) (hc : c ∉ S.mnames)
    (hd : ∀ z, dead = some z → z ∉ S.mnames ∧ z ≠ c) (hchk : X.ctx.checked = true)
    (he : ExprOK X (calleeScope G.params [.ptr p, .loc l] none S.smallArr S.consts) pre e ce0 256 true)
    (hfrPre : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars pre)
    (ht : StmtOK X { S with fmp := none } S1 ft1 rv1 (.callee cr) mt ct)
    (heB : StmtOK X { S with fmp := none } S2 ft2 rv2 (.callee cr) me ce)
    (hft : ft1 = false ∧ ft2 = false) (hrv : rv1 = rv2) :
    StmtListOK X S { S with fmp := none, smallArr := S1.smallArr.filter (S2.smallArr.contains ·) } false rv1 (.callee cr)
      (pre ++ [.letVar c (.logicalNot (.logicalNot (.eq e (.literal 0))))] ++ deadInitStmts dead ++ [.ite (.localVar c) mt me])
      (iteNotCallStmts h a0 p.c a1 l.c r g ct ce) := by
  intro d0 d rt hR
  obtain ⟨fr, _, hfr, hR0⟩ := call_enter (G := G) (srcs := [.ptr p, .loc l]) (as := [p.c, l.c]) hR
    (by simp [ParamSrcs, hGp, ArgSrc.paramOK, hlfb, hp1, hlb]) (by simp [hGp, hndG]) (by simp [hGp]) (by simp [ArgsLinked, hp, hl])
  have hfr' : G.initialFrame? [Value.storageSlotRef (p.slotAt d) p.layout, Value.fixedBytes 32 (lookupValue d.bindings l.m)] = some fr := by
    simpa [ArgSrc.cv, LocalLink.val, hlfb] using hfr
  rcases he d0 d ({ rt with locals := [fr] }).pushScope.pushScope
      (hR0.mono (calleeScope_le_fmp_consts _ _ _ _ _)).pushScope.pushScope with
      ⟨d1, hx1, hR1, v, hv, hv256, hce⟩ | ⟨hfalse, _⟩
  · have hce' : ExprEvals { X.ctx with checked := true } ({ rt with locals := [fr] }).pushScope.pushScope ce0
        (Value.word v) ({ rt with locals := [fr] }).pushScope.pushScope := by rw [ctx_checked_eq hchk]; exact hce
    obtain ⟨hdeclH, hblk⟩ := eval_callBlock_neZero hR hp hl hlfb hlb hG hfr' hGret hb0 hGbody hh ha0l ha1 hr0 hr1 hrh ha0h ha1h hce' hv256
    set rt1 := rt.declareLocal h (Value.word (if v ≠ 0 then 1 else 0))
    have hR1full : SRel X { S with fmp := none } d0 d1 rt1 :=
      (hR.restore (rt' := rt) hx1 hfrPre hR1.storage hR1.env hR1.errors hR1.imm.1 hR1.logs hR1.cleanBool
        none (fun _ h => by cases h) S.smallArr hR1.smallArr).declare _ hh
    obtain ⟨d3, hx3, hR3, hc3⟩ := exec_iteNotCall_pre hR1full hv hc hd
    have hpreAll : execStmtList X.oracle X.fields d (pre ++ [.letVar c (.logicalNot (.logicalNot (.eq e (.literal 0))))] ++ deadInitStmts dead) = .continue d3 := by
      rw [List.append_assoc, execStmtList_append_continue _ hx1, hx3]
    obtain ⟨rB, hrB, hoB⟩ := iteNotCall_branch rfl hpreAll hc3 hR3 ht heB hft hrv
    exact ⟨rB, stmtListEvals_cons_normal hdeclH (stmtListEvals_cons_normal hblk (stmtListEvals_singleton hrB)),
      outRel_callee_sub (fun _ h => h) hoB⟩
  · cases hfalse

end VeritySolidCore.Direct
