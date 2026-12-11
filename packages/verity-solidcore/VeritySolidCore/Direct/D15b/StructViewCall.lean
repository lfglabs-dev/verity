import VeritySolidCore.Direct.D15b.StructViewRules
import VeritySolidCore.Direct.CallRules3

/-!
# D15b: Tuple-returning internal calls and static struct-view entry agreement

Completes the static `k`-word struct-view pipeline on top of `StructViewRules`:
- `tupleStmtListOK_callTuple`: certifies the hoisted memory-struct call pattern
  `memoryVarDecl h; { storageAliasFromPath arg base path; memoryVarDecl r; captureReturn [r] (internalCall [r] g [var arg]); h = r }; return [h]`
  for a 1-storage-ref-param callee `g` whose body satisfies `TupleStmtListOK`.
- `structView_agrees`: lifts a `TupleStmtListOK` entry body (with leading `skip`/param-cleanup
  statements + `memoryLocalize (uintTupleTy k) retName`) to `DirectAgrees`.
-/

namespace VeritySolidCore.Direct.D15b

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-- Preserving `SRel` across a runtime update that only touches local `x` (and memory). -/
private theorem srel_change_one_local {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt rt' : Runtime}
    {x : String} (hrel : SRel X S d0 d rt)
    (hst : rt'.state = rt.state) (hfr : rt'.locals ≠ [])
    (hlk : ∀ c, c ≠ x → rt'.lookupLocal? c = rt.lookupLocal? c) :
    SRel X (S.dropC x) d0 d rt' := by
  refine ⟨hst ▸ hrel.storage, ?_, ?_, hrel.consts, ?_, hrel.env, hrel.ctxEnv, hrel.errors, hfr,
    ?_, ?_, hst ▸ hrel.imm, hrel.logs.congr rfl (by rw [hst]), hrel.fmp, hrel.cleanBool, hrel.smallArr⟩
  · intro l hl; simp [DScope.dropC] at hl
    simpa [hlk l.c hl.2] using hrel.locals l hl.1
  · intro p hp; simp [DScope.dropC] at hp
    simpa [hlk p.c hp.2] using hrel.ptrs p hp.1
  · intro e he; simp [DScope.dropC] at he
    simpa [hlk e.1 he.2] using hrel.envs e he.1
  · intro c hc; simp [DScope.dropC] at hc
    simpa [hlk c hc.2] using hrel.refs c hc.1
  · intro b hb; simp [DScope.dropC] at hb
    simpa [hlk b.1 hb.2] using hrel.fb b hb.1

/-- `LocalEnv.lookup?` on `declare` at a different variable name. -/
private theorem lookup_declare_ne {L : LocalEnv} {x c : String} {v : Value} (hne : c ≠ x) :
    LocalEnv.lookup? (LocalEnv.declare L x v) c = LocalEnv.lookup? L c := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, hne.symm]

/-- `LocalEnv.lookup?` on `declare` at the same variable name. -/
private theorem lookup_declare_eq {L : LocalEnv} {x : String} {v : Value} :
    LocalEnv.lookup? (LocalEnv.declare L x v) x = some v := by
  cases L <;> simp [LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]

/-- `LocalEnv.declare` is always non-empty. -/
private theorem declare_ne_nil (L : LocalEnv) (x : String) (v : Value) :
    LocalEnv.declare L x v ≠ [] := by
  cases L <;> simp [LocalEnv.declare]

private theorem frame_assign_lookup_eq {f f' : Frame} {h : String} {v : Value}
    (hf : Frame.assign? f h v = some f') : Frame.lookup? f' h = some v := by
  induction f generalizing f' with
  | nil => simp [Frame.assign?] at hf
  | cons kv tl ihf =>
    simp only [Frame.assign?] at hf
    by_cases hEq : kv.1 = h
    · simp [hEq] at hf; subst hf; simp [Frame.lookup?]
    · simp [hEq] at hf
      cases htl : Frame.assign? tl h v with
      | none => simp [htl] at hf
      | some tl' => simp [htl] at hf; subst hf; simp [Frame.lookup?, hEq, ihf htl]

private theorem frame_assign_none_lookup {f : Frame} {h : String} {v : Value}
    (hf : Frame.assign? f h v = none) : Frame.lookup? f h = none := by
  induction f with
  | nil => rfl
  | cons kv tl ihf =>
    simp only [Frame.assign?] at hf
    by_cases hEq : kv.1 = h
    · simp [hEq] at hf
    · simp [hEq] at hf
      cases htl : Frame.assign? tl h v with
      | some _ => simp [htl] at hf
      | none => simp [Frame.lookup?, hEq, ihf htl]

private theorem localEnv_assign_lookup_eq {rest rest' : LocalEnv} {h : String} {v : Value}
    (hRest : LocalEnv.assign? rest h v = some rest') : LocalEnv.lookup? rest' h = some v := by
  induction rest generalizing rest' with
  | nil => simp [LocalEnv.assign?] at hRest
  | cons f fs ih =>
    simp only [LocalEnv.assign?] at hRest
    cases hf : Frame.assign? f h v with
    | some f' => simp [hf] at hRest; subst hRest; simp [LocalEnv.lookup?, frame_assign_lookup_eq hf]
    | none =>
      simp [hf] at hRest
      cases hfs : LocalEnv.assign? fs h v with
      | none => simp [hfs] at hRest
      | some fs' => simp [hfs] at hRest; subst hRest; simp [LocalEnv.lookup?, frame_assign_none_lookup hf, ih hfs]

/-- Assigning `h` in `top :: rest` when `h` is absent from `top` updates `rest` and survives `tail`. -/
private theorem lookup_tail_assign_not_top {top : Frame} {rest L' : LocalEnv}
    {h : String} {v : Value}
    (hnt : Frame.lookup? top h = none) (hA : LocalEnv.assign? (top :: rest) h v = some L') :
    LocalEnv.lookup? L'.tail h = some v := by
  have hnone : Frame.assign? top h v = none := by
    clear hA; induction top with
    | nil => rfl
    | cons kv tl ih =>
      simp only [Frame.lookup?] at hnt
      by_cases hEq : kv.1 = h
      · simp [hEq] at hnt
      · simp [hEq] at hnt; simp [Frame.assign?, hEq, ih hnt]
  simp only [LocalEnv.assign?, hnone] at hA
  cases hRest : LocalEnv.assign? rest h v with
  | none => simp [hRest] at hA
  | some rest' => simp [hRest] at hA; subst hA; exact localEnv_assign_lookup_eq hRest

/-- `MemoryMap.insertLoop` stores `v` at `id`. -/
private theorem memoryMap_lookup_insertLoop (m : MemoryMap) (id : Nat) (v : Value) :
    (m.insertLoop id v).lookup? id = some v := by
  simp [MemoryMap.insertLoop, MemoryMap.lookup?]

/-- `internalCallFinish` for a single `uintTupleTy k`-returning callee assigning into a memory-ref target `r`. -/
private theorem internalCallFinish_uintTuple {fn : InternalFunction} {retB : BindingDecl} {k : Nat}
    {r : String} {savedLocals : LocalEnv} {rt2 : Runtime} {v : Value} {ws : List Word} {idR : Nat}
    (hret : fn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (htv : TupleValAt rt2 v ws) (hlen : ws.length = k) (hlt : ∀ w ∈ ws, w < 2 ^ 256)
    (hr : LocalEnv.lookup? savedLocals r = some (Value.memoryRef idR)) :
    ∃ (rtA : Runtime) (idOut : Nat) (L' : LocalEnv), LocalEnv.assign? savedLocals r (Value.memoryRef idOut) = some L' ∧
      rtA.state = rt2.state ∧
      internalCallFinish fn [r] savedLocals (.returned rt2 [v]) =
        pure (.normal { rtA with locals := L' }) ∧
      0 < rtA.nextMemory ∧
      rtA.loadMemory? idOut = some (Value.tuple (ws.map Value.word)) ∧
      L'.lookup? r = some (Value.memoryRef idOut) ∧
      ∀ c, c ≠ r → L'.lookup? c = savedLocals.lookup? c := by
  have hderef := htv.deref
  have hcoe := coerceValue_uintTuple hlen hlt
  rcases htv with rfl | ⟨id, rfl, hpos, hld⟩
  · have hmsv : ({ rt2 with locals := savedLocals }).memoryStoredValue (Value.tuple (ws.map Value.word)) =
        ({ rt2 with locals := savedLocals }, Value.tuple (ws.map Value.word)) := by
      have haux : ∀ (xs : List Word) (rt : Runtime),
          rt.memoryStoredValues (xs.map Value.word) = (rt, xs.map Value.word) := by
        intro xs; induction xs with
        | nil => intro rt; rfl
        | cons w xs ih => intro rt; simp [Runtime.memoryStoredValues, Value.isMemoryObject, ih]
      simp [Runtime.memoryStoredValue, haux]
    obtain ⟨L', hL', hlk_r, hlk_o⟩ := localEnv_assign (v := Value.memoryRef rt2.nextMemory) hr
    refine ⟨(rt2.allocMemory (Value.tuple (ws.map Value.word))).1, rt2.nextMemory, L', hL', rfl, ?_, ?_, ?_, hlk_r, hlk_o⟩
    · simp [internalCallFinish, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
        hret, hty, hderef, hcoe, internalCallAssign,
        Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?,
        Runtime.lookupLocal?, hr, Value.isMemoryObject, hmsv, Runtime.allocMemory,
        Runtime.assignLocalRaw?, hL', solidcore_simps]
    · simp [Runtime.allocMemory]
    · simp [Runtime.allocMemory, Runtime.loadMemory?, memoryMap_lookup_insertLoop]
  · obtain ⟨L', hL', hlk_r, hlk_o⟩ := localEnv_assign (v := Value.memoryRef id) hr
    refine ⟨rt2, id, L', hL', rfl, ?_, hpos, hld, hlk_r, hlk_o⟩
    simp [internalCallFinish, coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
      hret, internalCallAssign, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
      Runtime.assignLocal?, Runtime.lookupLocal?, hr, Runtime.assignLocalRaw?, hL', solidcore_simps]

/-- Helper: step a `Stmt.internalCall` + `Stmt.captureReturn` when body evals to `res`. -/
private theorem stmtEvals_captureInternalCall {table : FunctionTable} {ctx : Context}
    {rt1 cRt : Runtime} {g arg r : String} {fn : InternalFunction} {argV : Value} {res fin : Result}
    (hfn : table.lookup? g = some fn)
    (harg : Expr.evalRefArgList ctx rt1 [.var arg] = pure ([argV], rt1))
    (hEnt : internalCallEnter? fn [argV] rt1 = some (cRt, rt1.locals))
    (hBody : StmtEvals table { ctx with checked := true } cRt fn.body res)
    (hFin : internalCallFinish fn [r] rt1.locals res = pure fin)
    (hNotRet : ∀ rt' vs, fin ≠ .returned rt' vs) :
    StmtEvals table ctx rt1 (.captureReturn [r] (.internalCall [r] g [.var arg])) fin := by
  obtain ⟨f, hf⟩ := hBody
  refine ⟨f + 2, ?_⟩
  rw [Stmt.eval, Stmt.eval]
  cases fin with
  | returned rt' vs => exact absurd rfl (hNotRet rt' vs)
  | normal _ | reverted _ _ | broke _ | continued _ | selfdestructed _ =>
    simp [harg, hfn, hEnt, hf, hFin, solidcore_simps]

/-- Build the 1-storage-ref-param callee scope for `exec_callTuple`. -/
def tupleCalleeScope (S1 : DScope) (pName : String) (pt : PtrLink) : DScope :=
  { ptrs := [{ c := pName, slot := pt.slot, layout := pt.layout, src := pt.src }]
    consts := S1.consts, fmp := S1.fmp, smallArr := S1.smallArr }

private theorem exec_callTuple_enter {X : DCtx} {S1 : DScope} {k : Nat}
    {arg : String} {fn : InternalFunction} {p retB : BindingDecl} {pt : PtrLink}
    (hp : fn.params = [p]) (hret : fn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (hrsr : retB.isStorageRef = false) (hnePR : p.name ≠ retB.name)
    (hpt : pt ∈ S1.ptrs) (hptC : pt.c = arg) {d0 d1 : DenoteState} {rt1 : Runtime}
    (hrel1 : SRel X S1 d0 d1 rt1) :
    ∃ frame cRt2,
      Expr.evalRefArgList X.ctx rt1 [.var arg] = pure ([ArgSrc.cv d0 d1 (.ptr pt)], rt1) ∧
      internalCallEnter? fn [ArgSrc.cv d0 d1 (.ptr pt)] rt1 = some ({ rt1 with locals := [frame] }, rt1.locals) ∧
      StmtEvals X.table X.ctx ({ rt1 with locals := [frame] }).pushScope (.memoryLocalize (uintTupleTy k) retB.name) (.normal cRt2) ∧
      SRel X (tupleCalleeScope S1 p.name pt) d0 d1 cRt2 := by
  have hps : ParamSrcs fn.params [.ptr pt] := by rw [hp]; simp [ParamSrcs, ArgSrc.paramOK]
  have hnd : (fn.params.map (·.name)).Nodup := by rw [hp]; simp
  have hlen : fn.params.length = ([ArgSrc.ptr pt]).length := by rw [hp]; rfl
  have hlinks : ArgsLinked S1 [arg] [.ptr pt] := by simp [ArgsLinked, hpt, hptC]
  obtain ⟨frame, hargEv, hFrame, hRelFrame⟩ := call_enter hrel1 hps hnd hlen hlinks
  simp only [List.map_singleton] at hargEv hFrame
  have hEnt : internalCallEnter? fn [ArgSrc.cv d0 d1 (.ptr pt)] rt1 = some ({ rt1 with locals := [frame] }, rt1.locals) := by
    simp [internalCallEnter?, hFrame]
  have hFrameEq : frame = [(p.name, Value.storageSlotRef (pt.slotAt d1) pt.layout), (retB.name, (uintTupleTy k).defaultValue)] := by
    simp [InternalFunction.initialFrame?, hp, hret, hty, hrsr, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?,
      InternalFunction.returnDefaultBindings, BindingDecl.defaultBinding, ArgSrc.cv, solidcore_simps] at hFrame
    exact hFrame.symm
  set cRt : Runtime := { rt1 with locals := [frame] }
  have hrRet : cRt.pushScope.lookupLocal? retB.name = some ((uintTupleTy k).defaultValue) := by
    simp [cRt, hFrameEq, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, hnePR]
  obtain ⟨_, Lloc, _, hlkO, hLocEv⟩ := stmtEvals_memoryLocalize_uintTuple (table := X.table) (ctx := X.ctx) hrRet
  have hLne : Lloc ≠ [] := by
    cases h : Lloc with
    | nil => have := hlkO p.name hnePR; simp [h, cRt, hFrameEq, Runtime.pushScope, LocalEnv.lookup?, Frame.lookup?] at this
    | cons _ _ => simp
  let cRt2 := { (cRt.pushScope.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1 with locals := Lloc }
  have hRelC : SRel X (tupleCalleeScope S1 p.name pt) d0 d1 cRt2 := by
    have hRel1 := srel_change_one_local (rt' := cRt2) (x := retB.name) (SRel.pushScope hRelFrame) rfl hLne
      (fun c hc => by simp [cRt2, Runtime.lookupLocal?, hlkO c hc])
    simpa [calleeScope, tupleCalleeScope, hp, DScope.dropC, hnePR] using hRel1
  exact ⟨frame, cRt2, hargEv, hEnt, hLocEv, hRelC⟩

/-- Execute a 1-storage-ref-param tuple-returning internal call `captureReturn [r] (internalCall [r] g [var arg])`. -/
private theorem exec_callTuple {X : DCtx} {S1 : DScope} {k : Nat}
    {g arg r : String} {fn : InternalFunction} {p retB : BindingDecl}
    {gBody : List CStmt} {ms : List MStmt} {pt : PtrLink}
    (hchk : X.ctx.checked = true) (hfn : X.table.lookup? g = some fn)
    (hp : fn.params = [p]) (hret : fn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (hrsr : retB.isStorageRef = false) (hnePR : p.name ≠ retB.name)
    (hbody : fn.body = .block [.skip, .memoryLocalize (uintTupleTy k) retB.name, .block gBody])
    (hpt : pt ∈ S1.ptrs) (hptC : pt.c = arg)
    (hg : TupleStmtListOK X k (tupleCalleeScope S1 p.name pt) ms gBody)
    {d0 d1 : DenoteState} {rt1 : Runtime} {idR : Nat}
    (hrel1 : SRel X S1 d0 d1 rt1) (hr : rt1.lookupLocal? r = some (Value.memoryRef idR)) :
    match execStmtList X.oracle X.fields d1 ms with
    | .revertWithData bytes =>
        ∃ rt' err, StmtEvals X.table X.ctx rt1 (.captureReturn [r] (.internalCall [r] g [.var arg])) (.reverted rt' err) ∧
          RevertAgrees X.P bytes err
    | .stop d' =>
        d'.observedStop = false ∧
        ∃ ws, d'.observedReturnWords = some ws ∧ ws.length = k ∧ (∀ w ∈ ws, w < 2 ^ 256) ∧
          ∃ (rtA : Runtime) (idOut : Nat) (L' : LocalEnv), LocalEnv.assign? rt1.locals r (Value.memoryRef idOut) = some L' ∧
            StmtEvals X.table X.ctx rt1 (.captureReturn [r] (.internalCall [r] g [.var arg])) (.normal { rtA with locals := L' }) ∧
            0 < rtA.nextMemory ∧ rtA.loadMemory? idOut = some (Value.tuple (ws.map Value.word)) ∧
            L'.lookup? r = some (Value.memoryRef idOut) ∧ (∀ c, c ≠ r → L'.lookup? c = rt1.locals.lookup? c) ∧
            StorageAgrees d'.world rtA.state ∧ LogsRel X d' { rtA with locals := L' }
    | .revert | .return _ _ | .continue _ => False := by
  have hctxEq : { X.ctx with checked := true } = X.ctx := by cases h : X.ctx; simp_all
  obtain ⟨frame, cRt2, hargEv, hEnt, hLocEv, hRelC⟩ := exec_callTuple_enter hp hret hty hrsr hnePR hpt hptC hrel1
  have hg' := hg d0 d1 cRt2.pushScope (SRel.pushScope hRelC)
  have hWrap : ∀ res, StmtListEvals X.table X.ctx cRt2.pushScope gBody res →
      StmtEvals X.table { X.ctx with checked := true } { rt1 with locals := [frame] } fn.body
        ((res.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope) := by
    intro res hres; rw [hbody, hctxEq]
    exact stmtEvals_block (stmtListEvals_cons_normal (stmtEvals_skip _ _ _)
      (stmtListEvals_cons_normal hLocEv (stmtListEvals_singleton (stmtEvals_block hres))))
  cases hx : execStmtList X.oracle X.fields d1 ms with
  | revert | «return» _ _ | «continue» _ => rw [hx] at hg'; exact hg'
  | revertWithData bytes =>
    rw [hx] at hg'; obtain ⟨rt', err, hsc, hrev⟩ := hg'
    exact ⟨rt'.popScope.popScope, err,
      stmtEvals_captureInternalCall hfn hargEv hEnt (hWrap _ hsc) (by simp [internalCallFinish, Result.mapRuntime]) (by simp), hrev⟩
  | stop d' =>
    rw [hx] at hg'; obtain ⟨hns, ws, hrw, hlen, hlt, rt', v, hsc, htv, hsto, hlog⟩ := hg'
    obtain ⟨rtA, idOut, L', hL', hstA, hFin, hpos, hld, hlkR, hlkO'⟩ :=
      internalCallFinish_uintTuple (rt2 := rt'.popScope.popScope) hret hty htv hlen hlt hr
    exact ⟨hns, ws, hrw, hlen, hlt, rtA, idOut, L', hL',
      stmtEvals_captureInternalCall hfn hargEv hEnt (hWrap _ hsc) (by simpa [Result.mapRuntime] using hFin) (by simp),
      hpos, hld, hlkR, hlkO', hstA ▸ hsto, hlog.congr rfl (congrArg State.events hstA)⟩

/-- Pure path expressions (`.word` or `.var`) never modify `locals`. -/
def isSimplePathExpr : CExpr → Bool
  | .word _ | .var _ => true
  | _ => false

private theorem evalFuel_simple_locals {ctx : Context} (f : Nat) (e : CExpr) (rt rt' : Runtime) (v : Value)
    (hs : isSimplePathExpr e = true) (he : Expr.evalFuel f ctx rt e = pure (v, rt')) : rt'.locals = rt.locals := by
  cases f with
  | zero => simp [Expr.evalFuel] at he; cases he
  | succ f =>
    cases e <;> simp [isSimplePathExpr] at hs
    · cases he; rfl
    · simp only [Expr.evalFuel] at he
      cases hsb : rt.lookupStorageBase? _ with
      | some base =>
        rw [hsb] at he
        cases hld : Runtime.loadStorageBasePath ctx rt base [] <;> simp [hld, solidcore_simps] at he
        · cases he
        · cases he; rfl
      | none =>
        rw [hsb] at he
        cases hlk : rt.lookupLocal? _ with
        | none => rw [hlk] at he; cases he
        | some val =>
          rw [hlk] at he
          cases hdr : rt.derefMemoryValue val <;> simp [hdr, solidcore_simps] at he
          · cases he
          · cases he; rfl

/-- Evaluating a list of simple path expressions leaves `locals` unchanged. -/
private theorem evalList_simple_locals {ctx : Context} {rt rt' : Runtime} {es : List CExpr} {vs : List Value}
    (hsimp : ∀ e ∈ es, isSimplePathExpr e = true)
    (h : Expr.evalList ctx rt es = pure (vs, rt')) : rt'.locals = rt.locals := by
  have hL : ∀ (es : List CExpr) (f : Nat) (rt rt' : Runtime) (vs : List Value),
      (∀ e ∈ es, isSimplePathExpr e = true) → Expr.evalListFuel f ctx rt es = pure (vs, rt') →
      rt'.locals = rt.locals := by
    intro es; induction es with
    | nil =>
      intro f rt rt' vs _ he; cases f with
      | zero => simp [Expr.evalListFuel] at he; cases he
      | succ f => simp [Expr.evalListFuel] at he; cases he; rfl
    | cons e es ih =>
      intro f rt rt' vs hs he; cases f with
      | zero => simp [Expr.evalListFuel] at he; cases he
      | succ f =>
        simp only [Expr.evalListFuel, bind] at he
        cases he1 : Expr.evalFuel f ctx rt e with
        | request _ _ => simp [he1, EvmCompiler.Simulation.Interaction.bind, pure, EvmCompiler.Simulation.Interaction.pure] at he
        | done res =>
          rw [he1] at he; cases res with
          | error _ => simp [EvmCompiler.Simulation.Interaction.bind, pure, EvmCompiler.Simulation.Interaction.pure] at he
          | ok p =>
            simp only [EvmCompiler.Simulation.Interaction.bind] at he
            cases he2 : Expr.evalListFuel f ctx p.2 es with
            | request _ _ => simp [he2, EvmCompiler.Simulation.Interaction.bind, pure, EvmCompiler.Simulation.Interaction.pure] at he
            | done res2 =>
              rw [he2] at he; cases res2 with
              | error _ => simp [EvmCompiler.Simulation.Interaction.bind, pure, EvmCompiler.Simulation.Interaction.pure] at he
              | ok p2 =>
                simp only [EvmCompiler.Simulation.Interaction.bind] at he; cases he
                rw [ih f p.2 p2.2 p2.1 (fun x hx => hs x (List.mem_cons_of_mem _ hx)) he2,
                  evalFuel_simple_locals f e rt p.2 p.1 (hs e (List.mem_cons_self ..)) he1]
  exact hL es _ rt rt' vs hsimp h

/-- `storageAliasFromPath arg base path` on `rt` with simple `path` yields `rt1.locals = LocalEnv.declare rt.locals arg ref`. -/
private theorem storageAliasFromPath_locals {table : FunctionTable} {ctx : Context}
    {rt rt1 : Runtime} {arg base : String} {path : List CExpr}
    (hsimp : ∀ e ∈ path, isSimplePathExpr e = true)
    (hev : StmtListEvals table ctx rt [.storageAliasFromPath arg base path] (.normal rt1)) :
    ∃ ref, rt1.locals = LocalEnv.declare rt.locals arg ref := by
  obtain ⟨f, hf⟩ := hev
  cases f with
  | zero => simp [Stmt.evalList, Stmt.eval, solidcore_simps] at hf; cases hf
  | succ f =>
    simp only [Stmt.evalList, Stmt.eval, bind] at hf
    cases hsb : rt.lookupStorageBase? base with
    | none => simp [hsb, solidcore_simps] at hf; cases hf
    | some b =>
      simp only [hsb] at hf
      cases hevL : (Expr.evalList ctx rt path).caught with
      | request _ _ => simp [hevL, EvmCompiler.Simulation.Interaction.bind, solidcore_simps] at hf; cases hf
      | done res =>
        rw [hevL] at hf; cases res with
        | error _ => simp [EvmCompiler.Simulation.Interaction.bind, solidcore_simps] at hf; cases hf
        | ok r1 =>
          simp only [EvmCompiler.Simulation.Interaction.bind] at hf
          cases r1 with
          | error _ => simp [solidcore_simps] at hf; cases hf
          | ok p =>
            have hp : Expr.evalList ctx rt path = pure p := by
              cases hraw : Expr.evalList ctx rt path with
              | request _ _ => rw [hraw] at hevL; cases hevL
              | done res =>
                rw [hraw] at hevL; cases res with
                | error f => cases f <;> cases hevL
                | ok q => cases hevL; rfl
            cases hbind : p.2.bindStorageRef ctx b p.1 with
            | error _ =>
              simp [hbind, pure, EvmCompiler.Simulation.Interaction.pure, solidcore_simps] at hf
            | ok ref =>
              simp [hbind, pure, EvmCompiler.Simulation.Interaction.pure, solidcore_simps] at hf
              subst hf
              exact ⟨ref, by simp [Runtime.declareLocal, evalList_simple_locals hsimp hp]⟩

/-- After `storageAliasFromPath` + `memoryVarDecl r` + `assign r` + `assign h`, `popScope` sees `h := v`. -/
private theorem popScope_lookup_h {rtH rtA : Runtime} {arg r h : String} {ref vR vH : Value}
    {rt1_loc L' L'' : LocalEnv} (hneAH : arg ≠ h) (hneRH : r ≠ h)
    (h1 : rt1_loc = LocalEnv.declare rtH.pushScope.locals arg ref)
    (hL' : LocalEnv.assign? (LocalEnv.declare rt1_loc r vR) r vH = some L')
    (hL'' : LocalEnv.assign? L' h vH = some L'') :
    ({ rtA with locals := L'' }).popScope.lookupLocal? h = some vH := by
  subst h1
  have hEq : LocalEnv.declare (LocalEnv.declare rtH.pushScope.locals arg ref) r vR =
      [(r, vR), (arg, ref)] :: rtH.locals := rfl
  rw [hEq] at hL'
  have hL'eq : L' = [(r, vH), (arg, ref)] :: rtH.locals := by
    simp [LocalEnv.assign?, Frame.assign?] at hL'; exact hL'.symm
  rw [hL'eq] at hL''
  have hnt : Frame.lookup? [(r, vH), (arg, ref)] h = none := by
    simp [Frame.lookup?, hneRH, hneAH]
  simpa [Runtime.popScope, Runtime.lookupLocal?] using lookup_tail_assign_not_top hnt hL''

private theorem callTuple_stop_eval {X : DCtx} {k idOut : Nat} {h r g arg base : String} {path : List CExpr}
    {rt rt1 rtA : Runtime} {ref : Value} {L' : LocalEnv}
    (hneAH : arg ≠ h) (hneHR : h ≠ r)
    (hDeclH : StmtEvals X.table X.ctx rt (.memoryVarDecl (uintTupleTy k) h none)
      (.normal ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
        (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2)))
    (hsc1 : StmtListEvals X.table X.ctx
      ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
        (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2).pushScope
      [.storageAliasFromPath arg base path] (.normal rt1))
    (hLoc1 : rt1.locals = LocalEnv.declare
      ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
        (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2).pushScope.locals arg ref)
    (hDeclR : StmtEvals X.table X.ctx rt1 (.memoryVarDecl (uintTupleTy k) r none)
      (.normal ((rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal r
        (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2)))
    (hsc2 : StmtEvals X.table X.ctx
      ((rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal r
        (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2)
      (.captureReturn [r] (.internalCall [r] g [.var arg])) (.normal { rtA with locals := L' }))
    (hL' : ((rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal r
        (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2).locals.assign? r (Value.memoryRef idOut) = some L')
    (hLkHA : ({ rtA with locals := L' }).lookupLocal? h = some (Value.memoryRef rt.nextMemory))
    (hlkR' : ({ rtA with locals := L' }).lookupLocal? r = some (Value.memoryRef idOut)) :
    ∃ L'', StmtListEvals X.table X.ctx rt
      [.memoryVarDecl (uintTupleTy k) h none, .block [.storageAliasFromPath arg base path,
        .memoryVarDecl (uintTupleTy k) r none, .captureReturn [r] (.internalCall [r] g [.var arg]),
        .assign (.var h) (.var r)], .returnValues [.var h]]
      (.returned ({ rtA with locals := L'' }).popScope [Value.memoryRef idOut]) := by
  obtain ⟨L'', hL'', _, hAsn⟩ := stmtEvals_assign_memRef (table := X.table) (ctx := X.ctx) hLkHA hlkR'
  have hLkHPop := popScope_lookup_h (rtA := rtA) hneAH hneHR.symm hLoc1 hL' hL''
  have hBlk := stmtEvals_block (sle_append_normal hsc1 (stmtListEvals_cons_normal hDeclR
    (stmtListEvals_cons_normal hsc2 (stmtListEvals_singleton hAsn))))
  exact ⟨L'', stmtListEvals_cons_normal hDeclH (stmtListEvals_cons_normal hBlk
    (stmtListEvals_singleton (stmtEvals_return_memRef hLkHPop)))⟩

private theorem callTuple_after_setup {X : DCtx} {S1 : DScope} {k : Nat}
    {h r g arg base : String} {path : List CExpr} {fn : InternalFunction} {p retB : BindingDecl}
    {gBody : List CStmt} {msCall : List MStmt} {pt : PtrLink} {d0 d1 : DenoteState} {rt rt1 : Runtime} {ref : Value}
    (hchk : X.ctx.checked = true) (hneAH : arg ≠ h) (hneHR : h ≠ r)
    (hfn : X.table.lookup? g = some fn) (hp : fn.params = [p]) (hret : fn.returns = [retB])
    (hty : retB.ty = uintTupleTy k) (hrsr : retB.isStorageRef = false) (hnePR : p.name ≠ retB.name)
    (hbody : fn.body = .block [.skip, .memoryLocalize (uintTupleTy k) retB.name, .block gBody])
    (hpt : pt ∈ (S1.dropC r).ptrs) (hptC : pt.c = arg)
    (hg : TupleStmtListOK X k (tupleCalleeScope (S1.dropC r) p.name pt) msCall gBody)
    (hDeclH : StmtEvals X.table X.ctx rt (.memoryVarDecl (uintTupleTy k) h none)
      (.normal ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
        (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2)))
    (hsc1 : StmtListEvals X.table X.ctx ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
      (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2).pushScope [.storageAliasFromPath arg base path] (.normal rt1))
    (hrel1 : SRel X S1 d0 d1 rt1) (hLoc1 : rt1.locals = LocalEnv.declare
      ((rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
        (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2).pushScope.locals arg ref)
    (hLkH1 : rt1.lookupLocal? h = some (Value.memoryRef rt.nextMemory)) :
    match execStmtList X.oracle X.fields d1 msCall with
    | .revertWithData bytes =>
        ∃ rt' err, StmtListEvals X.table X.ctx rt [.memoryVarDecl (uintTupleTy k) h none,
          .block [.storageAliasFromPath arg base path, .memoryVarDecl (uintTupleTy k) r none,
            .captureReturn [r] (.internalCall [r] g [.var arg]), .assign (.var h) (.var r)], .returnValues [.var h]] (.reverted rt' err) ∧ RevertAgrees X.P bytes err
    | .stop d' =>
        d'.observedStop = false ∧ ∃ ws, d'.observedReturnWords = some ws ∧ ws.length = k ∧ (∀ w ∈ ws, w < 2 ^ 256) ∧
          ∃ rt' v, StmtListEvals X.table X.ctx rt [.memoryVarDecl (uintTupleTy k) h none,
            .block [.storageAliasFromPath arg base path, .memoryVarDecl (uintTupleTy k) r none,
              .captureReturn [r] (.internalCall [r] g [.var arg]), .assign (.var h) (.var r)], .returnValues [.var h]] (.returned rt' [v]) ∧
            TupleValAt rt' v ws ∧ StorageAgrees d'.world rt'.state ∧ LogsRel X d' rt'
    | .revert | .return _ _ | .continue _ => False := by
  obtain ⟨hDeclR, _, _, hAllocR2⟩ := stmtEvals_memoryVarDecl_uintTuple (table := X.table) (ctx := X.ctx) (rt := rt1) (k := k) (x := r)
  set rtR := (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal r (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2
  have hRelR : SRel X (S1.dropC r) d0 d1 rtR := srel_change_one_local hrel1 rfl (declare_ne_nil _ _ _)
    (fun c hc => by simp [rtR, Runtime.declareLocal, Runtime.lookupLocal?, Runtime.allocMemory, lookup_declare_ne hc])
  have hLkR : rtR.lookupLocal? r = some (Value.memoryRef rt1.nextMemory) := by simp [rtR, hAllocR2, Runtime.declareLocal, Runtime.lookupLocal?, lookup_declare_eq]
  have hLkHR : rtR.lookupLocal? h = some (Value.memoryRef rt.nextMemory) := by simpa [rtR, Runtime.declareLocal, Runtime.lookupLocal?, Runtime.allocMemory, lookup_declare_ne hneHR] using hLkH1
  have hCall := exec_callTuple hchk hfn hp hret hty hrsr hnePR hbody hpt hptC hg hRelR hLkR
  cases hx2 : execStmtList X.oracle X.fields d1 msCall with
  | revert | «return» _ _ | «continue» _ => rw [hx2] at hCall; exact hCall
  | revertWithData bytes =>
    rw [hx2] at hCall; obtain ⟨rt', err, hsc2, hrev⟩ := hCall
    exact ⟨rt'.popScope, err, stmtListEvals_cons_normal hDeclH (stmtListEvals_cons_abrupt (stmtEvals_block
      (sle_append_normal hsc1 (stmtListEvals_cons_normal hDeclR (stmtListEvals_cons_abrupt hsc2 (by simp))))) (by simp)), hrev⟩
  | stop d' =>
    rw [hx2] at hCall; obtain ⟨hns, ws, hrw, hlen, hlt, rtA, idOut, L', hL', hsc2, hpos, hld, hlkR', hlkO', hsto, hlog⟩ := hCall
    obtain ⟨L'', hEv⟩ := callTuple_stop_eval hneAH hneHR hDeclH hsc1 hLoc1 hDeclR hsc2 hL' (by simpa [Runtime.lookupLocal?, hlkO' h hneHR] using hLkHR) hlkR'
    exact ⟨hns, ws, hrw, hlen, hlt, ({ rtA with locals := L'' }).popScope, Value.memoryRef idOut, hEv, Or.inr ⟨idOut, rfl, hpos, hld⟩, hsto, hlog⟩

/-- Certify the hoisted tuple-call pattern for static struct-returning views. -/
theorem tupleStmtListOK_callTuple {X : DCtx} {S S1 : DScope} {k : Nat}
    {h r g arg base : String} {path : List CExpr} {fn : InternalFunction} {p retB : BindingDecl}
    {gBody : List CStmt} {msSetup msCall : List MStmt} {pt : PtrLink}
    (hchk : X.ctx.checked = true) (hneAH : arg ≠ h) (hneHR : h ≠ r)
    (hsimp : ∀ e ∈ path, isSimplePathExpr e = true)
    (hSetup : StmtListOK X (S.dropC h) S1 true false (.callee []) msSetup [.storageAliasFromPath arg base path])
    (hfn : X.table.lookup? g = some fn) (hp : fn.params = [p]) (_hpsr : p.isStorageRef = true)
    (hret : fn.returns = [retB]) (hty : retB.ty = uintTupleTy k) (hrsr : retB.isStorageRef = false)
    (hnePR : p.name ≠ retB.name)
    (hbody : fn.body = .block [.skip, .memoryLocalize (uintTupleTy k) retB.name, .block gBody])
    (hpt : pt ∈ (S1.dropC r).ptrs) (hptC : pt.c = arg)
    (hg : TupleStmtListOK X k (tupleCalleeScope (S1.dropC r) p.name pt) msCall gBody) :
    TupleStmtListOK X k S (msSetup ++ msCall)
      [.memoryVarDecl (uintTupleTy k) h none,
       .block [.storageAliasFromPath arg base path, .memoryVarDecl (uintTupleTy k) r none,
         .captureReturn [r] (.internalCall [r] g [.var arg]), .assign (.var h) (.var r)],
       .returnValues [.var h]] := by
  intro d0 d rt hrel
  obtain ⟨hDeclH, _, _, hAllocH2⟩ := stmtEvals_memoryVarDecl_uintTuple (table := X.table) (ctx := X.ctx) (rt := rt) (k := k) (x := h)
  set rtH := (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1.declareLocal h
    (rt.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).2
  have hRelH : SRel X (S.dropC h) d0 d rtH := srel_change_one_local hrel rfl (declare_ne_nil _ _ _)
    (fun c hc => by simp [rtH, Runtime.declareLocal, Runtime.lookupLocal?, Runtime.allocMemory, lookup_declare_ne hc])
  have hLkH : rtH.pushScope.lookupLocal? h = some (Value.memoryRef rt.nextMemory) := by
    simp [rtH, hAllocH2, Runtime.pushScope, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, lookup_declare_eq]
  obtain ⟨res1, hsc1, hro1⟩ := hSetup d0 d rtH.pushScope (SRel.pushScope hRelH)
  rw [Proofs.ControlFlow.execStmtList_append]
  cases hx1 : execStmtList X.oracle X.fields d msSetup with
  | revert | «return» _ _ | stop _ => rw [hx1] at hro1; cases res1 <;> simp [OutRel] at hro1
  | revertWithData bytes =>
    rw [hx1] at hro1; cases res1 <;> simp [OutRel] at hro1
    exact ⟨_, _, stmtListEvals_cons_normal hDeclH (stmtListEvals_cons_abrupt (stmtEvals_block (sle_append_abrupt (by simp) hsc1)) (by simp)), hro1⟩
  | «continue» d1 =>
    rw [hx1] at hro1
    cases res1 with
    | reverted _ _ | returned _ _ | broke _ | continued _ | selfdestructed _ => simp [OutRel] at hro1
    | normal rt1 =>
      simp only [OutRel] at hro1; obtain ⟨_, hrel1, _⟩ := hro1; dsimp only
      obtain ⟨ref, hLoc1⟩ := storageAliasFromPath_locals hsimp hsc1
      have hLkH1 : rt1.lookupLocal? h = some (Value.memoryRef rt.nextMemory) := by
        simpa [Runtime.lookupLocal?, hLoc1, lookup_declare_ne hneAH.symm] using hLkH
      exact callTuple_after_setup hchk hneAH hneHR hfn hp hret hty hrsr hnePR hbody hpt hptC hg hDeclH hsc1 hrel1 hLoc1 hLkH1

private theorem structView_after_pro {X : DCtx} {S1 : DScope} {k : Nat}
    {msBody : List MStmt} {csPro csBody : List CStmt} {cfn : FunctionDef} {retB : BindingDecl}
    {world : Verity.ContractState} {cs : State} {frame : Frame} {d1 d2 : DenoteState} {rt1 : Runtime}
    (hret : cfn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (hBody : cfn.body = .block (csPro ++ [.memoryLocalize (uintTupleTy k) retB.name, .block csBody]))
    (hsc1 : StmtListEvals X.table X.ctx (entryRuntime X.ctx cs frame).pushScope csPro (.normal rt1))
    (hrel1 : SRel X S1 d1 d2 rt1) (hrDef : rt1.lookupLocal? retB.name = some (uintTupleTy k).defaultValue)
    (htup : TupleStmtListOK X k (S1.dropC retB.name) msBody csBody)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    ∃ res, StmtEvals X.table X.ctx (entryRuntime X.ctx cs frame) cfn.body res ∧
      ∃ fr, finishFrame (beginTransaction world) (execStmtList X.oracle X.fields d2 msBody) = .ok fr ∧
        ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs X.ev0 fr (some (cfn.callBodyResult cs res)) := by
  obtain ⟨_, Lloc, hLloc, hlkO, hLocEv⟩ := stmtEvals_memoryLocalize_uintTuple (table := X.table) (ctx := X.ctx) hrDef
  have hLne : Lloc ≠ [] := by
    cases h1 : rt1.locals with
    | nil => exact absurd h1 hrel1.frames
    | cons f fs =>
      rw [h1] at hLloc; simp only [LocalEnv.assign?] at hLloc
      cases hf : Frame.assign? f retB.name _ with
      | some f' => rw [hf] at hLloc; cases hLloc; exact List.cons_ne_nil _ _
      | none =>
        rw [hf] at hLloc
        cases hfs : LocalEnv.assign? fs retB.name _ with
        | none => rw [hfs] at hLloc; cases hLloc
        | some fs' => rw [hfs] at hLloc; cases hLloc; exact List.cons_ne_nil _ _
  have hRel2 : SRel X (S1.dropC retB.name) d1 d2
      { (rt1.allocMemory (Value.tuple (List.replicate k (Value.word 0)))).1 with locals := Lloc } :=
    srel_change_one_local hrel1 rfl hLne (fun c hc => by simpa [Runtime.lookupLocal?] using hlkO c hc)
  have ht' := htup d1 d2 _ (SRel.pushScope hRel2)
  cases hx2 : execStmtList X.oracle X.fields d2 msBody with
  | revert | «return» _ _ | «continue» _ => rw [hx2] at ht'; exact False.elim ht'
  | revertWithData bytes =>
    rw [hx2] at ht'; obtain ⟨rt', err, hsc2, hrev⟩ := ht'
    refine ⟨.reverted rt'.popScope.popScope err, ?_, _, rfl, rfl, hrev, storageAgrees_begin hS, by rw [hev]; exact logsAgree_nil _ _ _⟩
    rw [hBody]; exact stmtEvals_block (sle_append_normal hsc1 (stmtListEvals_cons_normal hLocEv (stmtListEvals_singleton (stmtEvals_block hsc2))))
  | stop d' =>
    rw [hx2] at ht'; obtain ⟨hns, ws, hrw, hlen, hlt, rt', v, hsc2, htv, hsto, hlog⟩ := ht'
    refine ⟨.returned rt'.popScope.popScope [v], ?_, ⟨true, ws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hns, hrw],
      resultAgrees_uintTuple hret hty (TupleValAt.deref (rt := rt'.popScope.popScope) htv) hlen hlt hsto hlog⟩
    rw [hBody]; exact stmtEvals_block (sle_append_normal hsc1 (stmtListEvals_cons_normal hLocEv (stmtListEvals_singleton (stmtEvals_block hsc2))))

/-- Entry agreement (`DirectAgrees`) for a static `k`-word struct-returning view function. -/
theorem structView_agrees {X : DCtx} {S0 S1 : DScope} {k : Nat}
    {pro msPro msBody : List MStmt} {csPro csBody : List CStmt}
    {cfn : FunctionDef} {retB : BindingDecl}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {args : List Value} {frame : Frame}
    {d1 : DenoteState}
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) pro = .continue d1)
    (hR : SRel X S0 d1 d1 (entryRuntime X.ctx cs frame))
    (hAcc : cfn.acceptsValue X.ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hret : cfn.returns = [retB]) (hty : retB.ty = uintTupleTy k)
    (hBody : cfn.body = .block (csPro ++ [.memoryLocalize (uintTupleTy k) retB.name, .block csBody]))
    (hcsPro : StmtListOK X S0 S1 true false (.callee []) msPro csPro)
    (hNoModR : ∀ rt1, StmtListEvals X.table X.ctx (entryRuntime X.ctx cs frame).pushScope csPro (.normal rt1) →
      rt1.lookupLocal? retB.name = some (uintTupleTy k).defaultValue)
    (htup : TupleStmtListOK X k (S1.dropC retB.name) msBody csBody)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    DirectAgrees X.oracle X.fields X.errs X.evs (pro ++ (msPro ++ msBody)) X.P X.table cfn world
      bindings bc imm X.ctx cs args := by
  set rt0 := entryRuntime X.ctx cs frame
  obtain ⟨r1, hsc1, hro1⟩ := hcsPro d1 d1 rt0.pushScope (SRel.pushScope hR)
  suffices hT : DirectAgreesT X.oracle X.fields X.errs X.evs (pro ++ (msPro ++ msBody)) X.P X.table
      cfn world bindings bc imm X.ctx cs args from hT.direct
  have hFinal : ∃ res, StmtEvals X.table X.ctx rt0 cfn.body res ∧
      ∃ (fr : FrameResult), finishFrame (beginTransaction world)
          (execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) (pro ++ (msPro ++ msBody))) = .ok fr ∧
        ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs X.ev0 fr (some (cfn.callBodyResult cs res)) := by
    rw [execStmtList_append_continue _ hpro, Proofs.ControlFlow.execStmtList_append]
    cases hx1 : execStmtList X.oracle X.fields d1 msPro with
    | revert | «return» _ _ | stop _ => rw [hx1] at hro1; cases r1 <;> simp [OutRel] at hro1
    | revertWithData bytes =>
      rw [hx1] at hro1
      cases r1 with
      | normal _ | returned _ _ | broke _ | continued _ | selfdestructed _ => simp [OutRel] at hro1
      | reverted rt1 err =>
        simp only [OutRel] at hro1
        refine ⟨.reverted rt1.popScope err, ?_, _, rfl, rfl, hro1, storageAgrees_begin hS, by rw [hev]; exact logsAgree_nil _ _ _⟩
        rw [hBody]; exact stmtEvals_block (sle_append_abrupt (by simp) hsc1)
    | «continue» d2 =>
      rw [hx1] at hro1
      cases r1 with
      | reverted _ _ | returned _ _ | broke _ | continued _ | selfdestructed _ => simp [OutRel] at hro1
      | normal rt1 =>
        simp only [OutRel] at hro1; obtain ⟨_, hrel1, _⟩ := hro1; dsimp only
        exact structView_after_pro hret hty hBody hsc1 hrel1 (hNoModR rt1 hsc1) htup hS hev
  obtain ⟨res, hEv, fr, hfr, hAg⟩ := hFinal
  obtain ⟨n, hn⟩ := call_of_bodyEvals hAcc hFrame hEv
  exact ⟨fr, by rw [executeBody_eq]; exact hfr, n, fun m hm => ⟨_, hn m hm, by rw [← hev]; exact hAg⟩⟩

end VeritySolidCore.Direct.D15b