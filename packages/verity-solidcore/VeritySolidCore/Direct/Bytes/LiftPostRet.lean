import VeritySolidCore.Direct.Bytes.LiftPostBody
import VeritySolidCore.Direct.Bytes.InternalCallBytesA

/-!
# Lifting non-void post-modifier bodies (`LiftPostRet`)

Extends `LiftPostBody` to `restricted` entry points with arbitrary scalar/`fixedBytes` return
lists `tys : List SolType` (both named-return fall-through and explicit `returnValues` captured
by the modifier's `Stmt.captureReturn`):

* `midSRel_named`: builds the entry `SRel` at the mid point with `namedScope ls cfn.returns`.
* `postBody_agrees_named`: lifts a named-return (fall-through) post-modifier body to
  `ResultAgreesE X.P (cfn.returns.map (·.ty))`.
* `postBody_agrees_captureRet`: lifts a post-modifier body of the form
  `Stmt.captureReturn (cfn.returns.map (·.name)) (.block (pref ++ [.returnValues ces]))`
  (the lowering of every unnamed-return `restricted` function) to `ResultAgreesE`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-! ## Scope popping and mid-point `SRel` for named/unnamed returns -/

/-- A variable not named `_sol_hoist_0` or `_sol_hoist_1` keeps its lookup after popping the
    modifier's three scopes, when the post-modifier body preserves frame shape. -/
theorem lookup_popScope3_of_shape {c id1 : Nat} {fr0 : Frame} {rt' : Runtime} {x : String}
    (hSh : Shape [] (ozHoistLocals c id1 fr0) rt'.locals)
    (h0 : x ≠ "_sol_hoist_0") (h1 : x ≠ "_sol_hoist_1") :
    (rt'.popScope.popScope.popScope).lookupLocal? x = rt'.lookupLocal? x := by
  obtain ⟨hlen, hnone⟩ := hSh
  rcases rt' with ⟨st, L, mem, nm, nmb, rd⟩
  match L with
  | [f0, f1, f2, f3] =>
      have hn0 : Frame.lookup? f0 x = none :=
        hnone 0 x (fun _ => List.not_mem_nil)
          (by simp [frameLookup, ozHoistLocals, Frame.lookup?, Ne.symm h0, Ne.symm h1])
      have hn1 : Frame.lookup? f1 x = none :=
        hnone 1 x (by omega) (by simp [frameLookup, ozHoistLocals, Frame.lookup?])
      have hn2 : Frame.lookup? f2 x = none :=
        hnone 2 x (by omega) (by simp [frameLookup, ozHoistLocals, Frame.lookup?])
      simp [Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, hn0, hn1, hn2]
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp [ozHoistLocals] at hlen

theorem namedVals_popScope3 {c id1 : Nat} {fr0 : Frame} {rt' : Runtime}
    (hSh : Shape [] (ozHoistLocals c id1 fr0) rt'.locals) :
    ∀ {bs : List BindingDecl} {cws : List Nat},
      NamedVals rt' bs cws →
      (∀ b ∈ bs, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1") →
      NamedVals (rt'.popScope.popScope.popScope) bs cws
  | [], [], _, _ => trivial
  | b :: bs, v :: cws, ⟨hl, ht⟩, hnm =>
      ⟨(lookup_popScope3_of_shape hSh (hnm b (List.mem_cons_self ..)).1
          (hnm b (List.mem_cons_self ..)).2).trans hl,
        namedVals_popScope3 hSh ht (fun b' hb' => hnm b' (List.mem_cons_of_mem _ hb'))⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => False.elim h

/-- Mid-point `SRel` with `namedScope ls cfn.returns` (parameters + return defaults in `fr0`). -/
theorem midSRel_named {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ctx : Context} {table : FunctionTable} {evs : List EventDef}
    {ls : List LocalLink} {cfn : FunctionDef} {dM : DenoteState} {rM : Runtime} {fr0 : Frame}
    {id1 : Nat} {ut : Bool} (hM : MidOK ctx errs ls dM rM.state fr0)
    (hloc : rM.locals = ozHoistLocals ctx.sender id1 fr0)
    (hnames : ∀ l ∈ ls, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1")
    (hdef : ∀ b ∈ cfn.returns, Frame.lookup? fr0 b.name = some (namedVal b.ty 0) ∧
      b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hT : ut = true → ctx.blockEnv.timestamp = dM.world.blockTimestamp.val := by intro h; cases h)
    (sa : List Nat := []) (hSA : ∀ s ∈ sa, SmallArraySlot dM.world s := by intro _ h; cases h) :
    SRel (midCtx oracle fields errs P ctx table evs rM.state ut)
      { namedScope ls cfn.returns with smallArr := sa } dM dM rM := by
  have hBase := midSRel (oracle := oracle) (fields := fields) (P := P) (table := table)
    (evs := evs) (ut := ut) (cb := false) hM hloc hnames hT (fun h => by cases h) sa hSA
  refine { hBase with envs := ?_, fb := ?_ }
  · intro e he
    simp only [namedScope, List.mem_filterMap] at he
    obtain ⟨b, hb, hbe⟩ := he
    obtain ⟨hfr, h0, h1⟩ := hdef b hb
    cases hty : b.ty <;> simp [hty] at hbe
    all_goals
      rcases hbe with rfl
      simp only [Runtime.lookupLocal?, hloc, EnvW.val]
      exact lookup_hoistLocals h0 h1 (by simpa [namedVal, hty] using hfr)
  · intro x hx
    simp only [namedScope, List.mem_filterMap] at hx
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨hfr, h0, h1⟩ := hdef b hb
    cases hty : b.ty <;> simp [hty] at hbx
    rcases hbx with rfl
    simp only [Runtime.lookupLocal?, hloc]
    exact lookup_hoistLocals h0 h1 (by simpa [namedVal, hty] using hfr)

/-! ## Case 1: Named-return (fall-through) post-modifier body -/

theorem postBody_agrees_named {X : DCtx} {S0 S' : DScope} {ft : Bool} {tys : List SolType}
    {rets : List (Nat × Nat)} {ms : List MStmt} {es : List MExpr}
    {post : SolidCore.Solidity.Source.Stmt} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hok : StmtOK X S0 S' ft false (.entry rets) ms post) (hd : declsOf post = [])
    (hR : SRel X S0 dM dM rM) (hloc : rM.locals = ozHoistLocals c id1 fr0)
    (hend : EndN S' ft cfn es tys rets)
    (hretNm : ∀ b ∈ cfn.returns, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvals X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world)
        (execStmtList X.oracle X.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ho⟩ := hok dM dM rM hR
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_append]
  rw [hd] at ho
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    obtain ⟨hft, hR', hSh⟩ := ho
    obtain ⟨mws, cws, hws, hm, hn⟩ := namedLinks_sound hR' (hend.2 hft)
    have hSh' : Shape [] (ozHoistLocals c id1 fr0) rt'.locals := hloc ▸ hSh
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.returnValues es]) = _
      rw [execStmtList_singleton, exec_returnValues hws, wordNormalize_fit hend.1 hm]
      simp [finishFrame]
    · change ResultAgreesE X.P (cfn.returns.map (·.ty)) _
        (some (cfn.callBodyResult cs (.normal rt'.popScope.popScope.popScope)))
      rw [callBodyResult_named hend.1 hm (namedVals_popScope3 hSh' hn hretNm)]
      exact ⟨rfl, encodeValues_match hend.1 hm, hR'.storage⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, _⟩ := ho
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    change ResultAgreesE X.P (cfn.returns.map (·.ty)) _
      (some (cfn.callBodyResult cs (.returned rt'.popScope.popScope.popScope (cws.map Value.word))))
    rw [callBodyResult_ret hend.1 hm]
    exact ⟨rfl, encodeValues_match hend.1 hm, hsto⟩
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩
    rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho, storageAgrees_begin hS0⟩

/-! ## Case 2: Explicit `returnValues` inside `Stmt.captureReturn` -/

private theorem evalList_append (n : Nat) (table : FunctionTable) (ctx : Context) :
    ∀ (s1 s2 : List CStmt) (rt : Runtime),
      Stmt.evalList n table ctx rt (s1 ++ s2) =
        Stmt.evalList n table ctx rt s1 >>= fun r =>
          match r with | .normal rt1 => Stmt.evalList n table ctx rt1 s2 | r => pure r
  | [], _, _ => by simp [Stmt.evalList, solidcore_simps]
  | a :: rest, s2, rt => by
      simp only [List.cons_append, Stmt.evalList]
      change (Stmt.eval n table ctx rt a).bind _ = ((Stmt.eval n table ctx rt a).bind _).bind _
      rw [EvmCompiler.Simulation.Interaction.bind_assoc]
      congr 1; funext r
      cases r with
      | normal rt1 => exact evalList_append n table ctx rest s2 rt1
      | _ => rfl

private theorem stmtListEvals_append_normal {table : FunctionTable} {ctx : Context}
    {s1 s2 : List CStmt} {rt rt1 : Runtime} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 (.normal rt1))
    (h2 : StmtListEvals table ctx rt1 s2 r) :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨n1, hn1⟩ := h1.mono
  obtain ⟨n2, hn2⟩ := h2.mono
  refine ⟨max n1 n2, ?_⟩
  rw [evalList_append, hn1 _ (Nat.le_max_left _ _)]
  exact hn2 _ (Nat.le_max_right _ _)

private theorem stmtListEvals_append_abrupt {table : FunctionTable} {ctx : Context}
    {s1 s2 : List CStmt} {rt : Runtime} {r : Result}
    (h1 : StmtListEvals table ctx rt s1 r) (hnot : ∀ rt', r ≠ .normal rt') :
    StmtListEvals table ctx rt (s1 ++ s2) r := by
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  rw [evalList_append, hn]
  cases r with
  | normal rt' => exact absurd rfl (hnot rt')
  | _ => rfl

/-- Request-free `captureReturn` assigning non-empty returned values to non-empty names. -/
theorem stmtEvals_captureReturn_assign {table : FunctionTable} {ctx : Context}
    {rt r rt' : Runtime} {names : List String} {body : CStmt} {vs : List Value}
    (hb : StmtEvals table ctx rt body (.returned r vs))
    (hvs : vs ≠ []) (hns : names ≠ [])
    (ha : r.assignNamedValues? names vs = some rt') :
    StmtEvals table ctx rt (.captureReturn names body) (.normal rt') := by
  obtain ⟨n, hn⟩ := hb.mono
  refine ⟨n + 1, ?_⟩
  rw [Stmt.eval]
  simp only [hn n (Nat.le_refl _)]
  have hv : vs.isEmpty = false := by cases vs <;> simp_all
  have hn' : names.isEmpty = false := by cases names <;> simp_all
  simp only [hv, hn', Bool.or_false, Bool.false_eq_true, ↓reduceIte, ha, solidcore_simps]

/-- Popping the block frame from a `Shape` of `rt.pushScope.locals` yields `Shape [] rt.locals`. -/
theorem shape_popScope {D : List String} {rt rt1 : Runtime}
    (hSh : Shape D rt.pushScope.locals rt1.locals) :
    Shape [] rt.locals rt1.popScope.locals := by
  obtain ⟨hlen, hnone⟩ := hSh
  rcases rt1 with ⟨st, L, mem, nm, nmb, rd⟩
  cases L with
  | nil => simp [Runtime.pushScope] at hlen
  | cons f rest =>
      simp only [Runtime.popScope, Runtime.pushScope, List.length_cons,
        Nat.add_right_cancel_iff] at hlen ⊢
      exact ⟨hlen, fun i c _ hfl => hnone (i + 1) c (by omega) hfl⟩

private theorem frame_assign_ne {n x : String} {v : Value} (hx : x ≠ n) :
    ∀ {f f' : Frame}, Frame.assign? f n v = some f' → Frame.lookup? f' x = Frame.lookup? f x
  | [], _, h => by cases h
  | (a, w) :: rest, _, h => by
      simp only [Frame.assign?] at h
      split at h
      · rename_i he; cases h
        have hne : a ≠ x := by subst he; exact Ne.symm hx
        simp only [Frame.lookup?, hne, ↓reduceIte]
      · cases hr : Frame.assign? rest n v with
        | none => rw [hr] at h; cases h
        | some rest' =>
            rw [hr] at h; cases h
            simp only [Frame.lookup?]; split <;> [rfl; exact frame_assign_ne hx hr]

private theorem localEnv_assign_ne {n x : String} {v : Value} (hx : x ≠ n) :
    ∀ {L L' : LocalEnv}, LocalEnv.assign? L n v = some L' →
      LocalEnv.lookup? L' x = LocalEnv.lookup? L x
  | [], _, h => by cases h
  | f :: L, _, h => by
      simp only [LocalEnv.assign?] at h
      cases hf : Frame.assign? f n v with
      | some f' =>
          rw [hf] at h; cases h
          simp only [LocalEnv.lookup?, frame_assign_ne hx hf]
      | none =>
          rw [hf] at h
          cases hL : LocalEnv.assign? L n v with
          | none => rw [hL] at h; cases h
          | some L' =>
              rw [hL] at h; cases h
              simp only [LocalEnv.lookup?, localEnv_assign_ne hx hL]

private theorem assignLocal_word_lookup_other {rt rt1 : Runtime} {n x : String} {w : Nat}
    (ha : rt.assignLocal? n (Value.word w) = some rt1) (hx : x ≠ n) :
    rt1.lookupLocal? x = rt.lookupLocal? x := by
  unfold Runtime.assignLocal? at ha
  split at ha
  · simp [Value.isMemoryObject] at ha
  · split at ha
    · split at ha
      · rename_i L' hL; cases ha; exact localEnv_assign_ne hx hL
      · cases ha
    · cases ha
  · cases ha

private theorem assignNamed_lookup_other :
    ∀ {ns : List String} {ws : List Nat} {rt rt' : Runtime} {x : String},
      rt.assignNamedValues? ns (ws.map Value.word) = some rt' → x ∉ ns →
      rt'.lookupLocal? x = rt.lookupLocal? x
  | [], [], _, _, _, h, _ => by cases h; rfl
  | n :: ns, w :: ws, rt, rt', x, h, hx => by
      simp only [List.mem_cons, not_or] at hx
      simp only [List.map_cons, Runtime.assignNamedValues?] at h
      cases ha : rt.assignLocal? n (Value.word w) with
      | none => rw [ha] at h; cases h
      | some rt1 =>
          rw [ha] at h
          exact (assignNamed_lookup_other h hx.2).trans (assignLocal_word_lookup_other ha hx.1)
  | [], _ :: _, _, _, _, h, _ | _ :: _, [], _, _, _, h, _ => by cases h

/-- Assigning distinct word-typed return locals in `rt` produces `NamedVals` and preserves state
    and `Shape`. -/
theorem assignNamed_namedVals {L0 : LocalEnv} :
    ∀ {bs : List BindingDecl} {ws : List Nat} {rt : Runtime},
      (bs.map (·.name)).Nodup →
      (∀ b ∈ bs, isFixedBytesTy b.ty = false ∧ rt.lookupLocal? b.name = some (Value.word 0)) →
      (∀ w ∈ ws, w < 2 ^ 256) →
      bs.length = ws.length →
      Shape [] L0 rt.locals →
      ∃ rt', rt.assignNamedValues? (bs.map (·.name)) (ws.map Value.word) = some rt' ∧
        rt'.state = rt.state ∧ Shape [] L0 rt'.locals ∧ NamedVals rt' bs ws
  | [], [], rt, _, _, _, _, hSh => ⟨rt, rfl, rfl, hSh, trivial⟩
  | b :: bs, w :: ws, rt, hnd, hlk, hw, hlen, hSh => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      obtain ⟨hnf, hb0⟩ := hlk b (List.mem_cons_self ..)
      have hwlt := hw w (List.mem_cons_self ..)
      obtain ⟨L', hLa, hbx, hoth⟩ := localEnv_assign (v := Value.word w) hb0
      have hassign : rt.assignLocal? b.name (Value.word w) = some { rt with locals := L' } := by
        simp [Runtime.assignLocal?, hb0, Value.coerceLike?, hLa]
      have hSh1 : Shape [] L0 L' :=
        ⟨(Shape.assign (D := []) hLa).1.trans hSh.1,
          fun i c h0 hf => (Shape.assign (D := []) hLa).2 i c h0 (hSh.2 i c h0 hf)⟩
      have hlk' : ∀ b' ∈ bs, isFixedBytesTy b'.ty = false ∧
          ({ rt with locals := L' } : Runtime).lookupLocal? b'.name = some (Value.word 0) := by
        intro b' hb'
        have hne : b'.name ≠ b.name := fun he => hnd.1 (List.mem_map.mpr ⟨b', hb', he⟩)
        exact ⟨(hlk b' (List.mem_cons_of_mem _ hb')).1,
          by simpa [Runtime.lookupLocal?, hoth b'.name hne] using (hlk b' (List.mem_cons_of_mem _ hb')).2⟩
      obtain ⟨rt', hrt', hst', hSh', hnv⟩ := assignNamed_namedVals hnd.2 hlk'
        (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw')) (by simpa using hlen) hSh1
      have hbn : rt'.lookupLocal? b.name = some (namedVal b.ty w) := by
        rw [namedVal_word hnf]
        exact (assignNamed_lookup_other hrt' hnd.1).trans (by simpa [Runtime.lookupLocal?] using hbx)
      exact ⟨rt', by simp [Runtime.assignNamedValues?, hassign, hrt'], hst', hSh', hbn, hnv⟩
  | [], _ :: _, _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _ => by cases h

private theorem wordsFit_len : ∀ {bs ws : List Nat}, WordsFit bs ws → bs.length = ws.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (wordsFit_len h)
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem wordsFit_lt256 :
    ∀ {bs ws : List Nat}, WordsFit bs ws → (∀ b ∈ bs, b ≤ 256) → ∀ w ∈ ws, w < 2 ^ 256
  | [], [], _, _, _, h => by cases h
  | b :: bs, w :: ws, ⟨hw, hf⟩, hle, w', hw' => by
      rcases List.mem_cons.mp hw' with rfl | hw'
      · exact pow_mono_lt hw (hle b (List.mem_cons_self ..))
      · exact wordsFit_lt256 hf (fun b' hb' => hle b' (List.mem_cons_of_mem _ hb')) w' hw'
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => False.elim h

private theorem lookup_popScope_of_shape {D : List String} {rt rt1 : Runtime} {x : String}
    (hSh : Shape D rt.pushScope.locals rt1.locals) (hx : x ∉ D) :
    rt1.popScope.lookupLocal? x = rt1.lookupLocal? x := by
  obtain ⟨hlen, hnone⟩ := hSh
  rcases rt1 with ⟨st, L, mem, nm, nmb, rd⟩
  cases L with
  | nil => simp [Runtime.pushScope] at hlen
  | cons f rest =>
      have hf : Frame.lookup? f x = none :=
        hnone 0 x (fun _ => hx) (by simp [frameLookup, Runtime.pushScope, Frame.lookup?])
      simp [Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, hf]

/-- Lift `Stmt.captureReturn (cfn.returns.map (·.name)) (.block (pref ++ [.returnValues ces]))`
    to `ResultAgreesE` for arbitrary word-typed return lists. -/
theorem postBody_agrees_captureRet {X : DCtx} {S0 S1 : DScope} {tys : List SolType}
    {bs : List Nat} {ms1 pre : List MStmt} {es : List MExpr} {pref : List CStmt}
    {ces : List CExpr} {cfn : FunctionDef} {cs : State} {world : Verity.ContractState}
    {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hpref : StmtListOK X S0 S1 true false (.callee []) ms1 pref)
    (hexpr : ExprsOK X S1 pre es ces bs) (hR : SRel X S0 dM dM rM)
    (hloc : rM.locals = ozHoistLocals c id1 fr0) (hRets : RetsOK cfn tys (bs.map (·, 0)))
    (hnn : cfn.returns ≠ []) (hnd : (cfn.returns.map (·.name)).Nodup)
    (hretW : ∀ b ∈ cfn.returns, isFixedBytesTy b.ty = false ∧ (b.name, .lit 0) ∈ S1.envs ∧
      b.name ∉ declsOfList pref ∧ b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hb256 : ∀ b ∈ bs, b ≤ 256) (hvar : ∀ ce ∈ ces, ∀ x, ce = .var x → S1.holdsWord x = true)
    (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvals X.table X.ctx rM
        (.captureReturn (cfn.returns.map (·.name)) (.block (pref ++ [.returnValues ces]))) r ∧
      ∃ fr, finishFrame (beginTransaction world)
        (execStmtList X.oracle X.fields dM (ms1 ++ (pre ++ [.returnValues es]))) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r1, hr1, ho1⟩ := hpref dM dM rM.pushScope hR.pushScope
  rw [execStmtList_append]
  generalize hx1 : execStmtList X.oracle X.fields dM ms1 = o1 at ho1
  cases o1 <;> cases r1 <;> simp only [OutRel] at ho1
  case «continue».normal d1 rt1 =>
    obtain ⟨_, hR1, hSh1⟩ := ho1
    obtain ⟨d2, hx2, hR2, ws, hl, hfit, hces⟩ := hexpr dM d1 rt1 hR1
    have hblk := stmtEvals_block (stmtListEvals_append_normal hr1
      (stmtListEvals_singleton (stmtEvals_returnValues (table := X.table) (retList_of_forall2 hR2 hvar hces))))
    have hlen : cfn.returns.length = ws.length := by
      have h1 := congrArg List.length hRets.2.1; have h2 := congrArg List.length hRets.2.2
      simp only [List.length_map] at h1 h2; rw [h1, ← h2]; exact wordsFit_len hfit
    obtain ⟨rt2, hassign, hst2, hSh2, hnv⟩ := assignNamed_namedVals hnd
      (fun b hb => let ⟨hnf, henv, hndp, _, _⟩ := hretW b hb
        ⟨hnf, (lookup_popScope_of_shape hSh1 hndp).trans (hR1.envs _ henv)⟩)
      (wordsFit_lt256 hfit hb256) hlen (hloc ▸ shape_popScope hSh1)
    have hcap := stmtEvals_captureReturn_assign hblk (by cases ws <;> simp_all) (by cases h : cfn.returns <;> simp_all) hassign
    have hm := wordsMatch_of_fit hfit
    refine ⟨.normal rt2, hcap, ⟨true, ws.flatMap wordBytes, d2.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d1 (pre ++ [.returnValues es])) = _
      rw [execStmtList_append_continue _ hx2, execStmtList_singleton, exec_returnValues hl, map_wordNormalize_of_fit hfit hb256]; simp [finishFrame]
    · change ResultAgreesE X.P (cfn.returns.map (·.ty)) _ (some (cfn.callBodyResult cs (.normal rt2.popScope.popScope.popScope)))
      rw [callBodyResult_named hRets hm (namedVals_popScope3 hSh2 hnv (fun b hb => ⟨(hretW b hb).2.2.2.1, (hretW b hb).2.2.2.2⟩))]
      exact ⟨rfl, encodeValues_match hRets hm, by simpa [Runtime.popScope, hst2] using hR2.storage⟩
  case «continue».returned => exact absurd ho1.1 Bool.false_ne_true
  case revertWithData.reverted bytes rt1 rd =>
    refine ⟨_, stmtEvals_captureReturn (stmtEvals_block (stmtListEvals_append_abrupt hr1 (s2 := [.returnValues ces]) nofun)) nofun, _, rfl, ?_⟩
    simp only [Result.mapRuntime]; rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho1, storageAgrees_begin hS0⟩

/-! ## Pre-slice named-return initialisers (`letVar r 0`) -/

/-- The model statements `letVar r (literal 0)` before the modifier slice for named returns. -/
def preRetStmts (rs : List String) : List MStmt :=
  rs.map fun r => .letVar r (.literal 0)

theorem exec_preRets {oracle : DenoteOracle} {fields : List Field} :
    ∀ (rs : List String) (d : DenoteState),
      ∃ bs', execStmtList oracle fields d (preRetStmts rs) = .continue { d with bindings := bs' } ∧
        (∀ r ∈ rs, lookupValue bs' r = 0) ∧
        (∀ x, x ∉ rs → lookupValue bs' x = lookupValue d.bindings x)
  | [], d => ⟨d.bindings, execStmtList_nil _ _ _, (fun _ h => by cases h), (fun _ _ => rfl)⟩
  | r :: rs, d => by
      obtain ⟨bs', hx, hin, hout⟩ := exec_preRets rs { d with bindings := bindValue d.bindings r 0 }
      refine ⟨bs', ?_, ?_, ?_⟩
      · simp only [preRetStmts, List.map_cons]
        rw [execStmtList_cons, exec_letVar (eval_literal _),
          wordNormalize_eq_of_lt (by omega : 0 < 2 ^ 256)]
        exact hx
      · intro x hx'
        rcases List.mem_cons.mp hx' with rfl | hx'
        · by_cases hrm : x ∈ rs
          · exact hin x hrm
          · rw [hout x hrm]; exact lookupValue_bindValue_eq d.bindings x 0
        · exact hin x hx'
      · intro x hx'
        simp only [List.mem_cons, not_or] at hx'
        rw [hout x hx'.2, lookupValue_bindValue_ne d.bindings 0 hx'.1]

end VeritySolidCore.Direct.Bytes
