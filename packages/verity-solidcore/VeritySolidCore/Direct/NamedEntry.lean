import VeritySolidCore.Direct.CertFn
import VeritySolidCore.Direct.CaptureRules

/-!
# Entry functions with named returns

A function `f() returns (T r)` whose body assigns `r` and falls through: SolidCore binds `r` to
its default in the entry frame, runs the body to a normal end, and collects `r` from the frame
(`FunctionDef.callBodyResult`); the imported model ends with `return r` (`returnValues`). A
modifier around such a body lowers to `captureReturn [r] (block [return e])`: SolidCore catches
the return, assigns `r` and falls through; the model has no statement for it.

* `stmtOK_captureLit`: `captureReturn [r] (block [return k])` for a literal word `k`, against an
  empty model slice; afterwards `r` holds the constant `k`.
* `NamedLinks`: at the normal end the scope links every named return to the model expression
  the model returns (a linked binding, or a literal held by the return local).
* `directAgreesT_of_entryN`: the entry theorem for such a body; `chkFnN` / `directCert_soundTN`
  its checker and soundness. The initial scope holds every named return as the constant `0`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Bridge

variable {X : DCtx} {S : DScope}

/-! ## Named returns at the normal end -/

/-- The SolidCore value held by a named return of type `ty` for payload word `v`. -/
def namedVal (ty : Ty) (v : Nat) : Value :=
  match ty with
  | .fixedBytes n => Value.fixedBytes n v
  | _ => Value.word v

/-- The return locals hold the values for payload words `cws`. -/
def NamedVals (rt : Runtime) : List BindingDecl → List Nat → Prop
  | [], [] => True
  | b :: bs, v :: vs => rt.lookupLocal? b.name = some (namedVal b.ty v) ∧ NamedVals rt bs vs
  | _, _ => False

def isFixedBytesTy : Ty → Bool
  | .fixedBytes _ => true
  | _ => false

/-- One named return against the model's returned expression: a link of width at most `rb`
    (for word types), a word literal in `S.envs`, or a `bytesN` literal in `S.fb`. -/
def namedOneB0 (S : DScope) (b : BindingDecl) (e : MExpr) (rs : Nat × Nat) : Bool :=
  match MV.lvar? e with
  | some m =>
      decide (rs.2 = 0) && !isFixedBytesTy b.ty &&
        S.locals.any fun l => l.m == m && l.c == b.name && !l.fb32 && decide (l.bits ≤ rs.1)
  | none => match MV.lit? e with
    | some k =>
        match b.ty with
        | .fixedBytes n =>
            decide (rs.1 + rs.2 ≤ 256) &&
              S.fb.any fun x => x.1 == b.name && x.2.1 == n &&
                decide (x.2.2 < 2 ^ rs.1) && decide (k = x.2.2 * 2 ^ rs.2)
        | _ =>
            decide (rs.2 = 0) && S.envs.contains (b.name, .lit k) &&
              decide (k < 2 ^ rs.1) && decide (rs.1 ≤ 256)
    | none => false

/-- `namedOneB0`, or the model's cleanup mask `e & (2^n - 1)` of such an expression, `rb ≤ n`
    (the importer re-masks a returned `address`). -/
def namedOneB (S : DScope) (b : BindingDecl) : MExpr → Nat × Nat → Bool
  | .bitAnd e (.literal k), (rb, 0) =>
      decide (k + 1 = 2 ^ Nat.log2 (k + 1)) && decide (rb ≤ Nat.log2 (k + 1)) &&
        decide (Nat.log2 (k + 1) ≤ 256) && namedOneB0 S b e (rb, 0)
  | e, rs => namedOneB0 S b e rs

def namedLinksB (S : DScope) : List BindingDecl → List MExpr → List (Nat × Nat) → Bool
  | [], [], [] => true
  | b :: bs, e :: es, rs :: rss => namedOneB S b e rs && namedLinksB S bs es rss
  | _, _, _ => false

theorem namedVal_word {ty : Ty} (h : isFixedBytesTy ty = false) (v : Nat) :
    namedVal ty v = Value.word v := by
  cases ty <;> simp_all [isFixedBytesTy, namedVal]

theorem namedOne0_sound {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt)
    {b : BindingDecl} {e : MExpr} {rb sh : Nat} (h : namedOneB0 S b e (rb, sh) = true) :
    ∃ w v, evalExpr X.oracle X.fields d e = some w ∧ v < 2 ^ rb ∧ w = v * 2 ^ sh ∧
      rt.lookupLocal? b.name = some (namedVal b.ty v) := by
  unfold namedOneB0 at h
  cases hm : MV.lvar? e with
  | some m =>
      rw [hm] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨rfl, hnf⟩, hl⟩ := h
      obtain ⟨l, hl', hc⟩ := List.any_eq_true.mp hl
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨rfl, hcn⟩, hfb⟩, hb⟩ := hc
      obtain ⟨h1, h2⟩ := hR.locals l hl'
      simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at h1
      refine ⟨_, _, by rw [MV.lvar?_eq hm, eval_localVar],
        Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) hb), by simp, ?_⟩
      rw [namedVal_word hnf, ← hcn]; exact h1
  | none =>
      rw [hm] at h
      cases hk : MV.lit? e with
      | none => rw [hk] at h; cases h
      | some k =>
          rw [hk] at h
          cases hty : b.ty with
          | fixedBytes n =>
              rw [hty] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨hbs, hx⟩ := h
              obtain ⟨⟨xn, n', v⟩, hxm, hc⟩ := List.any_eq_true.mp hx
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨rfl, rfl⟩, hvb⟩, rfl⟩ := hc
              have hk256 : v * 2 ^ sh < 2 ^ 256 := by
                have h1 : v * 2 ^ sh < 2 ^ rb * 2 ^ sh :=
                  Nat.mul_lt_mul_of_pos_right hvb (Nat.two_pow_pos _)
                rw [← Nat.pow_add] at h1
                exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hbs)
              refine ⟨v * 2 ^ sh, v, ?_, hvb, rfl, ?_⟩
              · rw [MV.lit?_eq hk, eval_literal, wordNormalize_eq_of_lt hk256]
              · simpa [namedVal, hty] using hR.fb _ hxm
          | _ =>
              rw [hty] at h
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
              obtain ⟨⟨⟨rfl, he⟩, hkr⟩, hr⟩ := h
              refine ⟨k, k, ?_, hkr, by simp, ?_⟩
              · rw [MV.lit?_eq hk, eval_literal, wordNormalize_eq_of_lt
                  (Nat.lt_of_lt_of_le hkr (Nat.pow_le_pow_right (by decide) hr))]
              · simpa [namedVal, hty, EnvW.val] using hR.envs _ he

theorem namedOne_sound {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt)
    {b : BindingDecl} {e : MExpr} {rs : Nat × Nat} (h : namedOneB S b e rs = true) :
    ∃ w v, evalExpr X.oracle X.fields d e = some w ∧ v < 2 ^ rs.1 ∧ w = v * 2 ^ rs.2 ∧
      rt.lookupLocal? b.name = some (namedVal b.ty v) := by
  unfold namedOneB at h
  split at h
  · rename_i e k rb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hk, hr⟩, hn⟩, h0⟩ := h
    obtain ⟨w, v, hw, hvr, hweq, hl⟩ := namedOne0_sound hR h0
    simp only [Nat.pow_zero, Nat.mul_one] at hweq
    rw [hweq] at hw
    have hk' : k = 2 ^ Nat.log2 (k + 1) - 1 := by omega
    have hpn := Nat.pow_le_pow_right (show 0 < 2 by decide) hn
    have hk256 : k < 2 ^ 256 := by omega
    have hwn : v < 2 ^ Nat.log2 (k + 1) :=
      Nat.lt_of_lt_of_le hvr (Nat.pow_le_pow_right (by decide) hr)
    refine ⟨v, v, ?_, hvr, by simp, hl⟩
    rw [eval_bitAnd hw (eval_literal _), wordNormalize_eq_of_lt hk256,
      uint256_and_val (by omega) hk256, hk', Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hwn]
  · exact namedOne0_sound hR h

theorem namedLinks_sound {d0 d : DenoteState} {rt : Runtime} (hR : SRel X S d0 d rt) :
    ∀ {bs : List BindingDecl} {es : List MExpr} {rss : List (Nat × Nat)},
      namedLinksB S bs es rss = true →
      ∃ mws cws, evalExprList X.oracle X.fields d es = some mws ∧
        WordsMatch rss mws cws ∧ NamedVals rt bs cws
  | [], [], [], _ => ⟨[], [], denoteEvalExprList_nil _ _ _, trivial, trivial⟩
  | b :: bs, e :: es, (rb, sh) :: rss, h => by
      simp only [namedLinksB, Bool.and_eq_true] at h
      obtain ⟨w, v, hw, hvr, hweq, hl⟩ := namedOne_sound hR h.1
      obtain ⟨mws, cws, hws, hm, hn⟩ := namedLinks_sound hR h.2
      exact ⟨w :: mws, v :: cws, by rw [denoteEvalExprList_cons, hw, hws],
        ⟨hvr, hweq, hm⟩, hl, hn⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h => by simp [namedLinksB] at h
  | _ :: _, _ :: _, [], h => by simp [namedLinksB] at h

theorem derefDeep_fixedBytes (rt : Runtime) (n v : Nat) :
    rt.derefMemoryValueDeep (Value.fixedBytes n v) = Except.ok (Value.fixedBytes n v) := by
  simp [Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel]

/-- SolidCore collects the named returns at a normal end. -/
theorem collect_named {rt : Runtime} :
    ∀ {bs : List BindingDecl} {tys : List SolType} {mws cws : List Nat},
      bs.map (·.ty) = tys.map retCTy → (∀ ty ∈ tys, isRetTy ty = true) →
      WordsMatch (tys.map retSpec) mws cws → NamedVals rt bs cws →
      ∃ rvs, collectReturnBindings.collect rt bs = .ok rvs ∧
        rvs.map Value.untagFixedBytes = cws.map Value.word
  | [], [], [], [], _, _, _, _ => ⟨[], rfl, rfl⟩
  | b :: bs, ty :: tys, w :: mws, v :: cws, hb, hw, ⟨h1, _, h2⟩, ⟨hl, hn⟩ => by
      simp only [List.map_cons, List.cons.injEq] at hb
      have hwty := hw ty (by simp)
      obtain ⟨rvs, ih, ihu⟩ := collect_named hb.2 (fun t ht => hw t (by simp [ht])) h2 hn
      rcases isRetTy_cases hwty with ⟨n, rfl, hn1, hn2⟩ | ⟨hwt, hct, hsp⟩
      · simp only [retCTy] at hb
        simp only at h1
        have hv256 : v < 2 ^ 256 :=
          Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
        have hco : (Ty.fixedBytes n).coerceValue? (Value.fixedBytes n v) =
            some (Value.fixedBytes n v) := by
          simp [Ty.coerceValue?, normWord_of_lt hv256]
        refine ⟨Value.fixedBytes n v :: rvs, ?_, by simp [Value.untagFixedBytes, ihu]⟩
        simp [collectReturnBindings.collect, hl, hb.1, namedVal, derefDeep_fixedBytes, hco, ih,
          bind, Except.bind]
      · change v < 2 ^ (retSpec ty).1 at h1
        rw [hsp] at h1; rw [hct] at hb
        have hlt : v < 2 ^ 256 := Nat.lt_of_lt_of_le h1
          (Nat.pow_le_pow_right (by decide) (wordBits_le hwt))
        have hc := coerceValue_cTyD hwt (inRange_of_lt hwt (w := ⟨v, hlt⟩) h1)
        have hnf : isFixedBytesTy (cTyD ty) = false := by
          cases ty <;> simp_all [isWordTy, cTyD, cTy?, isFixedBytesTy]
        refine ⟨Value.word v :: rvs, ?_, by simp [Value.untagFixedBytes, ihu]⟩
        simp [collectReturnBindings.collect, hl, hb.1, namedVal_word hnf, derefDeep_word,
          hc, ih, bind, Except.bind]
  | [], _ :: _, _, _, hb, _, _, _ | _ :: _, [], _, _, hb, _, _, _ => by simp at hb
  | _, _ :: _, [], _, _, _, h, _ | _, _ :: _, _ :: _, [], _, _, h, _ => by simp [WordsMatch] at h
  | _, [], _ :: _, _, _, _, h, _ | _, [], [], _ :: _, _, _, h, _ => by simp [WordsMatch] at h

theorem callBodyResult_named {cfn : FunctionDef} {cs : State} {rt' : Runtime}
    {tys : List SolType} {rets : List (Nat × Nat)} {mws cws : List Nat}
    (hR : RetsOK cfn tys rets) (hm : WordsMatch rets mws cws) (hn : NamedVals rt' cfn.returns cws) :
    cfn.callBodyResult cs (.normal rt') = .returned rt'.state (cws.map Value.word) := by
  rw [hR.2.2] at hm
  obtain ⟨rvs, hc, hu⟩ := collect_named (rt := rt') hR.2.1 hR.1 hm hn
  simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, collectReturnBindings, hc, hu]

/-! ## The entry theorem -/

/-- How a body with named returns ends: the model's tail returns `es`, and at a normal end the
    scope links the named returns to them. -/
def EndN (S' : DScope) (ft : Bool) (cfn : FunctionDef) (es : List MExpr) (tys : List SolType)
    (rets : List (Nat × Nat)) : Prop :=
  RetsOK cfn tys rets ∧ (ft = true → namedLinksB S' cfn.returns es rets = true)

theorem wordNormalize_match : ∀ {tys : List SolType} {mws cws : List Nat},
    (∀ ty ∈ tys, isRetTy ty = true) → WordsMatch (tys.map retSpec) mws cws →
      mws.map wordNormalize = mws
  | [], [], [], _, _ => rfl
  | ty :: tys, w :: mws, v :: cws, hw, ⟨h1, hweq, h2⟩ => by
      have hwty := hw ty (by simp)
      have hle := retSpec_le hwty
      have hlt : w < 2 ^ 256 := by
        rw [hweq]
        have hmul : v * 2 ^ (retSpec ty).2 < 2 ^ (retSpec ty).1 * 2 ^ (retSpec ty).2 :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        rw [← Nat.pow_add] at hmul
        exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hle)
      rw [List.map_cons, wordNormalize_eq_of_lt hlt,
        wordNormalize_match (fun t ht => hw t (by simp [ht])) h2]
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h |
    _ :: _, _ :: _, [], _, h => by simp [WordsMatch] at h

theorem wordNormalize_fit {cfn : FunctionDef} {tys : List SolType} {rets : List (Nat × Nat)}
    {mws cws : List Nat} (hR : RetsOK cfn tys rets) (hm : WordsMatch rets mws cws) :
    mws.map wordNormalize = mws := by
  rw [hR.2.2] at hm
  exact wordNormalize_match hR.1 hm

theorem final_of_outN {S' : DScope} {d0 : DenoteState} {D : List String} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {rt : Runtime} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {o : StmtOutcome} {r : Result} {es : List MExpr}
    (ho : OutRel X S' d0 D ft false (.entry rets) rt o r) (hend : EndN S' ft cfn es tys rets)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    ∃ fr, finishFrame (beginTransaction world) (match o with
        | .continue next => execStmtList X.oracle X.fields next [.returnValues es]
        | .stop next => .stop next
        | .return value next => .return value next
        | .revert => .revert
        | .revertWithData data => .revertWithData data) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs X.ev0 fr
        (some (cfn.callBodyResult cs r)) := by
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    obtain ⟨hft, hR', _⟩ := ho
    obtain ⟨mws, cws, hws, hm, hn⟩ := namedLinks_sound hR' (hend.2 hft)
    have henc := encodeValues_match hend.1 hm
    have hnorm := wordNormalize_fit hend.1 hm
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.returnValues es]) = _
      rw [execStmtList_singleton, exec_returnValues hws, hnorm]
      simp [finishFrame]
    · rw [callBodyResult_named hend.1 hm hn]
      exact ⟨rfl, henc, hR'.storage, hR'.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    have henc := encodeValues_match hend.1 hm
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    rw [callBodyResult_ret hend.1 hm]
    exact ⟨rfl, henc, hsto, hlog⟩
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, rfl, rfl, ho, storageAgrees_begin hS, by rw [hev]; exact logsAgree_nil _ _ _⟩

/-- **Entry with named returns**, request-free form. -/
theorem directAgreesT_of_entryN {S0 S' : DScope} {ft : Bool} {tys : List SolType}
    {rets : List (Nat × Nat)} {pro ms : List MStmt} {es : List MExpr} {cfn : FunctionDef}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {args : List Value} {frame : Frame}
    {d1 : DenoteState}
    (hpro : execStmtList X.oracle X.fields (initState X.errs world bindings bc imm) pro =
      .continue d1)
    (hR : SRel X S0 d1 d1 (entryRuntime X.ctx cs frame))
    (hAcc : cfn.acceptsValue X.ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hbody : StmtOK X S0 S' ft false (.entry rets) ms cfn.body) (hend : EndN S' ft cfn es tys rets)
    (hS : StorageAgrees world cs) (hev : X.ev0 = cs.events) :
    DirectAgreesT X.oracle X.fields X.errs X.evs (pro ++ (ms ++ [.returnValues es])) X.P X.table
      cfn world bindings bc imm X.ctx cs args := by
  obtain ⟨r, hr, ho⟩ := hbody d1 d1 _ hR
  obtain ⟨n, hn⟩ := call_of_bodyEvals hAcc hFrame hr
  obtain ⟨fr, hfr, hres⟩ := final_of_outN ho hend hS hev
  refine ⟨fr, ?_, n, fun m hm => ⟨_, hn m hm, by rw [← hev]; exact hres⟩⟩
  rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append]
  exact hfr

/-! ## Checker and soundness -/

/-- The initial scope of a body with named returns: the parameters, word returns holding `0`,
    and `bytesN` returns holding `fixedBytes n 0`. -/
def namedScope (ls : List LocalLink) (bs : List BindingDecl) (fmp : Option Nat := none) : DScope :=
  { locals := ls,
    envs := bs.filterMap fun b => match b.ty with | .fixedBytes _ => none | _ => some (b.name, .lit 0),
    fb := bs.filterMap fun b => match b.ty with | .fixedBytes n => some (b.name, n, 0) | _ => none,
    fmp := fmp }

/-- Check a function whose model body ends with `return es` and whose SolidCore body may fall
    through, collecting the named returns. -/
def chkFnN (st : DStatic) (c : DFnCert) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
    match rest.getLast? >>= MSV.returnValues? with
    | none => false
    | some es =>
      match chkStmt { st with checked := true } c.assume
          (namedScope c.params cfn.returns (if c.guards.isSome && c.fmp then some 128 else none))
          (.entry (c.rets.map retSpec)) c.body rest.dropLast cfn.body with
      | none => false
      | some o => !o.rv && (!o.ft || namedLinksB o.S cfn.returns es (c.rets.map retSpec)) &&
          retsOKB cfn.returns c.rets && paramsOKB c.params cfn.params &&
          decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
          cfn.returns.all (fun b => !b.isStorageRef) && !cfn.payable &&
          guardsOKB c.guards c.params

theorem lookup_append_of_not_mem {n : String} :
    ∀ {L : Frame} (rest : Frame), n ∉ L.map Prod.fst → Frame.lookup? (L ++ rest) n =
      Frame.lookup? rest n
  | [], _, _ => rfl
  | (a, v) :: L, rest, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [List.cons_append, Frame.lookup?, Ne.symm h.1, ↓reduceIte]
      exact lookup_append_of_not_mem rest h.2

theorem bindFrame_keys {n : String} {ps : List BindingDecl} {ws : List Nat}
    (h : n ∉ ps.map (·.name)) : n ∉ (bindFrame ps ws).map Prod.fst := by
  intro hm
  simp only [bindFrame, List.map_map, List.mem_map] at hm
  obtain ⟨q, hq, rfl⟩ := hm
  exact h (List.mem_map_of_mem (List.of_mem_zip hq).1)

theorem retCTy_defaultValue {ty : SolType} (h : isRetTy ty = true) :
    (retCTy ty).defaultValue = namedVal (retCTy ty) 0 := by
  cases ty <;> simp_all [isRetTy, isWordTy, retCTy, cTyD, cTy?, namedVal, Ty.defaultValue]

/-- The named returns hold their default values in the entry frame. -/
theorem lookup_default {cfn : FunctionDef} {tys : List SolType} {ws : List Nat}
    (hR : RetsOK cfn tys (tys.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hsr : cfn.returns.all (fun b => !b.isStorageRef) = true) {b : BindingDecl}
    (hb : b ∈ cfn.returns) :
    Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) b.name =
      some (namedVal b.ty 0) := by
  have hnp : b.name ∉ cfn.params.map (·.name) := fun hp =>
    List.disjoint_of_nodup_append hnd hp (List.mem_map_of_mem hb)
  rw [lookup_append_of_not_mem _ (bindFrame_keys hnp)]
  have hdef : cfn.returnDefaultBindings = cfn.returns.map fun b => (b.name, b.ty.defaultValue) := by
    simp only [FunctionDef.returnDefaultBindings]
    apply List.map_congr_left
    intro b' hb'
    have := List.all_eq_true.mp hsr b' hb'
    simp_all [BindingDecl.defaultBinding]
  have hl := frame_lookup_map (key := fun b : BindingDecl => b.name)
    (v := fun b => b.ty.defaultValue) [] (List.nodup_append.mp hnd).2.1 hb
  rw [hdef, ← List.append_nil (List.map _ _), hl]
  obtain ⟨ty, hty, hbt⟩ : ∃ ty ∈ tys, b.ty = retCTy ty := by
    have : b.ty ∈ cfn.returns.map (·.ty) := List.mem_map_of_mem hb
    rw [hR.2.1] at this
    obtain ⟨ty, hty, he⟩ := List.mem_map.mp this
    exact ⟨ty, hty, he.symm⟩
  rw [hbt, retCTy_defaultValue (hR.1 ty hty)]

theorem sRel_namedScope {d0 d : DenoteState} {rt : Runtime} {ls : List LocalLink}
    {bs : List BindingDecl} {fmp : Option Nat} (hR : SRel X { locals := ls, fmp := fmp } d0 d rt)
    (hb : ∀ b ∈ bs, rt.lookupLocal? b.name = some (namedVal b.ty 0)) :
    SRel X (namedScope ls bs fmp) d0 d rt := by
  refine ⟨hR.storage, hR.locals, hR.ptrs, hR.consts, fun e he => ?_, hR.env, hR.ctxEnv,
    hR.errors, hR.frames, hR.refs, fun x hx => ?_, hR.imm, hR.logs, hR.fmp,
    hR.cleanBool, hR.smallArr⟩
  · obtain ⟨b, hb', hbm⟩ := List.mem_filterMap.mp he
    cases hty : b.ty <;> simp only [hty] at hbm <;> try cases hbm
    all_goals simpa [EnvW.val, namedVal, hty] using hb b hb'
  · obtain ⟨b, hb', hbm⟩ := List.mem_filterMap.mp hx
    cases hty : b.ty <;> simp only [hty] at hbm <;> try cases hbm
    simpa [namedVal, hty] using hb b hb'

/-- **Soundness of the named-return checker**, request-free form (the hypotheses of
    `directCert_soundT`). -/
theorem directCert_soundTN {st : DStatic} {c : DFnCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFnN st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h) :
    DirectAgreesT oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx cs (ws.map Value.word) := by
  let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, c.assume.cleanBoolSlots⟩
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, rfl, hAK⟩
  unfold chkFnN at hc; split at hc; · cases hc
  rename_i rest hp; split at hc; · cases hc
  rename_i es hes; split at hc; · cases hc
  rename_i o ho; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hrv, hnl⟩, hret⟩, hpar⟩, hnd⟩, hsr⟩, hpay⟩, hgd⟩ := hc
  obtain ⟨last, hlast, hl⟩ := Option.bind_eq_some_iff.mp hes
  obtain ⟨d1, hpro, hw, hb, herr, hsnd, hthis, himm, hev, hts, hfmp⟩ :=
    prologue_exec (oracle := oracle) (fields := st.fields) (errs := st.errs) (bindings := bindings)
      (bc := bc) (imm := imm) (g := c.guards) (fmp := c.fmp) (fun gs h => guardsPass_of (h ▸ hgd) hArgs hCd)
  have hnd' : (cfn.params.map (·.name)).Nodup := (List.nodup_append.mp hnd).1
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by
    simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs]
  have hR0 := initial_sRel (X := X) (ls := c.params) (sa := [])
    (fmp := if c.guards.isSome && c.fmp then some 128 else none) hw hS herr
    (fun l hl => by rw [hb]; exact lookup_bindFrame (rest := cfn.returnDefaultBindings) hpar hArgs hnd' l hl)
    ⟨by rw [hsnd]; exact hEnv.sender, by rw [hthis]; exact hEnv.self, fun ht => by rw [hts]; exact hT ht⟩
    ⟨rfl, fun ib hib => by unfold ImmOK; rw [himm]; exact hImm ib hib⟩ hev rfl
    (fun fp hfp => by split at hfp <;> simp_all [hfmp])
    (fun hc' s hs => by simpa [hw, beginTransaction] using hCB hc' s hs) (fun _ h => by cases h)
  have hR := sRel_namedScope (bs := cfn.returns) hR0 (fun b hb' => by
    simp only [entryRuntime, Runtime.lookupLocal?, LocalEnv.lookup?, lookup_default (ws := ws) (retsOKB_sound hret) hnd hsr hb'])
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hB := chkStmt_sound hX c.body ho
  have hend : EndN o.S o.ft cfn es c.rets (c.rets.map retSpec) := ⟨retsOKB_sound hret, fun h => by simpa [h] using hnl⟩
  rw [chkPrologue_eq hp, split_last hlast, MSV.returnValues?_eq hl]; rw [hrv] at hB
  exact directAgreesT_of_entryN hpro hR hAcc hFrame hB hend hS rfl

/-- **Soundness of the named-return checker.** -/
theorem directCert_soundN {st : DStatic} {c : DFnCert} {body : List MStmt} {cfn : FunctionDef}
    (hc : chkFnN st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors,
      ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events,
      EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hCB : c.assume.cleanBoolSlots = true → CleanBoolSlots world := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h) :
    DirectAgrees oracle st.fields st.errs st.evs body st.P st.table cfn world bindings bc imm ctx
      cs (ws.map Value.word) :=
  (directCert_soundTN hc hS hEnv hV0 hL hArgs hCd hK hE hErr hImm hEv hSub hT hWK hCB hAK).direct

end VeritySolidCore.Direct
