-- Generic library content. See README.md, section "v8 layer".
import VscExt.MemCalls

/-!
# Generalized scalar & two-word internal calls (`VscExt.CallRet2`)

Extends `StmtOKM` (`VscExt.MemStruct`) with byte-level internal call rules supporting:
* **Two-word scalar returns (`stmtOKM_callRet2[_raw]`)**: `captureReturn [t0, t1] (internalCall [t0, t1] g args)`
  (and bare `internalCall`) when `G.returns = [b0, b1]`, supporting BOTH named-return fallthrough (`ft = true`
  via `NamedLink`) AND explicit `returnValues` (`rv = true` via `Mode.callee`) AND mixed early-return + fallthrough;
* **One-word scalar returns (`stmtOKM_callRet1N[_raw]`)**: same generalized rule for `G.returns = [b0]`;
* **Void calls (`stmtOKM_callVoidN[_raw]`)**: void internal calls with arbitrary `ArgSrc` (including `.ptr`
  storage-pointer arguments);
* All three support scalar (`.loc`, `.env`) AND storage-pointer (`.ptr`) arguments and frame cleanly
  across live memory structs `M` via `frameS` + L4 (`asgL`), skipping `frameS` when `M = []`.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext

set_option autoImplicit false

/-! ## Decidable checks and callee scope helpers -/

/-- Storage-pointer parameter names of a callee given argument sources. -/
def ptrParamNames (ps : List BindingDecl) (srcs : List ArgSrc) : List String :=
  (ps.zip srcs).filterMap fun q => match q.2 with | .ptr _ => some q.1.name | _ => none

/-- Check that `noAliasC` does not mention any storage-pointer parameter of the callee. -/
def noAliasPtrsOK (ps : List BindingDecl) (srcs : List ArgSrc) (noAliasC : List String) : Bool :=
  (ps.zip srcs).all fun q => match q.2 with | .ptr _ => !noAliasC.contains q.1.name | _ => true

/-- Decidable check for `NamedLink S r m bits`. -/
def namedLinkB (S : DScope) (r m : String) (bits : Nat) : Bool :=
  S.locals.any fun l => l.c == r && l.m == m && !l.fb32 && decide (l.bits ≤ bits)

theorem namedLinkB_sound {S : DScope} {r m : String} {bits : Nat}
    (h : namedLinkB S r m bits = true) : NamedLink S r m bits := by
  obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
  exact ⟨l, hl, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- Callee scope with parameter sources (`srcs`, including `.ptr`) and zero-initialized named returns. -/
def callScopeN (G : InternalFunction) (srcs : List ArgSrc) (S : DScope) : DScope :=
  D15b.calleeScopeMany G.params srcs G.returns S.smallArr S.consts

/-! ## Callee entry: `SRel`, `NoStorageAliasIn`, `SPInv` -/

private theorem frame_lookup_zip_nodup {d0 d : DenoteState} :
    ∀ {ps : List BindingDecl} {srcs : List ArgSrc} {k : String} {v : Value},
      (ps.map (·.name)).Nodup →
      (k, v) ∈ (ps.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) →
      ∀ rest, Frame.lookup? ((ps.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ rest) k = some v
  | [], _, _, _, _, hm, _ => by cases hm
  | _ :: _, [], _, _, _, hm, _ => by cases hm
  | p :: ps, s :: srcs, k, v, hnd, hm, rest => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hm
      rcases hm with hEq | htl
      · cases hEq; simp [Frame.lookup?]
      · have hne : p.name ≠ k := fun e => by
          obtain ⟨q, hq, hqk⟩ := List.mem_map.mp htl
          have hq1 : q.1 ∈ ps := (List.of_mem_zip hq).1
          exact hnd.1 (e ▸ (Prod.mk.inj hqk).1 ▸ List.mem_map.mpr ⟨q.1, hq1, rfl⟩)
        simp only [List.zip_cons_cons, List.map_cons, List.cons_append, Frame.lookup?, hne, ↓reduceIte]
        exact frame_lookup_zip_nodup hnd.2 htl rest

private theorem frame_lookup_append_right_zip {d0 d : DenoteState} {ps : List BindingDecl}
    {srcs : List ArgSrc} {rest : Frame} {k : String} (hk : k ∉ ps.map (·.name)) :
    Frame.lookup? ((ps.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ rest) k = Frame.lookup? rest k := by
  induction ps generalizing srcs with
  | nil => rfl
  | cons p tl ih =>
      cases srcs with
      | nil => rfl
      | cons s ss =>
          simp only [List.map_cons, List.mem_cons, not_or] at hk
          simp only [List.zip_cons_cons, List.map_cons, List.cons_append, Frame.lookup?, Ne.symm hk.1, ↓reduceIte]
          exact ih hk.2

private theorem frame_lookup_retDefault {rets : List BindingDecl} {b : BindingDecl}
    (hnd : (rets.map (·.name)).Nodup) (hb : b ∈ rets) :
    Frame.lookup? (rets.map BindingDecl.defaultBinding) b.name = some b.defaultBinding.2 := by
  have h1 (x : BindingDecl) : x.defaultBinding.1 = x.name := by
    unfold BindingDecl.defaultBinding; split <;> rfl
  induction rets with
  | nil => cases hb
  | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hb with rfl | hb'
      · simp [Frame.lookup?, h1]
      · have hne : a.name ≠ b.name := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨b, hb', rfl⟩)
        simp only [List.map_cons, Frame.lookup?, h1, hne, ↓reduceIte]
        exact ih hnd.2 hb'

private theorem wordRetTy_default {b : BindingDecl} {k : Nat}
    (hns : b.isStorageRef = false) (hw : isWordRetTyB b.ty k = true) :
    b.defaultBinding = (b.name, .word 0) := by
  unfold BindingDecl.defaultBinding; simp only [hns, Bool.false_eq_true, ↓reduceIte]
  cases hty : b.ty <;> simp [isWordRetTyB, hty] at hw <;> simp [Ty.defaultValue]

private theorem wordRetTy_coerce {ty : Ty} {w k : Nat}
    (hw : isWordRetTyB ty k = true) (hbd : w < 2 ^ k) :
    ty.coerceValue? (.word w) = some (.word w) := by
  cases ty with
  | uint256 => simp [Ty.coerceValue?]
  | address => simp [Ty.coerceValue?]
  | bool =>
      have hle : k ≤ 1 := of_decide_eq_true hw
      have h2 : w < 2 := Nat.lt_of_lt_of_le hbd (by simpa using Nat.pow_le_pow_right (by omega) hle)
      rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl
  | _ => simp [isWordRetTyB] at hw

private theorem foldl_addEnv_fields (S0 : DScope) (rets : List BindingDecl) :
    let S1 := rets.foldl (fun s b => s.addEnv (b.name, .lit 0)) S0
    S1.locals = S0.locals ∧ S1.ptrs = S0.ptrs ∧ S1.consts = S0.consts ∧
    S1.refs = S0.refs ∧ S1.fb = S0.fb ∧ S1.fmp = S0.fmp ∧ S1.smallArr = S0.smallArr ∧
    ∀ e ∈ S1.envs, e ∈ S0.envs ∨ ∃ b ∈ rets, e = (b.name, .lit 0) := by
  induction rets generalizing S0 with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩
  | cons b tl ih =>
      have h := ih (S0.addEnv (b.name, .lit 0))
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun e he => ?_⟩
      rcases h.2.2.2.2.2.2.2 e he with h1 | ⟨b', hb', rfl⟩
      · rcases List.mem_cons.mp h1 with rfl | h0
        · exact .inr ⟨b, List.mem_cons_self, rfl⟩
        · exact .inl h0
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb', rfl⟩

private theorem mem_argsLinked_zip {S : DScope} :
    ∀ {as : List String} {srcs : List ArgSrc},
      ArgsLinked S as srcs →
      ∀ {s}, s ∈ srcs →
        (∀ l, s = .loc l → l ∈ S.locals) ∧
        (∀ p, s = .ptr p → p ∈ S.ptrs) ∧
        (∀ w, s = .env w → ∃ a, (a, w) ∈ S.envs)
  | [], [], _, _, h => by cases h
  | a :: as, s0 :: ss, hL, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs'
      · cases s with
        | loc l => exact ⟨(fun _ h => by cases h; exact hL.1), (fun _ h => by cases h), (fun _ h => by cases h)⟩
        | ptr p => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact hL.1), (fun _ h => by cases h)⟩
        | env w => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h; exact ⟨a, hL.1⟩)⟩
      · cases s0 <;> exact mem_argsLinked_zip hL.2.2 hs'

private theorem callee_srel_retMany {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime}
    {G : InternalFunction} {as : List String} {srcs : List ArgSrc}
    (hR : SRel X S d0 d rt) (hndP : (G.params.map (·.name)).Nodup)
    (hndR : (G.returns.map (·.name)).Nodup)
    (hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name))
    (hdef : ∀ b ∈ G.returns, b.defaultBinding = (b.name, .word 0))
    (hL : ArgsLinked S as srcs) :
    let fr := (G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings
    SRel X.chk (callScopeN G srcs S) d0 d { rt with locals := [fr] } := by
  intro fr; unfold callScopeN D15b.calleeScopeMany
  have hf := foldl_addEnv_fields (calleeScope G.params srcs none S.smallArr S.consts) G.returns
  refine ⟨hR.storage, fun l hl => ?_, fun p hp => ?_, (fun k hk => hR.consts k (hf.2.2.1 ▸ hk)), fun e he => ?_, hR.env,
    hR.ctxEnv, hR.errors, List.cons_ne_nil _ _,
    (fun r hr => by rw [hf.2.2.2.1] at hr; cases hr),
    (fun f hfb => by rw [hf.2.2.2.2.1] at hfb; cases hfb),
    hR.imm, hR.logs,
    (fun fp hfp => by rw [hf.2.2.2.2.2.1] at hfp; cases hfp),
    hR.cleanBool, fun s hs => hR.smallArr s (hf.2.2.2.2.2.2.1 ▸ hs)⟩
  · rw [hf.1] at hl; obtain ⟨⟨p, s⟩, hps, hql⟩ := List.mem_filterMap.mp hl
    cases s with
    | env _ | ptr _ => cases hql
    | loc ll =>
        cases hql; have hll := (mem_argsLinked_zip hL (List.of_mem_zip hps).2).1 ll rfl
        have hlu := frame_lookup_zip_nodup (d0 := d0) (d := d) hndP
          (List.mem_map.mpr ⟨(p, .loc ll), hps, rfl⟩) G.returnDefaultBindings
        exact ⟨by simp only [Runtime.lookupLocal?, LocalEnv.lookup?, fr, hlu]; rfl, (hR.locals ll hll).2⟩
  · rw [hf.2.1] at hp; obtain ⟨⟨p, s⟩, hps, hqp⟩ := List.mem_filterMap.mp hp
    cases s with
    | loc _ | env _ => cases hqp
    | ptr pp =>
        cases hqp; have hpp := (mem_argsLinked_zip hL (List.of_mem_zip hps).2).2.1 pp rfl
        have hlu := frame_lookup_zip_nodup (d0 := d0) (d := d) hndP
          (List.mem_map.mpr ⟨(p, .ptr pp), hps, rfl⟩) G.returnDefaultBindings
        exact ⟨by simp only [Runtime.lookupLocal?, LocalEnv.lookup?, fr, hlu]; rfl, (hR.ptrs pp hpp).2⟩
  · rcases hf.2.2.2.2.2.2.2 e he with h0 | ⟨b, hb, rfl⟩
    · obtain ⟨⟨p, s⟩, hps, hqe⟩ := List.mem_filterMap.mp h0
      cases s with
      | loc _ | ptr _ => cases hqe
      | env w =>
          cases hqe; have hlu := frame_lookup_zip_nodup (d0 := d0) (d := d) hndP
            (List.mem_map.mpr ⟨(p, .env w), hps, rfl⟩) G.returnDefaultBindings
          simp only [Runtime.lookupLocal?, LocalEnv.lookup?, fr, hlu]; rfl
    · have hlu1 := frame_lookup_append_right_zip (d0 := d0) (d := d) (srcs := srcs)
        (rest := G.returnDefaultBindings) (hdisj b hb)
      have hlu2 := frame_lookup_retDefault hndR hb
      have hdb := hdef b hb
      simp only [Runtime.lookupLocal?, LocalEnv.lookup?, fr]
      rw [hlu1]; simp only [InternalFunction.returnDefaultBindings]; rw [hlu2, hdb]; rfl

private theorem noAlias_callee_ptrs {d0 d : DenoteState} {noAliasC : List String}
    {G : InternalFunction} {srcs : List ArgSrc}
    (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (hdef : ∀ b ∈ G.returns, b.defaultBinding = (b.name, .word 0)) :
    let fr := (G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings
    NoStorageAliasIn (fun x => noAliasC.contains x = true) [fr] := by
  intro fr f hf kv hkv hna; simp only [List.mem_singleton] at hf; subst hf
  rcases List.mem_append.mp hkv with h1 | h2
  · obtain ⟨⟨p, s⟩, hps, rfl⟩ := List.mem_map.mp h1
    cases s with
    | loc l => cases hfb : l.fb32 <;> simp [ArgSrc.cv, LocalLink.val, hfb, NotStorageRefVal]
    | env _ => simp [ArgSrc.cv, NotStorageRefVal]
    | ptr _ =>
        have hc := List.all_eq_true.mp hnp (p, _) hps
        simp only [Bool.not_eq_true'] at hc; rw [hc] at hna; cases hna
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h2
    rw [hdef b hb]; trivial

private theorem spInv_callee_ptrs {d0 d : DenoteState} {rt : Runtime}
    {G : InternalFunction} {srcs : List ArgSrc}
    (hndP : (G.params.map (·.name)).Nodup) :
    let fr := (G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings
    SPInv (ptrParamNames G.params srcs) { rt with locals := [fr] } := by
  intro fr y hy
  obtain ⟨⟨p, s⟩, hps, hqy⟩ := List.mem_filterMap.mp hy
  cases s with
  | loc _ | env _ => cases hqy
  | ptr pp =>
      cases hqy
      have hlu := frame_lookup_zip_nodup (d0 := d0) (d := d) hndP
        (List.mem_map.mpr ⟨(p, .ptr pp), hps, rfl⟩) G.returnDefaultBindings
      exact ⟨.storageSlotRef (pp.slotAt d) pp.layout,
        by simp only [Runtime.lookupLocal?, LocalEnv.lookup?, fr, hlu]; rfl, rfl⟩

/-! ## Caller return assignment helpers (1-word and 2-word) -/

private theorem holdsWord_lookup {X : DCtx} {S : DScope} {d0 d : DenoteState} {rt : Runtime} {t : String}
    (hR : SRel X S d0 d rt) (ht : S.holdsWord t = true) :
    ∃ w, rt.lookupLocal? t = some (.word w) := by
  unfold DScope.holdsWord at ht
  rcases Bool.or_eq_true _ _ |>.mp ht with h1 | h2
  · obtain ⟨l, hl, hc⟩ := List.any_eq_true.mp h1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨hlu, _⟩ := hR.locals l hl
    rw [hc.1, LocalLink.val, hc.2] at hlu; exact ⟨_, hlu⟩
  · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h2
    rw [beq_iff_eq] at hc; exact ⟨_, hc ▸ hR.envs e he⟩

private theorem assignWord_step {rt : Runtime} {t : String} {w0 w : Nat}
    (hlu : rt.lookupLocal? t = some (.word w0)) :
    ∃ rt', rt.assignLocalRefAware? t (.word w) = some rt' ∧
      rt'.lookupLocal? t = some (.word w) ∧
      (∀ c, c ≠ t → rt'.lookupLocal? c = rt.lookupLocal? c) ∧
      rt'.state = rt.state ∧ rt'.memory = rt.memory ∧ rt'.nextMemory = rt.nextMemory ∧
      rt'.locals ≠ [] ∧ Shape [] rt.locals rt'.locals ∧
      ∀ {noAlias : List String}, NoStorageAliasIn (fun x => noAlias.contains x = true) rt.locals →
        NoStorageAliasIn (fun x => noAlias.contains x = true) rt'.locals := by
  obtain ⟨rt', hass, hlut, hluo, hst, hmem, hnext, hsh⟩ := assignLocalRaw_of_lookup (w := .word w) hlu
  have href : rt.assignLocalRefAware? t (.word w) = some rt' := by
    simp only [Runtime.assignLocalRefAware?, Runtime.assignLocal?, hlu, Value.coerceLike?]
    exact hass
  have hne : rt'.locals ≠ [] := by
    unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
    rename_i hL'; exact assign_ne_nil hL'
  refine ⟨rt', href, hlut, hluo, hst, hmem, hnext, hne, hsh, fun hna => ?_⟩
  unfold Runtime.assignLocalRaw? at hass; split at hass <;> cases hass
  rename_i hL'; exact noAlias_assignWord_pub hna hL'

private theorem srel_addLocal_after_assign {X : DCtx} {S : DScope} {d0 d' : DenoteState}
    {rt rt' : Runtime} {t m : String} {k : Nat}
    (hR : SRel X S d0 d' rt)
    (hlut : rt'.lookupLocal? t = some (.word (lookupValue d'.bindings m)))
    (hluo : ∀ c, c ≠ t → rt'.lookupLocal? c = rt.lookupLocal? c)
    (hbd : lookupValue d'.bindings m < 2 ^ k)
    (hst : rt'.state = rt.state) (hne : rt'.locals ≠ []) :
    SRel X ((S.dropC t).addLocal ⟨m, t, k, false⟩) d0 d' rt' := by
  have hst' : StorageAgrees d'.world rt'.state := by rw [hst]; exact hR.storage
  have himm' : rt'.state.immutables = X.imm0 ∧ ∀ ib ∈ X.imms, ImmOK X d0 ib.1 ib.2 :=
    ⟨hst ▸ hR.imm.1, hR.imm.2⟩
  have hlog' : LogsRel X d' rt' := by simp only [LogsRel, hst]; exact hR.logs
  have hdrop : SRel X (S.dropC t) d0 d' rt' :=
    ⟨hst',
     fun l hl => let ⟨hl', hne'⟩ := List.mem_filter.mp hl
       ⟨(hluo l.c (by simpa using hne')).trans (hR.locals l hl').1, (hR.locals l hl').2⟩,
     fun p hp => let ⟨hp', hne'⟩ := List.mem_filter.mp hp
       ⟨(hluo p.c (by simpa using hne')).trans (hR.ptrs p hp').1, (hR.ptrs p hp').2⟩,
     hR.consts,
     fun e he => let ⟨he', hne'⟩ := List.mem_filter.mp he
       (hluo e.1 (by simpa using hne')).trans (hR.envs e he'),
     hR.env, hR.ctxEnv, hR.errors, hne,
     fun r hr => let ⟨hr', hne'⟩ := List.mem_filter.mp hr
       by rw [hluo r (by simpa using hne')]; exact hR.refs r hr',
     fun f hfb => let ⟨hfb', hne'⟩ := List.mem_filter.mp hfb
       (hluo f.1 (by simpa using hne')).trans (hR.fb f hfb'),
     himm', hlog', hR.fmp, hR.cleanBool, hR.smallArr⟩
  refine ⟨hdrop.storage, fun l hl => ?_, hdrop.ptrs, hdrop.consts, hdrop.envs,
    hdrop.env, hdrop.ctxEnv, hdrop.errors, hne, hdrop.refs, hdrop.fb, hdrop.imm,
    hdrop.logs, hdrop.fmp, hdrop.cleanBool, hdrop.smallArr⟩
  rcases List.mem_cons.mp hl with rfl | hl'
  · exact ⟨by simpa [LocalLink.val] using hlut, hbd⟩
  · exact hdrop.locals l hl'

private theorem mrel_after_call {oracle : DenoteOracle} {fields : List Field}
    {M : List MemLinkSpec} {d d' : DenoteState} {rt rt' rtOut : Runtime}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hM : MRel M d rt) (hx : execStmtList oracle fields d msG = .continue d')
    (hcase : M = [] ∨ (MemFrame rt rt' ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hlook : ∀ l ∈ M, rtOut.lookupLocal? l.c = rt.lookupLocal? l.c)
    (hmem : rtOut.memory = rt'.memory) (hnext : rtOut.nextMemory = rt'.nextMemory) :
    MRel M d' rtOut := by
  rcases hcase with rfl | ⟨hmf, hfreshM⟩
  · exact MRel.nil d' rtOut
  · have hmf' : MemFrame rt rtOut := ⟨hnext ▸ hmf.1, fun id hid => by
      simp only [Runtime.loadMemory?, hmem]; exact hmf.2 id hid⟩
    exact hM.frame hmf' hlook
      (fun l hl f hf => by
        cases hfm : f.m with
        | none => simp [MemField.val, hfm]
        | some nm =>
            simp only [MemField.val, hfm]
            exact execStmtList_preserves_unwritten_binding
              (hfreshM nm (List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨f, hf, hfm⟩⟩)) hx)

private theorem memFrame_of_frameS_callee {table : FunctionTable} {ctx : Context} {ans : Answerer}
    {G : InternalFunction} {srcs : List ArgSrc} {fuel : Nat} {d0 d : DenoteState}
    {rt rt' : Runtime} {r : Result}
    (hndP : (G.params.map (·.name)).Nodup)
    (hfrS : frameS table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true)
    (hev : StmtEvalsA ans table ctx
      { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings] }
      G.body r)
    (hr : r = .normal rt' ∨ ∃ vs, r = .returned rt' vs) :
    MemFrame rt rt' := by
  obtain ⟨n, hn⟩ := hev
  have hRes := frameS_eval hfrS (fun _ h => h) (spInv_callee_ptrs (d0 := d0) (d := d) (rt := rt) hndP)
    (List.cons_ne_nil _ _) (hn n (Nat.le_refl _))
  rcases hr with rfl | ⟨vs, rfl⟩ <;> exact hRes.1

/-! ## Helper for extracting 1 or 2 return values from callee `OutRelM` -/

private theorem collectReturn_one {b : BindingDecl} {rt : Runtime} {w k : Nat}
    (hw : isWordRetTyB b.ty k = true)
    (hlu : rt.lookupLocal? b.name = some (.word w)) (hbd : w < 2 ^ k) :
    collectReturnBindingsRef [b] rt = .ok [.word w] := by
  have hco := wordRetTy_coerce hw hbd
  simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, hlu,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hco, bind, Except.bind]

private theorem collectReturn_two {b0 b1 : BindingDecl} {rt : Runtime} {w0 w1 k0 k1 : Nat}
    (hw0 : isWordRetTyB b0.ty k0 = true) (hw1 : isWordRetTyB b1.ty k1 = true)
    (hlu0 : rt.lookupLocal? b0.name = some (.word w0))
    (hlu1 : rt.lookupLocal? b1.name = some (.word w1))
    (hbd0 : w0 < 2 ^ k0) (hbd1 : w1 < 2 ^ k1) :
    collectReturnBindingsRef [b0, b1] rt = .ok [.word w0, .word w1] := by
  have hc0 := wordRetTy_coerce hw0 hbd0
  have hc1 := wordRetTy_coerce hw1 hbd1
  simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, hlu0, hlu1,
    Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, hc0, hc1, bind, Except.bind]

private theorem namedLink_eval {X : DCtx} {S : DScope} {d0 d' : DenoteState} {rt' : Runtime}
    {r m : String} {k : Nat} (hS : SRel X S d0 d' rt') (hnl : NamedLink S r m k) :
    rt'.lookupLocal? r = some (.word (lookupValue d'.bindings m)) ∧
    lookupValue d'.bindings m < 2 ^ k := by
  obtain ⟨l, hl, hlc, hlm, hfb, hle⟩ := hnl
  obtain ⟨hlu, hbd⟩ := hS.locals l hl
  rw [hlc, hlm, LocalLink.val, hfb] at hlu
  rw [hlm] at hbd
  exact ⟨hlu, Nat.lt_of_lt_of_le hbd (Nat.pow_le_pow_right (by decide) hle)⟩

/-! ## R2 Core: Two-word scalar internal call (`stmtOKM_callRet2[_raw]`) -/

private theorem callRet2_srel {X : DCtx} {S : DScope} {t0 t1 m0 m1 : String} {k0 k1 : Nat}
    {sa' : List Nat} {d0 d' : DenoteState} {rt2 : Runtime} (hne : t0 ≠ t1)
    (hR2 : SRel X (((({ S with fmp := none, smallArr := sa' }).dropC t0).addLocal ⟨m0, t0, k0, false⟩).dropC t1 |>.addLocal ⟨m1, t1, k1, false⟩) d0 d' rt2) :
    SRel X { (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with fmp := none, smallArr := sa' } d0 d' rt2 := by
  refine ⟨hR2.storage, fun l hl => ?_, hR2.ptrs, hR2.consts, hR2.envs, hR2.env, hR2.ctxEnv,
    hR2.errors, hR2.frames, hR2.refs, hR2.fb, hR2.imm, hR2.logs, hR2.fmp, hR2.cleanBool, hR2.smallArr⟩
  rcases List.mem_cons.mp hl with rfl | hl'
  · exact hR2.locals _ List.mem_cons_self
  · rcases List.mem_cons.mp hl' with rfl | hl''
    · exact hR2.locals _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self, by simp [hne]⟩))
    · exact hR2.locals _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp hl'').1, (List.mem_filter.mp hl'').2⟩))

private theorem callRet_callee_srelM {X : DCtx} {A : Adv} {gas cap : Nat} {noAlias noAliasC : List String}
    {S : DScope} {G : InternalFunction} {as : List String} {srcs : List ArgSrc}
    {d0 d : DenoteState} {rt : Runtime}
    (hR : SRelEA X A gas cap noAlias [] S d0 d rt)
    (hndP : (G.params.map (·.name)).Nodup) (hndR : (G.returns.map (·.name)).Nodup)
    (hdisj : ∀ b ∈ G.returns, b.name ∉ G.params.map (·.name))
    (hdef : ∀ b ∈ G.returns, b.defaultBinding = (b.name, .word 0))
    (hlinks : ArgsLinked S as srcs) (hnp : noAliasPtrsOK G.params srcs noAliasC = true) :
    SRelM X.chk A gas cap noAliasC [] (callScopeN G srcs S) [] d0 d
      { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings] } :=
  ⟨⟨⟨callee_srel_retMany hR.base.srel hndP hndR hdisj hdef hlinks,
    hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
    nofun, noAlias_callee_ptrs hnp hdef, hR.code256⟩, MRel.nil _ _⟩

private theorem callRet2_finish {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {t0 t1 m0 m1 g : String} {k0 k1 : Nat} {as : List String} {G : InternalFunction}
    {b0 b1 : BindingDecl} {srcs : List ArgSrc} {msG : List VeritySolidCore.Direct.MStmt}
    {d0 d d' : DenoteState} {rt rt' : Runtime} {r : Result} {sa' : List Nat}
    (hR : SRelEA X A gas cap noAlias [] S d0 d rt) (hM : MRel M d rt) (hlk : X.table.lookup? g = some G)
    (hret : G.returns = [b0, b1]) (hw0 : isWordRetTyB b0.ty k0 = true) (hw1 : isWordRetTyB b1.ty k1 = true)
    (hne : t0 ≠ t1) (ht0 : S.holdsWord t0 = true) (ht1 : S.holdsWord t1 = true)
    (ht0M : t0 ∉ memCnames M) (ht1M : t1 ∉ memCnames M)
    (hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (srcs.map (ArgSrc.cv d0 d), rt))
    (hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some ((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings))
    (hMcase : M = [] ∨ (MemFrame rt rt' ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hEv : StmtEvalsA ans X.table X.chk.ctx { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings] } G.body r)
    (hCol : (r = .normal rt' ∧ collectReturnBindingsRef [b0, b1] rt' = .ok [.word (lookupValue d'.bindings m0), .word (lookupValue d'.bindings m1)]) ∨
      r = .returned rt' [.word (lookupValue d'.bindings m0), .word (lookupValue d'.bindings m1)])
    (hbd0 : lookupValue d'.bindings m0 < 2 ^ k0) (hbd1 : lookupValue d'.bindings m1 < 2 ^ k1)
    (hR0 : SRel X { S with fmp := none, smallArr := sa' } d0 d' { rt' with locals := rt.locals })
    (hKeep : keepE = true → StateRelE X.chk A gas cap' d' rt' ∧ ∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256) :
    ∃ res, StmtEvalsA ans X.table X.ctx rt (.internalCall [t0, t1] g (as.map Expr.var)) res ∧
      OutRelM X A gas cap' keepE noAlias []
        { (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with fmp := none, smallArr := sa' }
        M d0 [] true false md rt (.continue d') res := by
  obtain ⟨w0, hlu0⟩ := holdsWord_lookup hR.base.srel ht0; obtain ⟨w1, hlu1⟩ := holdsWord_lookup hR.base.srel ht1
  set rtB : Runtime := { rt' with locals := rt.locals }
  obtain ⟨rt1, ha1, hl1t, hl1o, hst1, hmem1, hnx1, hne1, hsh1, hna1⟩ := assignWord_step (rt := rtB) (w := lookupValue d'.bindings m0) hlu0
  obtain ⟨rt2, ha2, hl2t, hl2o, hst2, hmem2, hnx2, hne2, hsh2, hna2⟩ := assignWord_step (rt := rt1) (w := lookupValue d'.bindings m1) ((hl1o t1 hne.symm).trans hlu1)
  have hass2 : rtB.assignNamedValuesRef? [t0, t1] [.word (lookupValue d'.bindings m0), .word (lookupValue d'.bindings m1)] = some rt2 := by simp [Runtime.assignNamedValuesRef?, ha1, ha2]
  have hcallEv : StmtEvalsA ans X.table X.ctx rt (.internalCall [t0, t1] g (as.map Expr.var)) (.normal rt2) := by
    have hIA : runAns ans (internalCallAssign rtB [t0, t1] [.word (lookupValue d'.bindings m0), .word (lookupValue d'.bindings m1)]) = .ok (.normal rt2) := by simp [internalCallAssign, hass2]; rfl
    rcases hCol with ⟨rfl, hcol⟩ | rfl
    · exact stmtEvalsA_internalCall (by rw [hargs]; rfl) hlk hfr hEv (internalCallFinish_normal (hret ▸ hcol) hIA)
    · exact stmtEvalsA_internalCall_ret2 (by rw [hargs]; rfl) hlk hret hfr hEv (wordRetTy_coerce hw0 hbd0) (wordRetTy_coerce hw1 hbd1) hass2
  have hSR := callRet2_srel hne (srel_addLocal_after_assign (srel_addLocal_after_assign (S := { S with fmp := none, smallArr := sa' }) (rt := rtB) hR0 hl1t hl1o hbd0 hst1 hne1) hl2t hl2o hbd1 hst2 hne2)
  have hM' := mrel_after_call (rt' := rt') (rtOut := rt2) hM hx hMcase
    (fun l hl => (hl2o l.c (fun e => ht1M (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))).trans (hl1o l.c (fun e => ht0M (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩)))) (hmem2.trans hmem1) (hnx2.trans hnx1)
  refine ⟨.normal rt2, hcallEv, ⟨⟨⟨⟨rfl, hSR, hsh1.trans hsh2⟩, fun hk => ?_⟩, fun hk => ⟨nofun, hna2 (hna1 hR.naOK), (hKeep hk).2⟩⟩, hM'⟩⟩
  have hE := (hKeep hk).1; have hst2' : rt2.state = rt'.state := hst2.trans hst1
  exact ⟨hSR, hst2' ▸ hE.wf, hst2' ▸ hE.wr, hst2' ▸ hE.seedCode, hE.adv, hE.gasEq, hE.coh, hE.fmp⟩

/-- **R2 (two-word scalar internal call, bare `internalCall [t0, t1] g args`)**:
    supports `.loc`/`.env`/`.ptr` args, named-return fallthrough (`ft = true`) AND/OR explicit
    `returnValues` (`rv = true`), framed across live memory structs `M`. -/
theorem stmtOKM_callRet2_raw {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {t0 t1 m0 m1 g : String} {k0 k1 : Nat} {as : List String}
    {G : InternalFunction} {b0 b1 : BindingDecl} {srcs : List ArgSrc} {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b0, b1])
    (hndP : (G.params.map (·.name)).Nodup) (hndR : b0.name ≠ b1.name)
    (hdisj : b0.name ∉ G.params.map (·.name) ∧ b1.name ∉ G.params.map (·.name))
    (hns0 : b0.isStorageRef = false) (hns1 : b1.isStorageRef = false)
    (hw0 : isWordRetTyB b0.ty k0 = true) (hw1 : isWordRetTyB b1.ty k1 = true)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs) (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (hne : t0 ≠ t1) (ht0 : S.holdsWord t0 = true) (ht1 : S.holdsWord t1 = true)
    (ht0M : t0 ∉ memCnames M) (ht1M : t1 ∉ memCnames M) (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hnl : ft = true → NamedLink SG' b0.name m0 k0 ∧ NamedLink SG' b1.name m1 k1)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) [] SG' MG' ft rv (.callee [(.localVar m0, k0), (.localVar m1, k1)]) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with fmp := none, smallArr := SG'.smallArr }
      M true false md msG (.internalCall [t0, t1] g (as.map Expr.var)) := by
  intro d0 d rt ⟨hR, hM⟩
  have hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (srcs.map (ArgSrc.cv d0 d), rt) := evalRefArgList_vals (argVals_of hR.base.srel hlinks)
  have hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some ((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings) :=
    initialFrame?_of_bindArgsRef (bindArgsRef_srcs hR.base.srel hps hlinks)
  have hRGC := callRet_callee_srelM hR hndP (by simp [hret, hndR])
    (fun b hb => by rw [hret] at hb; rcases List.mem_cons.mp hb with rfl | hb'; exact hdisj.1; exact List.mem_singleton.mp hb' ▸ hdisj.2)
    (fun b hb => by rw [hret] at hb; rcases List.mem_cons.mp hb with rfl | hb'; exact wordRetTy_default hns0 hw0; exact List.mem_singleton.mp hb' ▸ wordRetTy_default hns1 hw1)
    hlinks hnp
  obtain ⟨r, hr, hOM⟩ := hbody d0 d _ hRGC; dsimp only [DCtx.chk] at hr hOM
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> unfold OutRelM at hOM <;> rw [hx] at hOM <;> try exact False.elim hOM.1.1.1
  case «continue».normal d' rt' =>
    obtain ⟨⟨⟨⟨hft, hS', _⟩, hE⟩, hXtra⟩, _⟩ := hOM; obtain ⟨n0, n1⟩ := hnl hft
    obtain ⟨hlu0, hbd0⟩ := namedLink_eval hS' n0; obtain ⟨hlu1, hbd1⟩ := namedLink_eval hS' n1
    exact callRet2_finish hR hM hlk hret hw0 hw1 hne ht0 ht1 ht0M ht1M hargs hfr
      (hMframe.imp id fun ⟨hfrS, hfM⟩ => ⟨memFrame_of_frameS_callee hndP hfrS hr (.inl rfl), hfM⟩)
      hx hr (.inl ⟨rfl, collectReturn_two hw0 hw1 hlu0 hlu1 hbd0 hbd1⟩) hbd0 hbd1
      (hR.base.srel.restore (rt' := rt') hx hfreshS hS'.storage hS'.env hS'.errors hS'.imm.1 hS'.logs hS'.cleanBool none (fun _ h => by cases h) SG'.smallArr hS'.smallArr)
      (fun hk => let hEk := hE hk; ⟨⟨hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩, (hXtra hk).2.2⟩)
  case «continue».returned d' rt' vs =>
    obtain ⟨⟨⟨⟨_, ⟨ws, hev, rfl, hfit⟩, hSt, hEnv, hErr, hImm, hLog, hCB, hSA⟩, hE⟩, hXtra⟩, _⟩ := hOM
    simp [Denote.evalExprList, Denote.evalExpr] at hev; cases hev; obtain ⟨hbd0, hbd1, _⟩ := hfit
    exact callRet2_finish hR hM hlk hret hw0 hw1 hne ht0 ht1 ht0M ht1M hargs hfr
      (hMframe.imp id fun ⟨hfrS, hfM⟩ => ⟨memFrame_of_frameS_callee hndP hfrS hr (.inr ⟨_, rfl⟩), hfM⟩)
      hx hr (.inr rfl) hbd0 hbd1
      (hR.base.srel.restore (rt' := rt') hx hfreshS hSt hEnv hErr hImm hLog hCB none (fun _ h => by cases h) SG'.smallArr hSA)
      (fun hk => ⟨hE hk, hXtra hk⟩)
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvalsA_internalCall_revert (targets := [t0, t1]) (by rw [hargs]; rfl) hlk hfr hr,
      by unfold OutRelM; exact ⟨⟨⟨hOM.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩⟩

/-- **R2 (two-word scalar internal call, wrapped in `captureReturn [t0, t1]`)**. -/
theorem stmtOKM_callRet2 {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {t0 t1 m0 m1 g : String} {k0 k1 : Nat} {as : List String}
    {G : InternalFunction} {b0 b1 : BindingDecl} {srcs : List ArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b0, b1])
    (hndP : (G.params.map (·.name)).Nodup) (hndR : b0.name ≠ b1.name)
    (hdisj : b0.name ∉ G.params.map (·.name) ∧ b1.name ∉ G.params.map (·.name))
    (hns0 : b0.isStorageRef = false) (hns1 : b1.isStorageRef = false)
    (hw0 : isWordRetTyB b0.ty k0 = true) (hw1 : isWordRetTyB b1.ty k1 = true)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs)
    (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (hne : t0 ≠ t1) (ht0 : S.holdsWord t0 = true) (ht1 : S.holdsWord t1 = true)
    (ht0M : t0 ∉ memCnames M) (ht1M : t1 ∉ memCnames M)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hnl : ft = true → NamedLink SG' b0.name m0 k0 ∧ NamedLink SG' b1.name m1 k1)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) []
      SG' MG' ft rv (.callee [(.localVar m0, k0), (.localVar m1, k1)]) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { (((S.dropC t0).dropC t1).addLocal ⟨m0, t0, k0, false⟩).addLocal ⟨m1, t1, k1, false⟩ with
        fmp := none, smallArr := SG'.smallArr }
      M true false md msG (callStmt [t0, t1] g as) :=
  stmtOKM_captureVoid (stmtOKM_callRet2_raw hlk hret hndP hndR hdisj hns0 hns1 hw0 hw1 hps hlinks hnp
    hne ht0 ht1 ht0M ht1M hfreshS hMframe hnl hbody) rfl

/-! ## R2 Companion: Generalized 1-word scalar internal call (`stmtOKM_callRet1N[_raw]`) -/

private theorem callRet1N_finish {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S : DScope} {M : List MemLinkSpec} {md : Mode}
    {t0 m0 g : String} {k0 : Nat} {as : List String} {G : InternalFunction} {b0 : BindingDecl}
    {srcs : List ArgSrc} {msG : List VeritySolidCore.Direct.MStmt} {d0 d d' : DenoteState} {rt rt' : Runtime} {r : Result} {sa' : List Nat}
    (hR : SRelEA X A gas cap noAlias [] S d0 d rt) (hM : MRel M d rt) (hlk : X.table.lookup? g = some G)
    (hret : G.returns = [b0]) (hw0 : isWordRetTyB b0.ty k0 = true) (ht0 : S.holdsWord t0 = true) (ht0M : t0 ∉ memCnames M)
    (hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (srcs.map (ArgSrc.cv d0 d), rt))
    (hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some ((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings))
    (hMcase : M = [] ∨ (MemFrame rt rt' ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hx : execStmtList X.oracle X.fields d msG = .continue d')
    (hEv : StmtEvalsA ans X.table X.chk.ctx { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings] } G.body r)
    (hCol : (r = .normal rt' ∧ collectReturnBindingsRef [b0] rt' = .ok [.word (lookupValue d'.bindings m0)]) ∨ r = .returned rt' [.word (lookupValue d'.bindings m0)])
    (hbd0 : lookupValue d'.bindings m0 < 2 ^ k0)
    (hR0 : SRel X { S with fmp := none, smallArr := sa' } d0 d' { rt' with locals := rt.locals })
    (hKeep : keepE = true → StateRelE X.chk A gas cap' d' rt' ∧ ∀ a, (d'.world.accountWorld a).code.length < 2 ^ 256) :
    ∃ res, StmtEvalsA ans X.table X.ctx rt (.internalCall [t0] g (as.map Expr.var)) res ∧
      OutRelM X A gas cap' keepE noAlias [] { (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := sa' } M d0 [] true false md rt (.continue d') res := by
  obtain ⟨w0, hlu0⟩ := holdsWord_lookup hR.base.srel ht0
  set rtB : Runtime := { rt' with locals := rt.locals }
  obtain ⟨rt1, ha1, hl1t, hl1o, hst1, hmem1, hnx1, hne1, hsh1, hna1⟩ := assignWord_step (rt := rtB) (w := lookupValue d'.bindings m0) hlu0
  have hass1 : rtB.assignNamedValuesRef? [t0] [.word (lookupValue d'.bindings m0)] = some rt1 := by simp [Runtime.assignNamedValuesRef?, ha1]
  have hcallEv : StmtEvalsA ans X.table X.ctx rt (.internalCall [t0] g (as.map Expr.var)) (.normal rt1) := by
    have hIA : runAns ans (internalCallAssign rtB [t0] [.word (lookupValue d'.bindings m0)]) = .ok (.normal rt1) := by simp [internalCallAssign, hass1]; rfl
    rcases hCol with ⟨rfl, hcol⟩ | rfl
    · exact stmtEvalsA_internalCall (by rw [hargs]; rfl) hlk hfr hEv (internalCallFinish_normal (hret ▸ hcol) hIA)
    · exact stmtEvalsA_internalCall_ret1 (by rw [hargs]; rfl) hlk hret hfr hEv (wordRetTy_coerce hw0 hbd0) hass1
  have hR1 := srel_addLocal_after_assign (S := { S with fmp := none, smallArr := sa' }) (rt := rtB) hR0 hl1t hl1o hbd0 hst1 hne1
  have hM' := mrel_after_call (rt' := rt') (rtOut := rt1) hM hx hMcase (fun l hl => hl1o l.c (fun e => ht0M (e ▸ List.mem_map.mpr ⟨l, hl, rfl⟩))) hmem1 hnx1
  refine ⟨.normal rt1, hcallEv, ⟨⟨⟨⟨rfl, hR1, hsh1⟩, fun hk => ?_⟩, fun hk => ⟨nofun, hna1 hR.naOK, (hKeep hk).2⟩⟩, hM'⟩⟩
  have hE := (hKeep hk).1
  exact ⟨hR1, hst1 ▸ hE.wf, hst1 ▸ hE.wr, hst1 ▸ hE.seedCode, hE.adv, hE.gasEq, hE.coh, hE.fmp⟩

/-- **Generalized 1-word scalar internal call (bare `internalCall [t0] g args`)**:
    supports `.ptr` args, named-return fallthrough (`ft = true`) AND/OR explicit `returnValues` (`rv = true`),
    framed across `M`. -/
theorem stmtOKM_callRet1N_raw {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {t0 m0 g : String} {k0 : Nat} {as : List String} {G : InternalFunction} {b0 : BindingDecl}
    {srcs : List ArgSrc} {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b0])
    (hndP : (G.params.map (·.name)).Nodup) (hdisj : b0.name ∉ G.params.map (·.name))
    (hns0 : b0.isStorageRef = false) (hw0 : isWordRetTyB b0.ty k0 = true)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs) (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (ht0 : S.holdsWord t0 = true) (ht0M : t0 ∉ memCnames M) (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hnl : ft = true → NamedLink SG' b0.name m0 k0)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) [] SG' MG' ft rv (.callee [(.localVar m0, k0)]) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M { (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := SG'.smallArr }
      M true false md msG (.internalCall [t0] g (as.map Expr.var)) := by
  intro d0 d rt ⟨hR, hM⟩
  have hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (srcs.map (ArgSrc.cv d0 d), rt) := evalRefArgList_vals (argVals_of hR.base.srel hlinks)
  have hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) = some ((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings) :=
    initialFrame?_of_bindArgsRef (bindArgsRef_srcs hR.base.srel hps hlinks)
  have hRGC := callRet_callee_srelM hR hndP (by simp [hret])
    (fun b hb => by rw [hret, List.mem_singleton] at hb; exact hb ▸ hdisj)
    (fun b hb => by rw [hret, List.mem_singleton] at hb; exact hb ▸ wordRetTy_default hns0 hw0) hlinks hnp
  obtain ⟨r, hr, hOM⟩ := hbody d0 d _ hRGC; dsimp only [DCtx.chk] at hr hOM
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;> unfold OutRelM at hOM <;> rw [hx] at hOM <;> try exact False.elim hOM.1.1.1
  case «continue».normal d' rt' =>
    obtain ⟨⟨⟨⟨hft, hS', _⟩, hE⟩, hXtra⟩, _⟩ := hOM; obtain ⟨hlu0, hbd0⟩ := namedLink_eval hS' (hnl hft)
    exact callRet1N_finish hR hM hlk hret hw0 ht0 ht0M hargs hfr
      (hMframe.imp id fun ⟨hfrS, hfM⟩ => ⟨memFrame_of_frameS_callee hndP hfrS hr (.inl rfl), hfM⟩)
      hx hr (.inl ⟨rfl, collectReturn_one hw0 hlu0 hbd0⟩) hbd0
      (hR.base.srel.restore (rt' := rt') hx hfreshS hS'.storage hS'.env hS'.errors hS'.imm.1 hS'.logs hS'.cleanBool none (fun _ h => by cases h) SG'.smallArr hS'.smallArr)
      (fun hk => let hEk := hE hk; ⟨⟨hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩, (hXtra hk).2.2⟩)
  case «continue».returned d' rt' vs =>
    obtain ⟨⟨⟨⟨_, ⟨ws, hev, rfl, hfit⟩, hSt, hEnv, hErr, hImm, hLog, hCB, hSA⟩, hE⟩, hXtra⟩, _⟩ := hOM
    simp [Denote.evalExprList, Denote.evalExpr] at hev; cases hev; obtain ⟨hbd0, _⟩ := hfit
    exact callRet1N_finish hR hM hlk hret hw0 ht0 ht0M hargs hfr
      (hMframe.imp id fun ⟨hfrS, hfM⟩ => ⟨memFrame_of_frameS_callee hndP hfrS hr (.inr ⟨_, rfl⟩), hfM⟩)
      hx hr (.inr rfl) hbd0
      (hR.base.srel.restore (rt' := rt') hx hfreshS hSt hEnv hErr hImm hLog hCB none (fun _ h => by cases h) SG'.smallArr hSA)
      (fun hk => ⟨hE hk, hXtra hk⟩)
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvalsA_internalCall_revert (targets := [t0]) (by rw [hargs]; rfl) hlk hfr hr,
      by unfold OutRelM; exact ⟨⟨⟨hOM.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩⟩

/-- **Generalized 1-word scalar internal call (wrapped in `captureReturn [t0]`)**. -/
theorem stmtOKM_callRet1N {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft rv : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {t0 m0 g : String} {k0 : Nat} {as : List String}
    {G : InternalFunction} {b0 : BindingDecl} {srcs : List ArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [b0])
    (hndP : (G.params.map (·.name)).Nodup) (hdisj : b0.name ∉ G.params.map (·.name))
    (hns0 : b0.isStorageRef = false) (hw0 : isWordRetTyB b0.ty k0 = true)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs)
    (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (ht0 : S.holdsWord t0 = true) (ht0M : t0 ∉ memCnames M)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hnl : ft = true → NamedLink SG' b0.name m0 k0)
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) []
      SG' MG' ft rv (.callee [(.localVar m0, k0)]) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { (S.dropC t0).addLocal ⟨m0, t0, k0, false⟩ with fmp := none, smallArr := SG'.smallArr }
      M true false md msG (callStmt [t0] g as) :=
  stmtOKM_captureVoid (stmtOKM_callRet1N_raw hlk hret hndP hdisj hns0 hw0 hps hlinks hnp
    ht0 ht0M hfreshS hMframe hnl hbody) rfl

/-! ## R2 Companion: Generalized void internal call with `.ptr` args (`stmtOKM_callVoidN[_raw]`) -/

/-- **Generalized void internal call (bare `internalCall [] g args`)**: supports `.ptr` args and
    frames across live `M`. -/
theorem stmtOKM_callVoidN_raw {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {g : String} {as : List String} {G : InternalFunction} {srcs : List ArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [])
    (hndP : (G.params.map (·.name)).Nodup)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs)
    (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) []
      SG' MG' ft false (.callee []) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { S with fmp := none, smallArr := SG'.smallArr } M ft false md msG (.internalCall [] g (as.map Expr.var)) := by
  intro d0 d rt ⟨hR, hM⟩
  have hargs : Expr.evalRefArgList X.ctx rt (as.map Expr.var) = pure (srcs.map (ArgSrc.cv d0 d), rt) :=
    evalRefArgList_vals (argVals_of hR.base.srel hlinks)
  have hfr : G.initialFrame? (srcs.map (ArgSrc.cv d0 d)) =
      some ((G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings) :=
    initialFrame?_of_bindArgsRef (bindArgsRef_srcs hR.base.srel hps hlinks)
  have hRGC : SRelM X.chk A gas cap noAliasC [] (callScopeN G srcs S) [] d0 d
      { rt with locals := [(G.params.zip srcs).map (fun q => (q.1.name, q.2.cv d0 d)) ++ G.returnDefaultBindings] } :=
    ⟨⟨⟨callee_srel_retMany hR.base.srel hndP (by simp [hret]) (fun b hb => by rw [hret] at hb; cases hb)
      (fun b hb => by rw [hret] at hb; cases hb) hlinks,
      hR.base.wf, hR.base.wr, hR.base.seedCode, hR.base.adv, hR.base.gasEq, hR.base.coh, hR.base.fmp⟩,
      nofun, noAlias_callee_ptrs hnp (fun b hb => by rw [hret] at hb; cases hb), hR.code256⟩, MRel.nil _ _⟩
  obtain ⟨r, hr, hOM⟩ := hbody d0 d _ hRGC
  dsimp only [DCtx.chk] at hr hOM
  cases hx : execStmtList X.oracle X.fields d msG <;> cases r <;>
    unfold OutRelM at hOM <;> rw [hx] at hOM <;> try exact False.elim hOM.1.1.1
  case «continue».normal d' rt' =>
    obtain ⟨⟨⟨⟨hft, hS', _⟩, hE⟩, hXtra⟩, _⟩ := hOM
    have hcallEv : StmtEvalsA ans X.table X.ctx rt (.internalCall [] g (as.map Expr.var)) (.normal { rt' with locals := rt.locals }) :=
      stmtEvalsA_internalCall_void (by rw [hargs]; rfl) hlk hret hfr hr
    have hMcase : M = [] ∨ (MemFrame rt rt' ∧ ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG) :=
      hMframe.imp id fun ⟨hfrS, hfM⟩ => ⟨memFrame_of_frameS_callee hndP hfrS hr (.inl rfl), hfM⟩
    have hR' := hR.base.srel.restore (rt' := rt') hx hfreshS hS'.storage hS'.env hS'.errors
      hS'.imm.1 hS'.logs hS'.cleanBool none (fun _ h => by cases h) SG'.smallArr hS'.smallArr
    have hM' := mrel_after_call (rt' := rt') (rtOut := { rt' with locals := rt.locals }) hM hx hMcase
      (fun _ _ => rfl) rfl rfl
    refine ⟨_, hcallEv, by unfold OutRelM; exact ⟨⟨⟨⟨hft, hR', Shape.refl _ _⟩, fun hk =>
      let hEk := hE hk; ⟨hR', hEk.wf, hEk.wr, hEk.seedCode, hEk.adv, hEk.gasEq, hEk.coh, hEk.fmp⟩⟩,
      fun hk => ⟨nofun, hR.naOK, (hXtra hk).2.2⟩⟩, hM'⟩⟩
  case «continue».returned => exact absurd hOM.1.1.1.1 (by decide)
  case revertWithData.reverted bytes rt' rd =>
    exact ⟨_, stmtEvalsA_internalCall_revert (targets := []) (by rw [hargs]; rfl) hlk hfr hr,
      by unfold OutRelM; exact ⟨⟨⟨hOM.1.1.1, fun _ => trivial⟩, fun _ => trivial⟩, trivial⟩⟩

/-- **Generalized void internal call (wrapped in `captureReturn []`)**. -/
theorem stmtOKM_callVoidN {X : DCtx} {A : Adv} {gas cap cap' fuel : Nat} {ans : Answerer}
    {keepE ft : Bool} {noAlias noAliasC : List String} {S SG' : DScope} {M MG' : List MemLinkSpec}
    {md : Mode} {g : String} {as : List String} {G : InternalFunction} {srcs : List ArgSrc}
    {msG : List VeritySolidCore.Direct.MStmt}
    (hlk : X.table.lookup? g = some G) (hret : G.returns = [])
    (hndP : (G.params.map (·.name)).Nodup)
    (hps : ParamSrcs G.params srcs) (hlinks : ArgsLinked S as srcs)
    (hnp : noAliasPtrsOK G.params srcs noAliasC = true)
    (hfreshS : ∀ n ∈ S.mnames, n ∉ stmtListAssignedVars msG)
    (hMframe : M = [] ∨ (frameS X.table (ptrParamNames G.params srcs) (ptrParamNames G.params srcs) fuel G.body = true ∧
      ∀ n ∈ memMnames M, n ∉ stmtListAssignedVars msG))
    (hbody : StmtOKM X.chk A gas ans keepE cap cap' noAliasC [] (callScopeN G srcs S) []
      SG' MG' ft false (.callee []) msG G.body) :
    StmtOKM X A gas ans keepE cap cap' noAlias [] S M
      { S with fmp := none, smallArr := SG'.smallArr } M ft false md msG (callStmt [] g as) :=
  stmtOKM_captureVoid (stmtOKM_callVoidN_raw hlk hret hndP hps hlinks hnp hfreshS hMframe hbody) rfl

end VscExt
