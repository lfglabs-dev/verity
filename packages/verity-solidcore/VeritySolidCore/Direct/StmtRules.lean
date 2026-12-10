import VeritySolidCore.Direct.StorageRules

/-!
# Direct statement rules

A model statement list is related to one SolidCore statement (`StmtOK`) or list
(`StmtListOK`). Sequencing splits the model list at the boundary of the head SolidCore
statement; SolidCore's administrative statements (`skip`, scope `block`s, the parameter
re-cleanup `v := uintCleanup 256 v`) correspond to empty model slices.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

/-! ## Outcomes -/

/-- An outcome other than a fall-through does not depend on the output scope, the declared
    names, the fall-through flag or the entry runtime. -/
theorem OutRel.transfer {d0 : DenoteState} {S1 S2 : DScope} {D1 D2 : List String}
    {ft1 ft2 rv : Bool} {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (h : OutRel X S1 d0 D1 ft1 rv md rt o r)
    (hn : ∀ d' rt', o = .continue d' → r = .normal rt' → False)
    (hD : ∀ c ∈ D1, c ∈ D2)
    (hsa : rv = true → ∀ s ∈ S2.smallArr, s ∈ S1.smallArr := by intro _ _ h; exact h) :
    OutRel X S2 d0 D2 ft2 rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · exact absurd rfl (hn _ _ rfl)
  · cases md <;> simp only at h ⊢ <;> try exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, fun s hs => h.2.2.2.2.2.2.2.2 s (hsa h.1 s hs)⟩
    · exact ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, h.2.2.1.2.2.1, h.2.2.1.2.2.2.1,
        h.2.2.1.2.2.2.2.1, h.2.2.1.2.2.2.2.2.1, h.2.2.1.2.2.2.2.2.2.1,
        fun s hs => h.2.2.1.2.2.2.2.2.2.2 s (hsa h.1 s hs)⟩,
        h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.mono hD⟩

theorem OutRel.mono {d0 : DenoteState} {S' : DScope} {D : List String} {ft ft' rv : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result} (hft : ft = true → ft' = true)
    (h : OutRel X S' d0 D ft rv md rt o r) : OutRel X S' d0 D ft' rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> first | exact h | exact ⟨hft h.1, h.2⟩

theorem OutRel.mono_rv {d0 : DenoteState} {S' : DScope} {D : List String} {ft rv rv' : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result} (hrv : rv = true → rv' = true)
    (h : OutRel X S' d0 D ft rv md rt o r) : OutRel X S' d0 D ft rv' md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  cases md <;> simp only at h ⊢
  all_goals first | exact h | exact ⟨hrv h.1, h.2⟩

theorem OutRel.shapeMono {d0 : DenoteState} {S' : DScope} {D D' : List String} {ft rv : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result} (hD : ∀ c ∈ D, c ∈ D')
    (h : OutRel X S' d0 D ft rv md rt o r) : OutRel X S' d0 D' ft rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h ⊢ <;> try exact h
  · exact ⟨h.1, h.2.1, h.2.2.mono hD⟩
  · cases md <;> simp only at h ⊢ <;> try exact h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.mono hD⟩

theorem OutRel.not_normal {d0 : DenoteState} {S' : DScope} {D : List String} {rv : Bool}
    {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (h : OutRel X S' d0 D false rv md rt o r) : ∀ rt', r ≠ .normal rt' := by
  intro rt' hr; subst hr
  cases o <;> simp only [OutRel] at h
  exact absurd h.1 Bool.false_ne_true

/-- A slice that cannot return to the caller and does not fall through does not continue. -/
theorem OutRel.not_continue {d0 : DenoteState} {S' : DScope} {D : List String} {md : Mode}
    {rt : Runtime} {o : StmtOutcome} {r : Result} (h : OutRel X S' d0 D false false md rt o r) :
    ∀ d', o ≠ .continue d' := by
  intro d' ho; subst ho
  cases r <;> simp only [OutRel] at h
  · exact absurd h.1 Bool.false_ne_true
  · cases md <;> simp_all

theorem OutRel.no_return {d0 : DenoteState} {S' : DScope} {D : List String} {ft : Bool}
    {md : Mode} {rt : Runtime} {d' : DenoteState} {rt' : Runtime} {vs : List Value}
    (h : OutRel X S' d0 D ft false md rt (.continue d') (.returned rt' vs)) : False := by
  simp only [OutRel] at h; cases md <;> simp_all

theorem execStmtList_append_abrupt {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {ms ms' : List MStmt}
    (h : ∀ d', execStmtList oracle fields d ms ≠ .continue d') :
    execStmtList oracle fields d (ms ++ ms') = execStmtList oracle fields d ms := by
  rw [execStmtList_append]
  revert h
  cases execStmtList oracle fields d ms <;> intro h
  · exact absurd rfl (h _)
  all_goals rfl

theorem declsOfList_cons (s : CStmt) (ss : List CStmt) :
    declsOfList (s :: ss) = declsOf s ++ declsOfList ss := by simp [declsOfList]

/-! ## Sequencing, blocks, skip -/

theorem stmtListOK_nil {md : Mode} : StmtListOK X S S true false md [] [] := fun _ d rt h =>
  ⟨_, stmtListEvals_nil _ _ _, by rw [execStmtList_nil]; exact ⟨rfl, h, Shape.refl _ _⟩⟩

/-- A fall-through followed by any outcome. -/
theorem OutRel.seq {d0 : DenoteState} {S2 : DScope} {D1 D2 : List String} {ft rv : Bool}
    {md : Mode} {rt rt1 : Runtime} {d1 : DenoteState} {o : StmtOutcome} {r : Result}
    (h1 : Shape D1 rt.locals rt1.locals) (h2 : OutRel X S2 d0 D2 ft rv md rt1 o r) :
    OutRel X S2 d0 (D1 ++ D2) ft rv md rt o r := by
  cases o <;> cases r <;> simp only [OutRel] at h2 ⊢ <;> try exact h2
  · exact ⟨h2.1, h2.2.1, h1.trans h2.2.2⟩
  · cases md <;> simp only at h2 ⊢ <;> try exact h2
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h1.trans h2.2.2.2.2.2⟩

/-- The head SolidCore statement and the head model slice continue: run the rest. -/
theorem stmtListOK_cons {S1 S2 : DScope} {ft rv : Bool} {md : Mode} {ms1 ms2 : List MStmt}
    {s : CStmt} {ss : List CStmt} (h1 : StmtOK X S S1 true false md ms1 s)
    (h2 : StmtListOK X S1 S2 ft rv md ms2 ss) :
    StmtListOK X S S2 ft rv md (ms1 ++ ms2) (s :: ss) := by
  intro d0 d rt hR
  obtain ⟨r1, he1, ho1⟩ := h1 d0 d rt hR
  rw [declsOfList_cons]
  by_cases hc : ∃ d1 rt1, execStmtList X.oracle X.fields d ms1 = .continue d1 ∧ r1 = .normal rt1
  · obtain ⟨d1, rt1, hx, rfl⟩ := hc
    rw [hx] at ho1
    obtain ⟨-, hR1, hs1⟩ := ho1
    obtain ⟨r2, he2, ho2⟩ := h2 d0 d1 rt1 hR1
    exact ⟨r2, stmtListEvals_cons_normal he1 he2, by
      rw [execStmtList_append_continue _ hx]; exact OutRel.seq (d1 := d1) hs1 ho2⟩
  · have hnn : ∀ rt1, r1 ≠ .normal rt1 := by
      intro rt1 hr; subst hr
      revert ho1 hc
      cases execStmtList X.oracle X.fields d ms1 <;> simp [OutRel]
    have hnc : ∀ d1, execStmtList X.oracle X.fields d ms1 ≠ .continue d1 := by
      intro d1 hx
      rw [hx] at ho1
      cases r1 with
      | normal rt1 => exact hnn rt1 rfl
      | returned rt1 vs => exact OutRel.no_return ho1
      | _ => simp [OutRel] at ho1
    refine ⟨r1, stmtListEvals_cons_abrupt he1 hnn, ?_⟩
    rw [execStmtList_append_abrupt hnc]
    exact (ho1.transfer (fun _ _ _ hr => hnn _ hr) (fun _ hc => List.mem_append_left _ hc)
      (fun h => absurd h Bool.false_ne_true)).mono_rv (rv' := rv)
      fun h => absurd h Bool.false_ne_true

/-- The head SolidCore statement never falls through: the rest of SolidCore's list is dead.
    In callee mode the head may return to the caller, and then the model's slice must end
    with it. -/
theorem stmtListOK_exit {S1 S2 : DScope} {ft rv : Bool} {md : Mode} {ms ms' : List MStmt}
    {s : CStmt} {ss : List CStmt} (h1 : StmtOK X S S1 false rv md ms s)
    (hms : rv = true → ms' = [])
    (hsa : rv = true → ∀ s ∈ S2.smallArr, s ∈ S1.smallArr := by intro _ _ h; exact h) :
    StmtListOK X S S2 ft rv md (ms ++ ms') (s :: ss) := by
  intro d0 d rt hR
  obtain ⟨r1, he1, ho1⟩ := h1 d0 d rt hR
  refine ⟨r1, stmtListEvals_cons_abrupt he1 ho1.not_normal, ?_⟩
  have hx : execStmtList X.oracle X.fields d (ms ++ ms') = execStmtList X.oracle X.fields d ms := by
    cases rv with
    | false => exact execStmtList_append_abrupt ho1.not_continue
    | true => rw [hms rfl, List.append_nil]
  rw [hx]
  exact ho1.transfer (fun _ _ _ hr => ho1.not_normal _ hr) (fun _ hc => by
    rw [declsOfList_cons]; exact List.mem_append_left _ hc) hsa

theorem stmtOK_skip {md : Mode} : StmtOK X S S true false md [] .skip := fun _ d rt h =>
  ⟨_, stmtEvals_skip _ _ _, by rw [execStmtList_nil]; exact ⟨rfl, h, Shape.refl _ _⟩⟩

/-- Popping the frame a block pushed: the frame stack keeps its shape, and the popped head
    frame binds none of the names the block did not declare. -/
theorem shape_pop {D : List String} {rt rt'' : Runtime}
    (hsh : Shape D rt.pushScope.locals rt''.locals) :
    ∃ f L, rt''.locals = f :: L ∧ (∀ c, c ∉ D → Frame.lookup? f c = none) ∧
      Shape [] rt.locals rt''.popScope.locals := by
  obtain ⟨f, L, hfl⟩ : ∃ f L, rt''.locals = f :: L := by
    cases hl : rt''.locals with
    | nil => have := hsh.1; simp [hl, Runtime.pushScope] at this
    | cons f L => exact ⟨f, L, rfl⟩
  have hlen : L.length = rt.locals.length := by
    have := hsh.1; simp [hfl, Runtime.pushScope] at this; exact this
  refine ⟨f, L, hfl, fun c hc => ?_, by simp [Runtime.popScope, hfl, hlen], fun i c _ hn => ?_⟩
  · have := hsh.2 0 c (fun _ => hc) rfl
    rwa [hfl, frameLookup_cons_zero] at this
  · have := hsh.2 (i + 1) c (fun h => nomatch h)
      (by simpa [Runtime.pushScope, frameLookup_cons_succ] using hn)
    simpa [Runtime.popScope, hfl, frameLookup_cons_succ] using this

theorem lookup_popScope {rt : Runtime} {f : Frame} {L : LocalEnv} {c : String}
    (hfl : rt.locals = f :: L) (hf : Frame.lookup? f c = none) :
    rt.popScope.lookupLocal? c = rt.lookupLocal? c := by
  simp [Runtime.popScope, Runtime.lookupLocal?, hfl, LocalEnv.lookup?, hf]

/-- After a block, the relation for the names the block did not declare. -/
theorem SRel.popBlock {S'' S' : DScope} {d0 d : DenoteState} {rt rt'' : Runtime}
    {D : List String} (h : SRel X S'' d0 d rt'') (hsh : Shape D rt.pushScope.locals rt''.locals)
    (hle : S'.Le S'') (hfr : ∀ c ∈ S'.cnames, c ∉ D) (hne : rt.locals ≠ []) :
    SRel X S' d0 d rt''.popScope ∧ Shape [] rt.locals rt''.popScope.locals := by
  obtain ⟨f, L, hfl, hhd, hsh'⟩ := shape_pop hsh
  have hlk : ∀ c ∈ S'.cnames, rt''.popScope.lookupLocal? c = rt''.lookupLocal? c :=
    fun c hc => lookup_popScope hfl (hhd c (hfr c hc))
  have hR := h.mono hle
  refine ⟨⟨hR.storage, fun l hl => ?_, fun p hp => ?_, hR.consts, fun e he => ?_, hR.env,
    hR.ctxEnv, hR.errors, ?_, fun c hc => ?_, fun x hx => ?_, hR.imm, hR.logs, hR.fmp,
    hR.cleanBool, hR.smallArr⟩, hsh'⟩
  · rw [hlk _ (mem_cnames_local hl)]; exact hR.locals l hl
  · rw [hlk _ (mem_cnames_ptr hp)]; exact hR.ptrs p hp
  · rw [hlk _ (mem_cnames_env he)]; exact hR.envs e he
  · intro h0
    have := hsh'.1; rw [h0] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  · rw [hlk _ (mem_cnames_ref hc)]; exact hR.refs c hc
  · rw [hlk _ (mem_cnames_fb hx)]; exact hR.fb x hx

/-- Popping a scope off an abrupt result keeps its relation (in pointer-return mode, the
    named return is not declared by the block). -/
theorem OutRel.popAbrupt {d0 : DenoteState} {S1 S2 : DScope} {D1 D2 : List String}
    {ft1 ft2 rv : Bool} {md : Mode} {rt : Runtime} {o : StmtOutcome} {r : Result}
    (h : OutRel X S1 d0 D1 ft1 rv md rt.pushScope o r) (hn : ∀ rt', r ≠ .normal rt')
    (hrf : md.retFree D1) (hsa : ∀ s ∈ S2.smallArr, s ∈ S1.smallArr) :
    OutRel X S2 d0 D2 ft2 rv md rt o (r.mapRuntime Runtime.popScope) := by
  cases o <;> cases r <;> simp only [OutRel, Result.mapRuntime] at h ⊢ <;> try exact h
  · exact absurd rfl (hn _)
  · cases md <;> simp only at h ⊢ <;> try exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, fun s hs => h.2.2.2.2.2.2.2.2 s (hsa s hs)⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      obtain ⟨f, L, hfl, hhd, hsh'⟩ := shape_pop h6
      refine ⟨h1, h2, ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1,
        h3.2.2.2.2.2.2.1, fun s hs => h3.2.2.2.2.2.2.2 s (hsa s hs)⟩, ?_, h5,
        hsh'.mono fun _ h => nomatch h⟩
      rw [lookup_popScope hfl (hhd _ hrf)]; exact h4

/-- A SolidCore scope block: the names it declares leave the scope with it. -/
theorem stmtOK_block {S'' S' : DScope} {ft rv : Bool} {md : Mode} {ms : List MStmt}
    {ss : List CStmt} (h : StmtListOK X S S'' ft rv md ms ss) (hle : S'.Le S'')
    (hfr : ∀ c ∈ S'.cnames, c ∉ declsOfList ss) (hrf : md.retFree (declsOfList ss)) :
    StmtOK X S S' ft rv md ms (.block ss) := by
  intro d0 d rt hR
  obtain ⟨r, he, ho⟩ := h d0 d rt.pushScope hR.pushScope
  refine ⟨_, stmtEvals_block he, ?_⟩
  by_cases hn : ∃ rt', r = .normal rt'
  · obtain ⟨rt', rfl⟩ := hn
    revert ho
    cases execStmtList X.oracle X.fields d ms <;> simp only [OutRel, Result.mapRuntime] <;>
      try simp
    intro hf hR1 hs1
    exact ⟨hf, SRel.popBlock hR1 hs1 hle hfr hR.frames⟩
  · exact ho.popAbrupt (fun rt' h => hn ⟨rt', h⟩) hrf hle.smallArr

/-- SolidCore's re-cleanup `x := uintCleanup n x` of a local below `2 ^ n` (no model
    counterpart). -/
theorem stmtEvals_selfCleanupN {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {x : String} {w n : Nat} (h0 : 0 < n) (hn : n ≤ 256) (hw : w < 2 ^ n)
    (hl : rt.lookupLocal? x = some (Value.word w)) :
    StmtEvals table ctx rt
      (Stmt.assign (LValue.var x) (Expr.castOp CastKind.uintCleanup n (Expr.var x)))
      (.normal rt) :=
  stmtEvals_assign (table := table) (ctx := ctx) (target := LValue.var x)
    (e := Expr.castOp CastKind.uintCleanup n (Expr.var x))
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
    (by simp [LValue.wantsMemoryRefRhs, Runtime.lookupMemoryRef?, hl])
    (exprEvals_uintCleanup (exprEvals_var_word hl) (uintCleanup_word_of_lt h0 hn hw))
    (resolve_var (by simp [Runtime.lookupStorageBase?, hl]) hl)
    (write_local_word hl (localEnv_assign_same hl))

/-- SolidCore's parameter re-cleanup `x := uintCleanup n x`, `x` linked at width
    `≤ n` (no model counterpart). -/
theorem stmtOK_selfCleanup {md : Mode} {l : LocalLink} {n : Nat} (hl : l ∈ S.locals)
    (hfb : l.fb32 = false) (h0 : 0 < n) (hn : n ≤ 256) (hb : l.bits ≤ n) :
    StmtOK X S S true false md []
      (.assign (LValue.var l.c) (.castOp CastKind.uintCleanup n (.var l.c))) := by
  intro d0 d rt hR
  obtain ⟨hloc, hv⟩ := hR.locals l hl
  simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte] at hloc
  exact ⟨_, stmtEvals_selfCleanupN h0 hn (pow_mono_lt hv hb) hloc,
    by rw [execStmtList_nil]; exact ⟨rfl, hR, Shape.refl _ _⟩⟩

end VeritySolidCore.Direct
