import VeritySolidCore.Direct.StoreRules

/-!
# Direct rule for compound assignment to storage: `$.path += v`

The model computes the value, the slot, reads the old word into `o`, runs its checked-add
tail into `t`, recomputes the slot (reusing the key temporaries bound the first time) and
writes `t`. SolidCore evaluates the right-hand side, resolves the l-value, reads, adds
(checked), cleans up and writes: the same order. The second slot computation is checked in
the scope extended with the key temporaries (`AliasesAfter`): a temporary let-bound to a
linked binding still holds it.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source
open VeritySolidCore.Core

variable {X : DCtx} {S : DScope}

def DScope.addLocals (S : DScope) (ks : List LocalLink) : DScope :=
  { S with locals := ks ++ S.locals }

/-- Each `k` is a model temporary let-bound in `L` to the binding of a link of `S` (to the
    same SolidCore local), and neither is rebound afterwards. -/
def AliasesAfter (S : DScope) (ks : List LocalLink) (L : List MStmt) : Prop :=
  ∀ k ∈ ks, ∃ l ∈ S.locals, l.c = k.c ∧ k.bits = l.bits ∧ k.fb32 = l.fb32 ∧ ∃ A B e0,
    L = A ++ [.letVar k.m e0] ++ B ∧ MReads e0 l.m ∧ l.m ∉ stmtListAssignedVars L ∧
    k.m ∉ stmtListAssignedVars B

theorem assigned_append (A B : List MStmt) :
    stmtListAssignedVars (A ++ B) = stmtListAssignedVars A ++ stmtListAssignedVars B := by
  induction A with
  | nil => simp [stmtListAssignedVars]
  | cons a A ih => simp [stmtListAssignedVars, ih]

theorem alias_after {d d' : DenoteState} {L A B : List MStmt} {k m : String} {e0 : MExpr}
    (hL : L = A ++ [.letVar k e0] ++ B) (he : MReads e0 m) (hm : m ∉ stmtListAssignedVars L)
    (hk : k ∉ stmtListAssignedVars B) (hx : execStmtList X.oracle X.fields d L = .continue d') :
    lookupValue d'.bindings k = lookupValue d'.bindings m := by
  subst hL
  rw [Proofs.ControlFlow.execStmtList_append, Proofs.ControlFlow.execStmtList_append] at hx
  have hmA : m ∉ stmtListAssignedVars A := fun h => hm (by
    rw [assigned_append, assigned_append]; exact List.mem_append_left _ (List.mem_append_left _ h))
  have hmB : m ∉ stmtListAssignedVars B := fun h => hm (by
    rw [assigned_append]; exact List.mem_append_right _ h)
  cases hA : execStmtList X.oracle X.fields d A with
  | «continue» d1 =>
      rw [hA] at hx
      simp only at hx
      rw [execStmtList_singleton, exec_letVar (he.eval d1)] at hx
      simp only at hx
      have hkm : k ≠ m := fun e => hm (by
        rw [assigned_append, assigned_append]; subst e
        exact List.mem_append_left _ (List.mem_append_right _ (by simp [stmtListAssignedVars,
          stmtAssignedVars])))
      rw [execStmtList_preserves_unwritten_binding hk hx, execStmtList_preserves_unwritten_binding hmB hx,
        lookupValue_bindValue_eq, lookupValue_bindValue_ne _ _ (Ne.symm hkm)]
  | _ => rw [hA] at hx; cases hx

theorem SRel.aliases {d0 d d' : DenoteState} {rt : Runtime} {ks : List LocalLink}
    {L : List MStmt} (h : SRel X S d0 d' rt) (hk : AliasesAfter S ks L)
    (hx : execStmtList X.oracle X.fields d L = .continue d') : SRel X (S.addLocals ks) d0 d' rt := by
  refine ⟨h.storage, fun k hm => ?_, h.ptrs, h.consts, h.envs, h.env, h.ctxEnv, h.errors,
    h.frames, h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_append.mp hm with hk' | hl
  · obtain ⟨l, hl, hc, hb, hfb, A, B, e0, hL, he, hlm, hkm⟩ := hk k hk'
    rw [alias_after hL he hlm hkm hx, ← hc, hb]
    have hl' := h.locals l hl
    simpa [LocalLink.val, hfb] using hl'
  · exact h.locals k hl

theorem pathResolves_unique {ctx : Context} {rt : Runtime} {cp : CExpr} {r : Word}
    {l : StorageLayout} {i1 i2 : List Value} (h1 : PathResolves ctx rt cp r l i1)
    (h2 : PathResolves ctx rt cp r l i2) : i1 = i2 := by
  have e := (h1 _ (Nat.le_refl _)).symm.trans (h2 _ (Nat.le_refl _))
  simp only [EvmCompiler.Simulation.Interaction.pure, Pure.pure,
    EvmCompiler.Simulation.Interaction.done.injEq, Except.ok.injEq, Prod.mk.injEq,
    ResolvedLValue.storageSlotPath.injEq] at e
  exact e.1.2.2

/-- The model's read-and-add: `o := raw[slot]`, then the checked-add tail into `t`. -/
def readAddTail (raw o t : String) (es ev : MExpr) : List MStmt :=
  .letVar o (.storageArrayElement raw es) :: checkedAddTail t (.localVar o) ev

theorem readAddTail_exec {d0 d : DenoteState} {rt : Runtime} {raw o t : String} {es ev : MExpr}
    {s v : Nat} (hR : SRel X S d0 d rt) (hraw : RawField X.fields raw)
    (hes : evalExpr X.oracle X.fields d es = some s) (hs : s < 2 ^ 256)
    (hev : evalExpr X.oracle X.fields d ev = some v) (hv : v < 2 ^ 256) (ho : o ∉ S.mnames)
    (hso : exprOnlyEnvAndUnwrittenLocals [o] ev = true)
    (hst : exprOnlyEnvAndUnwrittenLocals [t] (.localVar o) = true)
    (hsv : exprOnlyEnvAndUnwrittenLocals [t] ev = true) :
    ∃ d3, SRel X S d0 d3 rt ∧ execStmtList X.oracle X.fields d (readAddTail raw o t es ev) =
      execStmtList X.oracle X.fields d3 (checkedAddTail t (.localVar o) ev) ∧
      evalExpr X.oracle X.fields d3 (.localVar o) = some (rt.state.loadSlot s) ∧
      evalExpr X.oracle X.fields d3 ev = some v := by
  have hr := eval_raw hraw hR hes hs
  have hR3 := hR.bind (rt.state.loadSlot s) ho
  refine ⟨_, hR3, by rw [readAddTail, execStmtList_cons, exec_letVar hr], ?_, ?_⟩
  · rw [eval_localVar, lookupValue_bindValue_eq]
  · rw [← hev]
    exact eval_stable_of_bindings hR.env hR3.env hso fun n hn =>
      lookupValue_bindValue_ne _ _ (by simpa [eq_comm] using hn)

def DScope.addConsts (S : DScope) (cs : List (String × EnvW)) : DScope :=
  { S with consts := cs ++ S.consts }

/-- Model temporaries let-bound to an environment word by the first statement of `L`, not
    rebound afterwards. -/
def EnvAliases (cs : List (String × EnvW)) (L : List MStmt) : Prop :=
  ∀ c ∈ cs, c.2.ok = true ∧ L.head? = some (.letVar c.1 c.2.mexpr) ∧
    c.1 ∉ stmtListAssignedVars L.tail

theorem SRel.envAliases {S' : DScope} {d0 d1 d' : DenoteState} {rt rt1 : Runtime}
    {cs : List (String × EnvW)} {L : List MStmt} (h : SRel X S' d0 d' rt) (hR1 : SRel X S d0 d1 rt1)
    (hc : EnvAliases cs L) (hx : execStmtList X.oracle X.fields d1 L = .continue d') :
    SRel X (S'.addConsts cs) d0 d' rt := by
  refine ⟨h.storage, h.locals, h.ptrs, fun k hk => ?_, h.envs, h.env, h.ctxEnv, h.errors, h.frames,
    h.refs, h.fb, h.imm, h.logs, h.fmp, h.cleanBool, h.smallArr⟩
  rcases List.mem_append.mp hk with hk' | hk'
  · obtain ⟨hw, hhd, hnb⟩ := hc k hk'
    obtain ⟨L', rfl⟩ : ∃ L', L = .letVar k.1 k.2.mexpr :: L' := by
      cases L with
      | nil => cases hhd
      | cons s L' => simp only [List.head?_cons, Option.some.injEq] at hhd; exact ⟨L', hhd ▸ rfl⟩
    rw [execStmtList_cons, exec_letVar (EnvW.eval hR1.env hw)] at hx
    simp only at hx
    rw [execStmtList_preserves_unwritten_binding hnb hx, lookupValue_bindValue_eq]
  · exact h.consts k hk'

/-- The static side conditions of the compound rule. -/
structure CompoundOK (X : DCtx) (S : DScope) (ps1 ps2 : List MStmt) (ev : MExpr) (raw o t : String)
    (es1 : MExpr) (ks : List LocalLink) (cs : List (String × EnvW)) : Prop where
  rawOK : RawField X.fields raw
  o_fresh : o ∉ S.mnames
  t_fresh : t ∉ S.mnames
  ev_ps1 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps1) ev = true
  ev_o : exprOnlyEnvAndUnwrittenLocals [o] ev = true
  o_t : exprOnlyEnvAndUnwrittenLocals [t] (.localVar o) = true
  ev_t : exprOnlyEnvAndUnwrittenLocals [t] ev = true
  t_ps2 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps2) (.localVar t) = true
  aliases : AliasesAfter S ks (ps1 ++ readAddTail raw o t es1 ev)
  envAliases : EnvAliases cs (ps1 ++ readAddTail raw o t es1 ev)
  checked : X.ctx.checked = true

theorem DScope.le_addLocals (S : DScope) (ks : List LocalLink) : S.Le (S.addLocals ks) :=
  ⟨fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem DScope.le_addConsts (S : DScope) (cs : List (String × EnvW)) : S.Le (S.addConsts cs) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => List.mem_append_right _ h, fun _ h => h, fun _ h => h,
    fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- No overflow: the second slot, the write. -/
theorem compound_write {md : Mode} {ps2 : List MStmt} {es2 : MExpr} {cp : CExpr} {p : PtrLink}
    {raw t : String} {ks : List LocalLink} {cs : List (String × EnvW)} {d0 d4 : DenoteState} {rt : Runtime}
    {idxs : List Value} {s r : Nat} {lay : StorageLayout}
    (hs2 : SlotOK X ((S.addLocals ks).addConsts cs) ps2 es2 cp p lay)
    (hR4 : SRel X ((S.addLocals ks).addConsts cs) d0 d4 rt) (hraw : RawField X.fields raw)
    (ht : evalExpr X.oracle X.fields d4 (.localVar t) = some r) (hr : r < 2 ^ 256)
    (ht2 : exprOnlyEnvAndUnwrittenLocals (stmtListAssignedVars ps2) (.localVar t) = true)
    {d1 : DenoteState} (hR1 : SRel X S d0 d1 rt) (hp : p ∈ S.ptrs)
    (hpr : PathResolves X.ctx rt cp (p.slotAt d1) p.layout idxs)
    (hres : State.resolveStoragePathSlot rt.state (p.slotAt d1) p.layout idxs = .ok (s, lay))
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    OutRel X S d0 [] true false md rt
      (execStmtList X.oracle X.fields d4 (ps2 ++ [.setStorageArrayElement raw es2 (.localVar t)]))
      (.normal { rt with state := rt.state.storeSlot s r }) := by
  obtain ⟨d5, s', idxs', hx5, hR5, hes2, hs', hpr', hres'⟩ := hs2.2 d0 d4 rt hR4
  rw [hR4.slotAt_eq hR1 hp hp] at hpr' hres'
  rw [pathResolves_unique hpr' hpr, hres] at hres'
  simp only [Except.ok.injEq, Prod.mk.injEq] at hres'
  obtain ⟨rfl, -⟩ := hres'
  have ht5 := (eval_stable hR4 hR5 hx5 ht2).trans ht
  rw [execStmtList_append_continue _ hx5, execStmtList_singleton, exec_setRaw hraw hes2 ht5,
    wordNormalize_eq_of_lt hs']
  exact ⟨rfl, (hR5.mono ((S.le_addLocals ks).trans (DScope.le_addConsts _ cs))).storeSlot hs' hr hcb
    (fun s' hs' => by rw [hsa] at hs'; cases hs'), Shape.refl _ _⟩

/-- The model's slice of `$.path += v`. -/
def compoundSlice (pv ps1 ps2 : List MStmt) (raw o t : String) (es1 ev es2 : MExpr) :
    List MStmt :=
  pv ++ (ps1 ++ (readAddTail raw o t es1 ev ++ (ps2 ++ [.setStorageArrayElement raw es2 (.localVar t)])))

theorem declsOf_compoundAdd (cp cv : CExpr) : declsOf (compoundAdd cp cv) = [] := rfl

/-- After the value and the first slot: the read, the add, then the write or the panic. -/
theorem compound_after_slot {md : Mode} {ps1 ps2 : List MStmt} {ev es1 es2 : MExpr}
    {cv cp : CExpr} {p : PtrLink} {raw o t : String} {ks : List LocalLink}
    {cs : List (String × EnvW)} {d0 d1 d2 : DenoteState} {rt : Runtime} {v s : Nat}
    {idxs : List Value} {lay : StorageLayout} (hw : WholeWord lay) (hR1 : SRel X S d0 d1 rt)
    (hc : CompoundOK X S ps1 ps2 ev raw o t es1 ks cs)
    (hs2 : SlotOK X ((S.addLocals ks).addConsts cs) ps2 es2 cp p lay)
    (hce : ExprEvals X.ctx rt cv (Value.word v) rt) (hv : v < 2 ^ 256)
    (hx2 : execStmtList X.oracle X.fields d1 ps1 = .continue d2) (hR2 : SRel X S d0 d2 rt)
    (hes : evalExpr X.oracle X.fields d2 es1 = some s) (hs : s < 2 ^ 256)
    (hev2 : evalExpr X.oracle X.fields d2 ev = some v)
    (hp : p ∈ S.ptrs) (hpr : PathResolves X.ctx rt cp (p.slotAt d1) p.layout idxs)
    (hres : State.resolveStoragePathSlot rt.state (p.slotAt d1) p.layout idxs = .ok (s, lay))
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    ∃ r, StmtEvals X.table X.ctx rt (compoundAdd cp cv) r ∧ OutRel X S d0 [] true false md rt
      (execStmtList X.oracle X.fields d1 (ps1 ++ (readAddTail raw o t es1 ev ++
        (ps2 ++ [.setStorageArrayElement raw es2 (.localVar t)])))) r := by
  obtain ⟨d3, hR3, hx3, ho3, hv3⟩ := readAddTail_exec hR2 hc.rawOK hes hs hev2 hv hc.o_fresh
    hc.ev_o hc.o_t hc.ev_t
  have hraw' : rt.state.loadSlot s < 2 ^ 256 := by
    rw [hR2.storage s hs]; exact (Verity.ContractState.storageWords _ _).isLt
  have htail := checkedAddTail_exec hR3 hc.o_t hc.ev_t ho3 hv3 hraw' hv
  rw [execStmtList_append_continue _ hx2, Proofs.ControlFlow.execStmtList_append, hx3, htail]
  by_cases hov : 2 ^ 256 ≤ rt.state.loadSlot s + v
  · rw [if_pos hov]
    exact ⟨_, stmtEvals_compoundAdd_overflow hce hpr hw hres hraw' hv hc.checked hov,
      revertAgrees_panic X.P (by decide)⟩
  · rw [if_neg hov]
    have hR4 := (hR3.bind 0 hc.t_fresh).bind (rt.state.loadSlot s + v) hc.t_fresh
    have hx4 : execStmtList X.oracle X.fields d1 (ps1 ++ readAddTail raw o t es1 ev) = .continue
        { d3 with bindings := bindValue (bindValue d3.bindings t 0) t (rt.state.loadSlot s + v) } := by
      rw [execStmtList_append_continue _ hx2, hx3, htail, if_neg hov]
    have hsum := Nat.lt_of_not_le hov
    exact ⟨_, stmtEvals_compoundAdd hce hpr hw hres hraw' hsum, compound_write hs2
      ((hR4.aliases hc.aliases hx4).envAliases hR1 hc.envAliases hx4) hc.rawOK (by rw [eval_localVar, lookupValue_bindValue_eq])
      hsum hc.t_ps2 hR1 hp hpr hres hcb hsa⟩

/-- **`$.path += v`** for a whole-word member. -/
theorem stmtOK_compoundAdd {md : Mode} {pv ps1 ps2 : List MStmt} {ev es1 es2 : MExpr}
    {cv cp : CExpr} {p : PtrLink} {raw o t : String} {ks : List LocalLink}
    {cs : List (String × EnvW)} {bv : Nat} {nr : Bool}
    {lay : StorageLayout} (hw : WholeWord lay) (hv : ExprOK X S pv ev cv bv nr) (hbv : bv ≤ 256)
    (hs1 : SlotOK X S ps1 es1 cp p lay)
    (hs2 : SlotOK X ((S.addLocals ks).addConsts cs) ps2 es2 cp p lay)
    (hc : CompoundOK X S ps1 ps2 ev raw o t es1 ks cs) (hp : p ∈ S.ptrs)
    (hcb : X.cleanBoolSlots = false) (hsa : S.smallArr = []) :
    StmtOK X S S true false md (compoundSlice pv ps1 ps2 raw o t es1 ev es2) (compoundAdd cp cv) := by
  intro d0 d rt hR
  rw [declsOf_compoundAdd, compoundSlice]
  rcases hv d0 d rt hR with ⟨d1, hx1, hR1, v, hev, hvb, hce⟩ | ⟨_, bytes, rd, hx1, hrev, hrel⟩
  · obtain ⟨d2, s, idxs, hx2, hR2, hes, hs256, hpr, hres⟩ := hs1.2 d0 d1 rt hR1
    have hev2 := (eval_stable hR1 hR2 hx2 hc.ev_ps1).trans hev
    rw [execStmtList_append_continue _ hx1]
    exact compound_after_slot hw hR1 hc hs2 hce (pow_mono_lt hvb hbv) hx2 hR2 hes hs256 hev2 hp hpr
      hres hcb hsa
  · exact ⟨_, stmtEvals_compoundAdd_rhs_reverts hrev,
      by rw [execStmtList_append_revertWithData _ hx1]; exact hrel⟩

end VeritySolidCore.Direct
