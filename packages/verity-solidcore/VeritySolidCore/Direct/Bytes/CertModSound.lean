import VeritySolidCore.Direct.Bytes.CertMod

/-!
# Soundness of the `restricted` entry checker (`CertModSound`)

`directCertA_sound`: an accepted `DFnCertA` (void or returning arbitrary scalar/`fixedBytes`
values, named or unnamed) whose model modifier slice matches `ozModSlice amSlot rawField` proves
`DirectAgreesE` for every caller, storage, argument words, and correlated external
adversary/answerer pair, with zero per-function modifier obligations and zero `KeepsWF`
obligations.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation

/-! ## Model body splits -/

/-- The model's body after the prologue, split at the slice and before the final `stop`. -/
theorem split_restA {rest : List MStmt} {k : Nat} (hk : k < rest.length)
    (hl : rest.getLast?.map MSV.isStop = some true) :
    rest = rest.take k ++ ((rest.drop k).dropLast ++ [.stop]) := by
  obtain ⟨m, hm, hs⟩ := Option.map_eq_some_iff.mp hl
  have hsl := split_last hm
  rw [MSV.isStop_eq hs] at hsl
  have hlen : k ≤ rest.dropLast.length := by
    have := congrArg List.length hsl
    simp only [List.length_append, List.length_singleton] at this; omega
  rw [hsl, List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen,
    List.dropLast_concat, ← List.append_assoc, List.take_append_drop]

/-- The model's body after the prologue and `preRets`, split at the slice and before `returnValues es`. -/
theorem split_restRet {rest : List MStmt} {k : Nat} {es : List MExpr} (hk : k < rest.length)
    (hl : (rest.getLast? >>= MSV.returnValues?) = some es) :
    rest = rest.take k ++ ((rest.drop k).dropLast ++ [.returnValues es]) := by
  obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.mp hl
  have hsl := split_last hm
  rw [MSV.returnValues?_eq hs] at hsl
  have hlen : k ≤ rest.dropLast.length := by
    have := congrArg List.length hsl
    simp only [List.length_append, List.length_singleton] at this; omega
  rw [hsl, List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen,
    List.dropLast_concat, ← List.append_assoc, List.take_append_drop]

/-- The certificate's slice and post are the parts of the void model body. -/
theorem body_splitA {c : DFnCertA} {body rest : List MStmt}
    (hp : chkPrologue (some c.guards) true body = some rest) (hpr : c.preRets = [])
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true) :
    body = prologueOf (some c.guards) true ++ (c.slice body ++ (c.post body ++ [.stop])) := by
  have hb := chkPrologue_eq hp
  have hr : c.rest body = rest := by rw [DFnCertA.rest, hb, List.drop_left]
  simp only [DFnCertA.slice, DFnCertA.post, hr, hpr, List.length_nil, List.drop_zero]
  conv_lhs => rw [hb, split_restA hk hl]

/-- The certificate's slice and post are the parts of the non-void model body. -/
theorem body_splitRet {c : DFnCertA} {body rest rest1 : List MStmt} {es : List MExpr}
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hpr : chkPreRets c.preRets rest = some rest1)
    (hk : c.slLen < rest1.length) (hl : (rest1.getLast? >>= MSV.returnValues?) = some es) :
    body = (prologueOf (some c.guards) true ++ preRetStmts c.preRets) ++
      (c.slice body ++ (c.post body ++ [.returnValues es])) := by
  have hb := chkPrologue_eq hp
  have hre := chkPreRets_eq hpr
  have hr : (c.rest body).drop c.preRets.length = rest1 := by
    rw [DFnCertA.rest, hb, List.drop_left, hre]
    simpa [preRetStmts] using List.drop_left (l₁ := preRetStmts c.preRets) (l₂ := rest1)
  simp only [DFnCertA.slice, DFnCertA.post, hr]
  conv_lhs => rw [hb, hre, split_restRet hk hl, ← List.append_assoc]

/-! ## Cleanups and modifier discharge -/

/-- The parameter re-cleanups leave SolidCore's entry runtime (one scope in) unchanged. -/
theorem cleanups_noopA {ans : Answerer} {table : FunctionTable} {ctx : Context} {cs : State}
    {ls : List LocalLink} {ps : List BindingDecl} {ws : List Nat} {bindings : Env} {rest : Frame}
    {cls : List SolidCore.Solidity.Source.Stmt}
    (hall : ∀ s ∈ cls, cleanOKB ls s = true) (hpar : paramsOKA ls ps = true)
    (hArgs : ArgsBound bindings (ls.map fun l => (l.m, l.bits)) ws) (hnd : (ps.map (·.name)).Nodup) :
    ∀ s ∈ cls, StmtEvalsA ans table ctx (entryRuntime ctx cs (bindFrame ps ws ++ rest)).pushScope s
      (.normal (entryRuntime ctx cs (bindFrame ps ws ++ rest)).pushScope) := by
  intro s hs
  refine cleanOKB_noop (bs := bindings) (fun l hl => ?_) (hall s hs)
  obtain ⟨h1, h2⟩ := lookup_bindFrameA (rest := rest) hpar hArgs hnd l hl
  exact ⟨by simp [Runtime.lookupLocal?, Runtime.pushScope, entryRuntime, LocalEnv.lookup?, Frame.lookup?, h1], h2⟩

/-- Discharge `ModAgrees` at a post-prologue state `d1` (possibly after `preRets`). -/
private theorem postPrologue_modAgrees_gen {st : DStatic} {c : DFnCertA} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {ls : List LocalLink}
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings bs1 : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hLks : ∀ l ∈ ls, Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
      some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false)
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" =
      some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") =
      [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    let d1 := { initState st.errs world bindings ⟨some A, some gas⟩ imm with
      world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
    let fr0 := bindFrame cfn.params ws ++ cfn.returnDefaultBindings
    ModAgrees oracle st.fields st.errs st.P ans st.table ctx T.modT.fnCheck.body
      (ozModSlice amSlot rawField) ls d1 (entryRuntime ctx cs fr0) fr0 := by
  intro d1 fr0
  have hS1 : StorageAgrees d1.world (entryRuntime ctx cs fr0).state := by
    intro s hs; simpa [d1, initState, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
      entryRuntime, State.loadSlot] using storageAgrees_begin hS s hs
  have hwr1 : WorldRel ctx.self d1.world (snapshotWorld ctx (entryRuntime ctx cs fr0).state) :=
    worldRel_writePhysicalMemoryValue (worldRel_beginTransaction (worldRel_entryRuntime hS hWF hwr))
  have hCd1 : CalldataAgrees d1.world ctx := by
    have h := calldataAgrees_beginTransaction hCdA; exact ⟨h.size, h.bytes, h.zeroPast, h.small⟩
  have hE1 : EnvAgrees d1.world ctx := by
    have h := envAgrees_beginTransaction hEnv; exact ⟨h.sender, h.value, h.self, h.checked⟩
  exact ozModSlice_modAgrees T hraw (coherent_install _ _) (memAllocInv_init _) rfl rfl hCorr hEvA
    hS1 hwr1 hCd1 rfl hE1 rfl rfl hLks hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns rfl hRange

/-! ## Non-void post-body checker soundness -/

private theorem retSpec_map_pair {tys : List SolType}
    (hsh : ∀ ty ∈ tys, (retSpec ty).2 = 0) :
    (tys.map fun ty => (retSpec ty).1).map (·, 0) = tys.map retSpec := by
  induction tys with
  | nil => rfl
  | cons ty rest ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by ext <;> simp [hsh ty (List.mem_cons_self ..)],
        ih (fun t ht => hsh t (List.mem_cons_of_mem _ ht))⟩

private theorem chkPostRetA_capture_sound {st : DStatic} {c : DFnCertA} {cfn : FunctionDef}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {cs : State}
    {ms : List MStmt} {es : List MExpr} {post : SolidCore.Solidity.Source.Stmt}
    {dM : DenoteState} {rM : Runtime} {id1 : Nat} {fr0 : Frame}
    {prefC : LC} {n1 : Nat} {retCs : List (Nat × ECert)}
    (hrb : c.retBody = some (prefC, n1, retCs)) (hchk : chkPostRetA st c cfn ms es post = true)
    (hRets : RetsOK cfn c.rets (c.rets.map retSpec)) (hnn : c.rets ≠ [])
    (hndR : (cfn.returns.map (·.name)).Nodup)
    (hSRel : SRel (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      { namedScope (preRetLinks c) cfn.returns with smallArr := c.assume.smallArraySlots } dM dM rM)
    (hloc : rM.locals = ozHoistLocals ctx.sender id1 fr0)
    (hdef : ∀ b ∈ cfn.returns, Frame.lookup? fr0 b.name = some (namedVal b.ty 0) ∧
      b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hConf : Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      { st with checked := true } c.assume) (hS : StorageAgrees world cs) :
    ∃ r, StmtEvals st.table ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList oracle st.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgreesE st.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  unfold chkPostRetA at hchk; rw [hrb] at hchk; dsimp only at hchk
  split at hchk <;> try cases hchk
  rename_i ts ss hcr; split at hchk <;> try cases hchk
  rename_i ces hl; split at hchk <;> try cases hchk
  rename_i o1 ho1; split at hchk <;> try cases hchk
  rename_i bs hbs
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hts, hft1⟩, hrv1⟩, _⟩, hretW⟩, hsh⟩, hle⟩, hb256⟩, hvar⟩ := hchk
  have hpref := chkList_sound hConf prefC ho1; rw [hft1, hrv1] at hpref
  have hexpr := (chkArgs_sound hConf hbs).widen hle
  have hRets' : RetsOK cfn c.rets ((c.rets.map fun ty => (retSpec ty).1).map (·, 0)) := by
    rw [retSpec_map_pair hsh]; exact hRets
  have hnn' : cfn.returns ≠ [] := by
    intro h; have := congrArg List.length hRets.2.1; simp [h] at this
    exact hnn (List.eq_nil_of_length_eq_zero this.symm)
  obtain ⟨last, hlast, hcv⟩ := Option.bind_eq_some_iff.mp hl
  rw [CV.captureReturn?_eq hcr, hts, split_last hlast, CV.returnValues?_eq hcv]
  rw [← List.take_append_drop n1 ms, List.append_assoc]
  exact postBody_agrees_captureRet hpref hexpr hSRel hloc hRets' hnn' hndR
    (fun b hb => ⟨(hretW b hb).1.1, (hretW b hb).1.2, not_mem_of_false (hretW b hb).2,
      (hdef b hb).2.1, (hdef b hb).2.2⟩)
    (fun b hb => hb256 b hb)
    (fun ce hce x hx => by have := hvar ce hce; rw [hx, CV.var?] at this; exact this) hS

private theorem chkPostRetA_sound {st : DStatic} {c : DFnCertA} {cfn : FunctionDef}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {cs : State}
    {ms : List MStmt} {es : List MExpr} {post : SolidCore.Solidity.Source.Stmt}
    {dM : DenoteState} {rM : Runtime} {id1 : Nat} {fr0 : Frame}
    (hchk : chkPostRetA st c cfn ms es post = true)
    (hRets : RetsOK cfn c.rets (c.rets.map retSpec)) (hnn : c.rets ≠ [])
    (hndR : (cfn.returns.map (·.name)).Nodup)
    (hM : MidOK ctx st.errs (preRetLinks c) dM rM.state fr0)
    (hloc : rM.locals = ozHoistLocals ctx.sender id1 fr0)
    (hnmL : ∀ l ∈ preRetLinks c, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1")
    (hdef : ∀ b ∈ cfn.returns, Frame.lookup? fr0 b.name = some (namedVal b.ty 0) ∧
      b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hConf : Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      { st with checked := true } c.assume)
    (hS : StorageAgrees world cs)
    (hT : c.assume.usesTime = true → ctx.blockEnv.timestamp = dM.world.blockTimestamp.val)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, SmallArraySlot dM.world s) :
    ∃ r, StmtEvals st.table ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world)
        (execStmtList oracle st.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgreesE st.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  have hSRel := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P)
    (table := st.table) (evs := st.evs) (ut := c.assume.usesTime) hM hloc hnmL hdef hT
    c.assume.smallArraySlots hSA
  cases hrb : c.retBody with
  | none =>
      unfold chkPostRetA at hchk; rw [hrb] at hchk; dsimp only at hchk
      cases ho : chkStmt { st with checked := true } c.assume
          { namedScope (preRetLinks c) cfn.returns with smallArr := c.assume.smallArraySlots }
          (.entry (c.rets.map retSpec)) c.body ms post with
      | none => simp [ho] at hchk
      | some o =>
          simp only [ho] at hchk
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hchk
          obtain ⟨⟨hrv, hd⟩, hft⟩ := hchk
          have hok := chkStmt_sound hConf c.body ho; rw [hrv] at hok
          exact postBody_agrees_named hok hd hSRel hloc
            ⟨hRets, fun h => by rcases hft with h' | h' <;> [exact absurd h (by simp [h']); exact h']⟩
            (fun b hb => ⟨(hdef b hb).2.1, (hdef b hb).2.2⟩) hS
  | some p =>
      exact chkPostRetA_capture_sound hrb hchk hRets hnn hndR hSRel hloc hdef hConf hS

private theorem preRetLinks_ok {c : DFnCertA} {cfn : FunctionDef} {ws : List Nat}
    {bindings bs1 : Env} (hpar : paramsOKA c.params cfn.params = true)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧
      b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpre : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false)
    (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets)
    (hnmP : ∀ l ∈ c.params, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1" ∧ isOzModTemp l.m = false)
    (hin : ∀ r ∈ c.preRets, lookupValue bs1 r = 0)
    (hout : ∀ x, x ∉ c.preRets → lookupValue bs1 x = lookupValue bindings x) :
    (∀ l ∈ preRetLinks c,
      Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
        some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false) ∧
    (∀ l ∈ preRetLinks c, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") := by
  have hndP := (List.nodup_append.mp hnd).1
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true :=
    List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  refine ⟨fun l hl => ?_, fun l hl => ?_⟩
  · rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar hArgs hndP l hl
      rw [hout l.m (hdisjP l hl)]; exact ⟨h1, h2, (hnmP l hl).2.2⟩
    · simp only [List.mem_map] at hl; obtain ⟨r, hr, rfl⟩ := hl
      obtain ⟨b, hb, rfl, hnf⟩ := hpre r hr
      have hdef := lookup_default (ws := ws) hRets hnd hsr hb
      rw [hin b.name hr]
      exact ⟨by simpa [LocalLink.val, namedVal_word hnf] using hdef, by simp, (hretAll b hb).2.2.2⟩
  · rcases List.mem_append.mp hl with hl | hl
    · exact ⟨(hnmP l hl).1, (hnmP l hl).2.1⟩
    · simp only [List.mem_map] at hl; obtain ⟨r, hr, rfl⟩ := hl
      obtain ⟨b, hb, rfl, _⟩ := hpre r hr
      exact ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩

private structure DirectAEnv (st : DStatic) (c : DFnCertA) (body : List MStmt) (cfn : FunctionDef)
    (amSlot gas : Nat) (rawField nAM nAuth nCC : String) (oracle : DenoteOracle) (ctx : Context)
    (world : Verity.ContractState) (bindings : Env) (imm : String → Verity.Core.Uint256)
    (cs : State) (ws : List Nat)
    (A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) (ans : Answerer)
    (decl : ErrorDecl) : Type where
  T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC
  hSlice : c.slice body = ozModSlice amSlot rawField
  hraw : RawField st.fields rawField
  hS : StorageAgrees world cs
  hWF : StorageMap.WF cs.storage
  hEnv : EnvAgrees world ctx
  hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws
  hCdA : CalldataAgrees world ctx
  hwr : WorldRel ctx.self world (snapshotWorld ctx cs)
  hCorr : EnvCorr ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl
  hefields : decl.fields = [Ty.address]
  hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" =
    some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] }
  hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩]
  hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816
  hmemLim : ctx.memoryAllocationLimit? = none
  hns : ctx.selfDispatch? = none
  hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit

private theorem directCertA_void_sound {st : DStatic} {c : DFnCertA} {body rest : List MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List SolidCore.Solidity.Source.Stmt} {post : SolidCore.Solidity.Source.Stmt}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (E : DirectAEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hpreE : c.preRets = []) (hret : cfn.returns = []) (hnd : (cfn.params.map (·.name)).Nodup)
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true)
    (hchk : ((chkStmt { st with checked := true } c.assume
      { locals := c.params, smallArr := c.assume.smallArraySlots } (.entry []) c.body
      ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hok : ∀ sM : State, StmtOK (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime)
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (c.post body) post := fun sM => by
    have hB := chkStmt_sound (hConf sM) c.body ho; rw [hrv] at hB
    have hr : c.rest body = rest := by rw [DFnCertA.rest, chkPrologue_eq hp, List.drop_left]
    simpa only [DFnCertA.post, hr, hpreE, List.length_nil, List.drop_zero] using hB
  have hmod := E.hSlice ▸ postPrologue_modAgrees_gen (oracle := oracle) (gas := gas) (imm := imm)
    (bindings := bindings) (ls := c.params) (bs1 := bindings) E.T E.hraw
    (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
    E.hS E.hWF E.hEnv E.hCdA E.hwr E.hCorr E.hEvA E.hedecl E.hefields E.hUnauthCore E.hUnauthModel E.hErrSel E.hmemLim E.hns E.hRange
  rw [body_splitA hp hpreE hk hl]
  exact restricted_agrees E.T.modT hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd)
    hAcc hFrame hret hmod hok (fun l hl => (hnm l hl).1) E.hS hT
    (fun dM hsl s hs => hSA s hs bindings dM hsl)

private theorem directCertA_ret_sound {st : DStatic} {c : DFnCertA} {body rest rest1 : List MStmt}
    {es : List MExpr} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List SolidCore.Solidity.Source.Stmt} {post : SolidCore.Solidity.Source.Stmt}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (E : DirectAEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hpr : chkPreRets c.preRets rest = some rest1) (hl : (rest1.getLast? >>= MSV.returnValues?) = some es)
    (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hretsNE : c.rets ≠ []) (hk : c.slLen < rest1.length) (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpreAll : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false)
    (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets) (hpostC : chkPostRetA st c cfn ((rest1.drop c.slLen).dropLast) es post = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with
      world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinks_ok hpar E.hArgs hRets hnd hretAll hpreAll hdisjP
    (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hmod := E.hSlice ▸ postPrologue_modAgrees_gen (oracle := oracle) (gas := gas) (imm := imm)
    (bindings := bindings) (ls := preRetLinks c) (bs1 := bs1) E.T E.hraw hLks E.hS E.hWF E.hEnv
    E.hCdA E.hwr E.hCorr E.hEvA E.hedecl E.hefields E.hUnauthCore E.hUnauthModel E.hErrSel E.hmemLim E.hns E.hRange
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true :=
    List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (c.rest body).drop c.preRets.length = rest1 := by
    rw [DFnCertA.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts]
  have hpostC' : chkPostRetA st c cfn (c.post body) es post = true := by simpa only [DFnCertA.post, hr] using hpostC
  rw [body_splitRet hp hpr hk hl]
  exact restricted_agrees_post E.T.modT hpro' hbody (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1)
    hAcc hFrame hmod (fun dM rM id1 hsl hM hts hloc => chkPostRetA_sound hpostC' hRets hretsNE (List.nodup_append.mp hnd).2.1
      hM hloc hnmL (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩)
      (hConf rM.state) E.hS (fun ht => by rw [hts]; exact hT ht) (fun s hs => hSA s hs bs1 dM hsl)) E.hS

/-- **Soundness of the `restricted` entry checker (void and non-void, 100% self-contained:
    zero `ModAgrees` or `KeepsWF` obligations).** -/
theorem directCertA_sound {st : DStatic} {c : DFnCertA} {body : List MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnA st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = st.P.storageFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK) (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s := by intro _ h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have E : DirectAEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hArgs, hCdA, hwr, hCorr, hEvA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, hRange⟩
  unfold chkFnA at hc; split at hc; swap; exact absurd hc Bool.false_ne_true
  rename_i rest cls nMS nMD nCheck post hp hb
  simp only [Bool.and_eq_true, chkFnABase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun sM =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun ib hib => by rw [List.isEmpty_iff.mp himm] at hib; cases hib), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨⟨hpreE, _⟩, hret⟩, hnd⟩, hk⟩, hl⟩, hchk⟩ := hbranch
            exact directCertA_void_sound E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hchk hT hSA
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch; split at hbranch; · exact absurd hbranch Bool.false_ne_true
             rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
             rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
             obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
             exact directCertA_ret_sound E hp hpr hl (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf (by intro h; simp [h] at hre) hk (retsOKB_sound hrok) hnd (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩) (fun l hl => not_mem_of_false (hdisjP l hl)) hpostC hT hSA

end VeritySolidCore.Direct.Bytes
