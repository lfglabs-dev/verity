import VeritySolidCore.Direct.Bytes.CertModE
import VeritySolidCore.Direct.Bytes.CertModSound
import VeritySolidCore.Direct.Bytes.CertFnESound

/-!
# Soundness of `restricted` + external-call certificates (`CertModESound`)

`directCertAE_sound`: an accepted `DFnCertAE` (void or returning scalar/`fixedBytes` values)
whose model modifier slice matches `ozModSlice amSlot rawField` proves `DirectAgreesE` for
every caller, storage, argument words, and correlated external adversary/answerer pair,
composing `ozModSlice_modAgrees` (`restricted_agrees_postE`) with `chkStmtE_sound`.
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

private theorem body_splitAE {c : DFnCertAE} {body rest : List MStmt}
    (hp : chkPrologue (some c.guards) true body = some rest) (hpr : c.preRets = [])
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true) :
    body = prologueOf (some c.guards) true ++ (c.slice body ++ (c.post body ++ [.stop])) := by
  have hb := chkPrologue_eq hp
  have hr : c.rest body = rest := by rw [DFnCertAE.rest, hb, List.drop_left]
  simp only [DFnCertAE.slice, DFnCertAE.post, hr, hpr, List.length_nil, List.drop_zero]
  conv_lhs => rw [hb, split_restA hk hl]

private theorem body_splitRetAE {c : DFnCertAE} {body rest rest1 : List MStmt} {es : List MExpr}
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hpr : chkPreRets c.preRets rest = some rest1)
    (hk : c.slLen < rest1.length) (hl : (rest1.getLast? >>= MSV.returnValues?) = some es) :
    body = (prologueOf (some c.guards) true ++ preRetStmts c.preRets) ++
      (c.slice body ++ (c.post body ++ [.returnValues es])) := by
  have hb := chkPrologue_eq hp
  have hre := chkPreRets_eq hpr
  have hr : (c.rest body).drop c.preRets.length = rest1 := by
    rw [DFnCertAE.rest, hb, List.drop_left, hre]
    simpa [preRetStmts] using List.drop_left (l₁ := preRetStmts c.preRets) (l₂ := rest1)
  simp only [DFnCertAE.slice, DFnCertAE.post, hr]
  conv_lhs => rw [hb, hre, split_restRet hk hl, ← List.append_assoc]

/-! ## Building `SRelEA` at the post-modifier mid state -/

private theorem noAlias_ozHoist {noAlias : List String} {sender id1 : Nat}
    {ps rets : List BindingDecl} {ws : List Nat}
    (hrets : rets.all (fun b => !b.isStorageRef) = true) :
    NoStorageAliasIn (fun x => noAlias.contains x = true)
      (ozHoistLocals sender id1 (bindFrame ps ws ++ rets.map BindingDecl.defaultBinding)) := by
  intro f hf kv hkv _
  simp only [ozHoistLocals, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> trivial
  · cases hkv
  · cases hkv
  · rcases List.mem_append.mp hkv with h1 | h2
    · simp only [bindFrame, List.mem_map] at h1; rcases h1 with ⟨_, _, rfl⟩; trivial
    · simp only [List.mem_map] at h2; rcases h2 with ⟨b, hb, rfl⟩
      have hns : b.isStorageRef = false := by
        have := (List.all_eq_true.mp hrets) b hb; simp only [Bool.not_eq_true'] at this; exact this
      unfold BindingDecl.defaultBinding; simp only [hns, Bool.false_eq_true, ↓reduceIte]
      cases b.ty <;> simp [Ty.defaultValue, NotStorageRefVal]

private theorem midSRelEA {X : DCtx} {A : Adv} {gas : Nat} {noAlias : List String}
    {S : DScope} {ls : List LocalLink} {d1 dM : DenoteState} {rM : Runtime} {fr0 : Frame}
    (hR : SRel X S dM dM rM) (hM : MidOK X.ctx X.errs ls dM rM.state fr0)
    (hExt : MidExtOK X.ctx d1 dM rM.state)
    (hadv1 : d1.byteCallAdversary = some A) (hgas1 : d1.byteCallGas = some gas)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hCode1 : ∀ b, (d1.world.accountWorld b).code.length < 2 ^ 256)
    (hna : NoStorageAliasIn (fun x => noAlias.contains x = true) rM.locals) :
    SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S dM dM rM :=
  ⟨⟨hR, hM.wf, hExt.wr,
    fun hnone => by have := hExt.envSome; simp [hnone] at this,
    hExt.adv.trans hadv1, hExt.gasEq.trans hgas1, hExt.coh,
    ⟨by have := hExt.fmp.1; omega, hExt.fmp.2⟩⟩,
   nofun, hna, hExt.codeStep A hadv1 hCodeA hCode1⟩

/-! ## Post-modifier `StmtOKAE` finalization -/

private theorem postBody_agreesE_void {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {keepE : Bool} {cap' : Nat} {noAlias : List String} {S S' : DScope} {ft : Bool}
    {ms : List MStmt} {post : CStmt} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {dM : DenoteState} {rM : Runtime}
    (hok : StmtOKAE X A gas ans keepE yulMemoryCallRangeLimit cap' noAlias [] S S' ft false (.entry []) ms post)
    (hR : SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S dM dM rM)
    (hret : cfn.returns = []) (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.stop])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_append]
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
    · simp [execStmtList, execStmt, finishFrame]
    · rw [callBodyResult_popScope3_normal hret]
      exact ⟨rfl, by simp [hret]; rfl, ho.2.1.storage⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, _⟩ := ho
    cases cws with
    | nil =>
        refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
        · cases mws with
          | nil => simp [finishFrame, hstop, hw]
          | cons _ _ => simp [WordsMatch] at hm
        · simp only [List.map_nil, callBodyResult_popScope3_returned hret]
          exact ⟨rfl, by simp [hret]; rfl, hsto⟩
    | cons _ _ => simp [WordsMatch] at hm
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩
    rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho, storageAgrees_begin hS0⟩

private theorem postBody_agreesE_named {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {keepE : Bool} {cap' : Nat} {noAlias : List String} {S0 S' : DScope} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {ms : List MStmt} {es : List MExpr}
    {post : CStmt} {cfn : FunctionDef} {cs : State} {world : Verity.ContractState}
    {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hok : StmtOKAE X A gas ans keepE yulMemoryCallRangeLimit cap' noAlias [] S0 S' ft false (.entry rets) ms post)
    (hd : declsOf post = [])
    (hR : SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S0 dM dM rM)
    (hloc : rM.locals = ozHoistLocals c id1 fr0)
    (hend : EndN S' ft cfn es tys rets)
    (hretNm : ∀ b ∈ cfn.returns, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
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

/-! ## Modifier discharge + `directCertAE_sound` -/

private structure DirectAEEnv (st : DStatic) (c : DFnCertAE) (body : List MStmt) (cfn : FunctionDef)
    (amSlot gas : Nat) (rawField nAM nAuth nCC : String) (oracle : DenoteOracle) (ctx : Context)
    (world : Verity.ContractState) (bindings : Env) (imm : String → Verity.Core.Uint256)
    (cs : State) (ws : List Nat) (A : Adv) (ans : Answerer) (decl : ErrorDecl) : Type where
  T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC
  hSlice : c.slice body = ozModSlice amSlot rawField
  hraw : RawField st.fields rawField
  hS : StorageAgrees world cs
  hWF : StorageMap.WF cs.storage
  hEnv : EnvAgrees world ctx
  hImmL : ctx.immutableFields = st.P.immutableFields
  hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws
  hCdA : CalldataAgrees world ctx
  hwr : WorldRel ctx.self world (snapshotWorld ctx cs)
  hCorr : EnvCorr ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hTxA : AdversaryPreservesTxEnv A
  hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256
  hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
    ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256
  hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl
  hefields : decl.fields = [Ty.address]
  hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" =
    some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] }
  hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩]
  hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816
  hmemLim : ctx.memoryAllocationLimit? = none
  hns : ctx.selfDispatch? = none
  hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit

private theorem postPrologue_modAgreesE {st : DStatic} {c : DFnCertAE} {body : List MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {ls : List LocalLink}
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings bs1 : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    {decl : ErrorDecl}
    (E : DirectAEEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hLks : ∀ l ∈ ls, Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
      some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false) :
    let d1 := { initState st.errs world bindings ⟨some A, some gas⟩ imm with
      world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
    let fr0 := bindFrame cfn.params ws ++ cfn.returnDefaultBindings
    ModAgrees oracle st.fields st.errs st.P ans st.table ctx E.T.modT.fnCheck.body
      (c.slice body) ls d1 (entryRuntime ctx cs fr0) fr0 := by
  intro d1 fr0
  have hS1 : StorageAgrees d1.world (entryRuntime ctx cs fr0).state := fun s hs => by
    simpa [d1, initState, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory,
      entryRuntime, State.loadSlot] using storageAgrees_begin E.hS s hs
  have hwr1 : WorldRel ctx.self d1.world (snapshotWorld ctx (entryRuntime ctx cs fr0).state) :=
    worldRel_writePhysicalMemoryValue (worldRel_beginTransaction (worldRel_entryRuntime E.hS E.hWF E.hwr))
  have hCd1 : CalldataAgrees d1.world ctx :=
    let h := calldataAgrees_beginTransaction E.hCdA; ⟨h.size, h.bytes, h.zeroPast, h.small⟩
  have hE1 : EnvAgrees d1.world ctx :=
    let h := envAgrees_beginTransaction E.hEnv; ⟨h.sender, h.value, h.self, h.checked⟩
  rw [E.hSlice]
  exact ozModSlice_modAgrees E.T E.hraw (coherent_install _ _) (memAllocInv_init _) rfl rfl
    E.hCorr E.hEvA hS1 hwr1 hCd1 rfl hE1 rfl rfl hLks E.hedecl E.hefields E.hUnauthCore
    E.hUnauthModel E.hErrSel E.hmemLim E.hns rfl E.hRange

private theorem preRetLinksE_ok {c : DFnCertAE} {cfn : FunctionDef} {ws : List Nat}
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
    (∀ l ∈ preRetLinksE c,
      Frame.lookup? (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) l.c =
        some (l.val (lookupValue bs1 l.m)) ∧ lookupValue bs1 l.m < 2 ^ l.bits ∧ isOzModTemp l.m = false) ∧
    (∀ l ∈ preRetLinksE c, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") := by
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

private theorem directCertAE_void_sound {st : DStatic} {c : DFnCertAE} {body rest : List MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : DirectAEEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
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
    (hchk : ((chkStmtE { st with checked := true } c.assume c.noAlias
      { locals := c.params, smallArr := c.assume.smallArraySlots }
      yulMemoryCallRangeLimit [] (.entry []) c.body ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hr : c.rest body = rest := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left]
  have hmod := postPrologue_modAgreesE (ls := c.params) (bs1 := bindings) E
    (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
  rw [body_splitAE hp hpreE hk hl]
  refine restricted_agrees_postE E.T.modT hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd) hAcc hFrame hmod ?_ E.hS
  intro dM rM id1 hsl hM hExt hts hloc
  have hB := chkStmtE_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ c.body hVF hSE (modeOK_entry _ _) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      A gas ans o.keepE yulMemoryCallRangeLimit o.cap c.noAlias []
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (c.post body) post := by
    simpa only [DFnCertAE.post, hr, hpreE, List.length_nil, List.drop_zero] using hB
  have hR0 := midSRel (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) (cb := false) hM hloc (fun l hl => (hnm l hl).1)
    (fun ht => by rw [hts]; exact hT ht) (fun h => by cases h) c.assume.smallArraySlots (fun s hs => hSA s hs bindings dM hsl)
  have hna : NoStorageAliasIn (fun x => c.noAlias.contains x = true) rM.locals := by
    rw [hloc]; exact noAlias_ozHoist (rets := cfn.returns) (by simp [hret])
  exact postBody_agreesE_void hB' (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 hna) hret E.hS

private theorem directCertAE_ret_sound {st : DStatic} {c : DFnCertAE} {body rest rest1 : List MStmt}
    {es : List MExpr} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    {decl : ErrorDecl} {o : OutE}
    (E : DirectAEEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest) (hpr : chkPreRets c.preRets rest = some rest1)
    (hl : (rest1.getLast? >>= MSV.returnValues?) = some es) (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm) (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hk : c.slLen < rest1.length) (hRets : RetsOK cfn c.rets (c.rets.map retSpec))
    (hnd : (cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup)
    (hretAll : ∀ b ∈ cfn.returns, b.isStorageRef = false ∧ b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1" ∧ isOzModTemp b.name = false)
    (hpreAll : ∀ r ∈ c.preRets, ∃ b ∈ cfn.returns, b.name = r ∧ isFixedBytesTy b.ty = false) (hdisjP : ∀ l ∈ c.params, l.m ∉ c.preRets)
    (ho : chkStmtE { st with checked := true } c.assume c.noAlias { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots }
      yulMemoryCallRangeLimit [] (.entry (c.rets.map retSpec)) c.body ((rest1.drop c.slLen).dropLast) post = some o)
    (hrv : o.rv = false) (hd : declsOf post = []) (hft : o.ft = true → namedLinksB o.S cfn.returns es (c.rets.map retSpec) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinksE_ok hpar E.hArgs hRets hnd hretAll hpreAll hdisjP (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true := List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (c.rest body).drop c.preRets.length = rest1 := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts]
  rw [body_splitRetAE hp hpr hk hl]
  refine restricted_agrees_postE E.T.modT hpro' hbody
    (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1) hAcc hFrame (postPrologue_modAgreesE (ls := preRetLinksE c) (bs1 := bs1) E hLks) ?_ E.hS
  intro dM rM id1 hsl hM hExt hts hloc
  have hB := chkStmtE_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ c.body hVF hSE (modeOK_entry _ _) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE yulMemoryCallRangeLimit o.cap c.noAlias []
      { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry (c.rets.map retSpec)) (c.post body) post := by
    simpa only [DFnCertAE.post, hr] using hB
  have hR0 := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) hM hloc hnmL (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩)
    (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => hSA s hs bs1 dM hsl)
  exact postBody_agreesE_named hB' hd (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist hsr))
    hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS

private theorem directCertAE_ret_branch {st : DStatic} {c : DFnCertAE} {body rest : List MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {cls : List CStmt}
    {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : DirectAEEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hp : chkPrologue (some c.guards) true body = some rest)
    (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
      (prologueOf (some c.guards) true) = .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with
        world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true)
    (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hbranch : (match chkPreRets c.preRets rest with
      | none => false
      | some rest1 => match rest1.getLast? >>= MSV.returnValues? with
        | none => false
        | some es =>
          let specs := c.rets.map retSpec
          decide (c.slLen < rest1.length) && retsOKB cfn.returns c.rets &&
          decide ((cfn.params.map (·.name) ++ cfn.returns.map (·.name)).Nodup) &&
          cfn.returns.all (fun b => !b.isStorageRef && b.name != "_sol_hoist_0" && b.name != "_sol_hoist_1" && !isOzModTemp b.name) &&
          c.preRets.all (fun r => cfn.returns.any (fun b => b.name == r && !isFixedBytesTy b.ty)) &&
          c.params.all (fun l => !c.preRets.contains l.m) &&
          match chkStmtE { st with checked := true } c.assume c.noAlias
            { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots }
            yulMemoryCallRangeLimit [] (.entry specs) c.body ((rest1.drop c.slLen).dropLast) post with
          | none => false
          | some o => !o.rv && (declsOf post).isEmpty && (!o.ft || namedLinksB o.S cfn.returns es specs)) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSA : ∀ s ∈ c.assume.smallArraySlots, ∀ bs1 dM, execStmtList oracle st.fields
      { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128, bindings := bs1 }
      (c.slice body) = .continue dM → SmallArraySlot dM.world s)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
  obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
  split at hpostC; · exact absurd hpostC Bool.false_ne_true
  rename_i o ho; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpostC
  exact directCertAE_ret_sound E hp hpr hl hbody hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd
    (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩)
    (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2
    (fun h => by rcases hpostC.2 with h' | h' <;> [exact absurd h (by simp [h']); exact h']) hT hSA hVF hSE

/-- **Soundness of the `restricted` + external-call entry checker (`directCertAE_sound`).** -/
theorem directCertAE_sound {st : DStatic} {c : DFnCertAE} {body : List MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAE st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws)
    (hCdA : CalldataAgrees world ctx) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) → ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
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
      (c.slice body) = .continue dM → SmallArraySlot dM.world s := by intro _ h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have E : DirectAEEnv st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hImmL, hArgs, hCdA, hwr, hCorr, hEvA, hTxA, hCode256, hCodeA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, hRange⟩
  unfold chkFnAE at hc; split at hc; swap; exact absurd hc Bool.false_ne_true
  rename_i rest cls nMS nMD nCheck post hp hb
  simp only [Bool.and_eq_true, chkFnAEBase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun sM =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun ib hib => by rw [List.isEmpty_iff.mp himm] at hib; cases hib), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨hpreE, hret⟩, hnd⟩, hk⟩, hl⟩, hchk⟩ := hbranch
            exact directCertAE_void_sound E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hchk hT hSA hVF hSE
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch
             exact directCertAE_ret_branch E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hbranch hT hSA hVF hSE

end VeritySolidCore.Direct.Bytes
