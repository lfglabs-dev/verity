-- Generic library content. See README.md, section "Model copy links (v6)".
import VscExt.EntryW
import VscExt.EntryFW
import VscExt.EntryYLogs

/-!
# Logs-carrying `restricted` entry theorems with a v6 body (`VscExt.EntryWLogs`)

Generated from `VscExt.EntryZLogs` by renaming (`StZ` → `StW`, `…AZ` → `…AW`); the log lemmas
(`restricted_agrees_postE_logs`, `postBody_agreesE_*_logs`, `DirectAgreesL`) are reused.
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

open private body_splitAE body_splitRetAE noAlias_ozHoist midSRelEA preRetLinksE_ok
  from VeritySolidCore.Direct.Bytes.CertModESound

set_option autoImplicit false

theorem directCertAW_void_sound_logs {st : DStatic} {c : DFnCertAE} {y : StW} {body rest : List Bytes.MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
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
    (hchk : ((chkStW { st with checked := true } c.assume c.noAlias
      { locals := c.params, smallArr := c.assume.smallArraySlots }
      yulMemoryCallRangeLimit [] (.entry []) y ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans := by
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hr : c.rest body = rest := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left]
  have hmod := postPrologue_modAgreesY (ls := c.params) (bs1 := bindings) E
    (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
  rw [body_splitAE hp hpreE hk hl]
  refine restricted_agrees_postE_logs E.T hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd) hAcc hFrame hmod
    E.hmemLim E.hns E.hedecl E.hefields E.hEnv E.hS ?_
  intro dM rM id1 hsl hM hExt hts hev hloc
  have hB := chkStW_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (modeOK_entry _ _) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime)
      A gas ans o.keepE yulMemoryCallRangeLimit o.cap c.noAlias []
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (c.post body) post := by
    simpa only [DFnCertAE.post, hr, hpreE, List.length_nil, List.drop_zero] using hB
  have hR0 := midSRel (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) (cb := false) hM hloc (fun l hl => (hnm l hl).1)
    (fun ht => by rw [hts]; exact hT ht) (fun h => by cases h) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  have hna : NoStorageAliasIn (fun x => c.noAlias.contains x = true) rM.locals := by
    rw [hloc]; exact noAlias_ozHoist (rets := cfn.returns) (by simp [hret])
  exact postBody_agreesE_void_logs hB' (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 hna) hret E.hS hev

theorem directCertAW_ret_sound_logs {st : DStatic} {c : DFnCertAE} {y : StW} {body rest rest1 : List Bytes.MStmt}
    {es : List Bytes.MExpr} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    {decl : ErrorDecl} {o : OutE}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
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
    (ho : chkStW { st with checked := true } c.assume c.noAlias { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots }
      yulMemoryCallRangeLimit [] (.entry (c.rets.map retSpec)) y ((rest1.drop c.slLen).dropLast) post = some o)
    (hrv : o.rv = false) (hd : declsOf post = []) (hft : o.ft = true → namedLinksB o.S cfn.returns es (c.rets.map retSpec) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans := by
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinksE_ok hpar E.hArgs hRets hnd hretAll hpreAll hdisjP (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true := List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (c.rest body).drop c.preRets.length = rest1 := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts]
  rw [body_splitRetAE hp hpr hk hl]
  refine restricted_agrees_postE_logs E.T hpro' hbody
    (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1) hAcc hFrame (postPrologue_modAgreesY (ls := preRetLinksE c) (bs1 := bs1) E hLks)
    E.hmemLim E.hns E.hedecl E.hefields E.hEnv E.hS ?_
  intro dM rM id1 hsl hM hExt hts hev hloc
  have hB := chkStW_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (modeOK_entry _ _) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE yulMemoryCallRangeLimit o.cap c.noAlias []
      { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry (c.rets.map retSpec)) (c.post body) post := by
    simpa only [DFnCertAE.post, hr] using hB
  have hR0 := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) hM hloc hnmL (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩)
    (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  exact postBody_agreesE_named_logs hB' hd (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist hsr))
    hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS hev

theorem directCertAW_ret_branch_logs {st : DStatic} {c : DFnCertAE} {y : StW} {body rest : List Bytes.MStmt}
    {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String} {cls : List CStmt}
    {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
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
          match chkStW { st with checked := true } c.assume c.noAlias
            { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots }
            yulMemoryCallRangeLimit [] (.entry specs) y ((rest1.drop c.slLen).dropLast) post with
          | none => false
          | some o => !o.rv && (declsOf post).isEmpty && (!o.ft || namedLinksB o.S cfn.returns es specs)) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx)
    (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans := by
  split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
  obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
  split at hpostC; · exact absurd hpostC Bool.false_ne_true
  rename_i o ho; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpostC
  exact directCertAW_ret_sound_logs E hp hpr hl hbody hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd
    (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩)
    (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2
    (fun h => by rcases hpostC.2 with h' | h' <;> [exact absurd h (by simp [h']); exact h']) hT hSAe hVF hSE

/-- **`LogsAgree`-preserving soundness of the v6 `restricted` entry checker.** Same premises as
    `VscExt.directCertAW_sound`; the conclusion adds `LogsAgree` (full `ResultAgrees`). -/
theorem directCertAW_sound_logs {st : DStatic} {c : DFnCertAW} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAW st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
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
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans := by
  have E : EnvAY st c.toAE body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hImmL, hArgs, hCdA, hwr, hCorr, hEvA, hTxA, hCode256, hCodeA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, hRange⟩
  unfold chkFnAW at hc; rw [Bool.and_eq_true] at hc; obtain ⟨hSAb, hc⟩ := hc
  have hSAe : c.assume.smallArraySlots = [] := List.isEmpty_iff.mp hSAb
  unfold chkFnAWCore at hc; split at hc; swap; exact absurd hc Bool.false_ne_true
  rename_i rest cls nMS nMD nCheck post hp hb
  simp only [Bool.and_eq_true, chkFnAEBase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun sM =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun ib hib => by rw [show c.assume.imms = [] from List.isEmpty_iff.mp himm] at hib; cases hib), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨hpreE, hret⟩, hnd⟩, hk⟩, hl⟩, hchk⟩ := hbranch
            exact directCertAW_void_sound_logs E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hchk hT hSAe hVF hSE
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch
             exact directCertAW_ret_branch_logs E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hbranch hT hSAe hVF hSE

/-! ## Declared error widths at the `restricted` entry -/

/-- **`chkFnAW` with the declared-error-width check** (`errWidthsOK`): a `(uint8, uint256)` error
    assumed at the generic `[256, 256]` widths is rejected here. -/
def chkFnAWW (st : DStatic) (c : DFnCertAW) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  errWidthsOK st.errs c.assume && chkFnAW st c body cfn

theorem chkFnAWW_base {st : DStatic} {c : DFnCertAW} {body : List Bytes.MStmt} {cfn : FunctionDef}
    (hc : chkFnAWW st c body cfn = true) : chkFnAW st c body cfn = true := by
  unfold chkFnAWW at hc; rw [Bool.and_eq_true] at hc; exact hc.2

/-- `directCertAW_sound` for `chkFnAWW`. -/
theorem directCertAWW_sound {st : DStatic} {c : DFnCertAW} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAWW st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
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
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans :=
  directCertAW_sound (chkFnAWW_base hc) T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr hCorr hEvA hTxA hCode256 hCodeA hK hE hErr hEv hSub hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange hT hWK hAK hVF hSE

/-- `directCertAW_sound_logs` for `chkFnAWW`. -/
theorem directCertAWW_sound_logs {st : DStatic} {c : DFnCertAW} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAWW st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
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
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans :=
  directCertAW_sound_logs (chkFnAWW_base hc) T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr hCorr hEvA hTxA hCode256 hCodeA hK hE hErr hEv hSub hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange hT hWK hAK hVF hSE

end VscExt
