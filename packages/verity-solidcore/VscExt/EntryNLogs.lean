-- Generic library content. See README.md, section "v8 layer".
import VscExt.EntryN
import VscExt.EntryFN
import VscExt.EntryMLogs

/-!
# Logs-carrying `restricted` entry theorems with a v8 body (`VscExt.EntryNLogs`)

The v8 `restricted` entry theorems (`VscExt.EntryN`) lifted to `DirectAgreesL` (full `ResultAgrees`,
including `LogsAgree`), providing `directCertAN_sound_logs` and `directCertANW_sound_logs`.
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

private theorem postBody_agreesE_void_logs_cap {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S S' : DScope} {ft : Bool}
    {ms : List Bytes.MStmt} {post : CStmt} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {dM : DenoteState} {rM : Runtime}
    (hok : StmtOKAE X A gas ans keepE cap cap' noAlias [] S S' ft false (.entry []) ms post)
    (hR : SRelEA X A gas cap noAlias [] S dM dM rM)
    (hret : cfn.returns = []) (hS0 : StorageAgrees world cs) (hev0 : X.ev0 = cs.events) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.stop])) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events fr
        (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
  refine ⟨r, hr, ?_⟩; rw [execStmtList_append]
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    refine ⟨⟨true, [], d'.world⟩, by simp [execStmtList, execStmt, finishFrame], ?_⟩
    rw [callBodyResult_popScope3_normal hret]; exact ⟨rfl, by simp [hret]; rfl, ho.2.1.storage, hev0 ▸ ho.2.1.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    cases cws with
    | nil =>
        refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
        · cases mws with | nil => simp [finishFrame, hstop, hw] | cons _ _ => simp [WordsMatch] at hm
        · simp only [List.map_nil, callBodyResult_popScope3_returned hret]; exact ⟨rfl, by simp [hret]; rfl, hsto, hev0 ▸ hlog⟩
    | cons _ _ => simp [WordsMatch] at hm
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩; rw [callBodyResult_popScope3_reverted]; exact ⟨rfl, ho, storageAgrees_begin hS0, logsAgree_nil _ _ _⟩

private theorem postBody_agreesE_named_logs_cap {X : DCtx} {A : Adv} {gas cap cap' : Nat} {ans : Answerer}
    {keepE : Bool} {noAlias : List String} {S0 S' : DScope} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {ms : List Bytes.MStmt} {es : List Bytes.MExpr}
    {post : CStmt} {cfn : FunctionDef} {cs : State} {world : Verity.ContractState}
    {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hok : StmtOKAE X A gas ans keepE cap cap' noAlias [] S0 S' ft false (.entry rets) ms post)
    (hd : declsOf post = []) (hR : SRelEA X A gas cap noAlias [] S0 dM dM rM)
    (hloc : rM.locals = ozHoistLocals c id1 fr0) (hend : EndN S' ft cfn es tys rets)
    (hretNm : ∀ b ∈ cfn.returns, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hS0 : StorageAgrees world cs) (hev0 : X.ev0 = cs.events) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events fr
        (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ⟨ho, h1⟩, h2⟩ := hok dM dM rM hR
  clear h1 h2
  refine ⟨r, hr, ?_⟩; rw [execStmtList_append]; rw [hd] at ho
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    obtain ⟨hft, hR', hSh⟩ := ho; obtain ⟨mws, cws, hws, hm, hn⟩ := namedLinks_sound hR' (hend.2 hft)
    have hSh' : Shape [] (ozHoistLocals c id1 fr0) rt'.locals := hloc ▸ hSh
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.returnValues es]) = _
      rw [execStmtList_singleton, exec_returnValues hws, wordNormalize_fit hend.1 hm]; simp [finishFrame]
    · change ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events _ (some (cfn.callBodyResult cs (.normal rt'.popScope.popScope.popScope)))
      rw [callBodyResult_named hend.1 hm (namedVals_popScope3 hSh' hn hretNm)]; exact ⟨rfl, encodeValues_match hend.1 hm, hR'.storage, hev0 ▸ hR'.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    change ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events _ (some (cfn.callBodyResult cs (.returned rt'.popScope.popScope.popScope (cws.map Value.word))))
    rw [callBodyResult_ret hend.1 hm]; exact ⟨rfl, encodeValues_match hend.1 hm, hsto, hev0 ▸ hlog⟩
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩; rw [callBodyResult_popScope3_reverted]; exact ⟨rfl, ho, storageAgrees_begin hS0, logsAgree_nil _ _ _⟩

theorem directCertAN_void_sound_logs {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest : List Bytes.MStmt} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
    (hp : chkPrologue (some c.guards) true body = some rest) (hbody : cfn.body = ozModBody cls c.nMS c.nMD c.nCheck post)
    (hcl : ∀ s ∈ cls, cleanOKB c.params s = true) (hpar : paramsOKA c.params cfn.params = true)
    (hpro : execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm) (prologueOf (some c.guards) true) =
      .continue { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 })
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings))
    (hnm : ∀ l ∈ c.params, (l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1") ∧ isOzModTemp l.m = false)
    (hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume)
    (hpreE : c.preRets = []) (hret : cfn.returns = []) (hnd : (cfn.params.map (·.name)).Nodup)
    (hk : c.slLen < rest.length) (hl : rest.getLast?.map MSV.isStop = some true) (hdEq : declsOfM post = declsOf post)
    (hchk : ((chkStN { st with checked := true } c.assume c.noAlias { locals := c.params, smallArr := c.assume.smallArraySlots } [] []
      (yulMemoryCallRangeLimit - headroom) [] (.entry []) y ((rest.drop c.slLen).dropLast) post).map fun o => o.rv) = some false)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans) (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨o, ho, hrv⟩ := Option.map_eq_some_iff.mp hchk
  have hr : c.rest body = rest := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left]
  have hmod := postPrologue_modAgreesY (ls := c.params) (bs1 := bindings) E
    (fun l hl => let ⟨h1, h2⟩ := lookup_bindFrameA (rest := cfn.returnDefaultBindings) hpar E.hArgs hnd l hl; ⟨h1, h2, (hnm l hl).2⟩)
  rw [body_splitAE hp hpreE hk hl]
  refine restricted_agrees_postE_logs E.T hpro hbody (cleanups_noopA hcl hpar E.hArgs hnd) hAcc hFrame hmod E.hmemLim E.hns E.hedecl E.hefields E.hEnv E.hS ?_
  intro dM rM id1 hsl hM hExt hts hev hloc
  have hB := chkStN_sound_AE (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (fun nm hnm => hEI nm hnm) (modeOK_entry _ _) hdEq ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE (yulMemoryCallRangeLimit - headroom) o.cap c.noAlias []
      { locals := c.params, smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry []) (c.post body) post := by
    simpa only [DFnCertAE.post, hr, hpreE, List.length_nil, List.drop_zero] using hB
  have hR0 := midSRel (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs) (ut := c.assume.usesTime) (cb := false) hM hloc (fun l hl => (hnm l hl).1)
    (fun ht => by rw [hts]; exact hT ht) (fun h => by cases h) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  have hEA := midSRelEA_headroom (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist (noAlias := c.noAlias) (rets := cfn.returns) (by simp [hret]))) (ozModSlice_fmp_of_envAY E hRangeH hsl)
  exact postBody_agreesE_void_logs_cap hB' hEA hret E.hS hev

theorem directCertAN_ret_sound_logs {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest rest1 : List Bytes.MStmt} {es : List Bytes.MExpr} {cfn : FunctionDef} {amSlot gas : Nat}
    {rawField nAM nAuth nCC : String} {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State}
    {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl} {o : OutN}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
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
    (ho : chkStN { st with checked := true } c.assume c.noAlias { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } [] []
      (yulMemoryCallRangeLimit - headroom) [] (.entry (c.rets.map retSpec)) y ((rest1.drop c.slLen).dropLast) post = some o)
    (hrv : o.rv = false) (hdM : declsOfM post = []) (hft : o.ft = true → namedLinksB o.S cfn.returns es (c.rets.map retSpec) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans) (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have hd : declsOf post = [] := declsOf_nil_of_declsOfM_nil hdM
  obtain ⟨bs1, hpreExec, hin, hout⟩ := exec_preRets (oracle := oracle) (fields := st.fields) c.preRets
    { initState st.errs world bindings ⟨some A, some gas⟩ imm with world := (beginTransaction world).writePhysicalMemoryValue 64 128 }
  have hpro' := execStmtList_append_continue _ hpro ▸ hpreExec
  obtain ⟨hLks, hnmL⟩ := preRetLinksE_ok hpar E.hArgs hRets hnd hretAll hpreAll hdisjP (fun l hl => ⟨(hnm l hl).1.1, (hnm l hl).1.2, (hnm l hl).2⟩) hin hout
  have hsr : cfn.returns.all (fun b => !b.isStorageRef) = true := List.all_eq_true.mpr fun b hb => by simp [(hretAll b hb).1]
  have hr : (c.rest body).drop c.preRets.length = rest1 := by rw [DFnCertAE.rest, chkPrologue_eq hp, List.drop_left, chkPreRets_eq hpr]; simp [preRetStmts]
  rw [body_splitRetAE hp hpr hk hl]
  refine restricted_agrees_postE_logs E.T hpro' hbody
    (cleanups_noopA hcl hpar E.hArgs (List.nodup_append.mp hnd).1) hAcc hFrame (postPrologue_modAgreesY (ls := preRetLinksE c) (bs1 := bs1) E hLks) E.hmemLim E.hns E.hedecl E.hefields E.hEnv E.hS ?_
  intro dM rM id1 hsl hM hExt hts hev hloc
  have hB := chkStN_sound_AE (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (fun nm hnm => hEI nm hnm) (modeOK_entry _ _) (by rw [hdM, hd]) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE (yulMemoryCallRangeLimit - headroom) o.cap c.noAlias []
      { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry (c.rets.map retSpec)) (c.post body) post := by
    simpa only [DFnCertAE.post, hr] using hB
  have hR0 := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs) (ut := c.assume.usesTime) hM hloc hnmL
    (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  have hEA := midSRelEA_headroom (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist (noAlias := c.noAlias) hsr)) (ozModSlice_fmp_of_envAY E hRangeH hsl)
  exact postBody_agreesE_named_logs_cap hB' hd hEA hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS hev

theorem directCertAN_ret_branch_logs {st : DStatic} {c : DFnCertAE} {headroom : Nat} {y : StN}
    {body rest : List Bytes.MStmt} {cfn : FunctionDef} {amSlot gas : Nat} {rawField nAM nAuth nCC : String}
    {cls : List CStmt} {post : CStmt} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat}
    {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (E : EnvAY st c body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl)
    (hRangeH : 608 + 96 * ((ctx.calldata.length + 31) / 32) + headroom ≤ yulMemoryCallRangeLimit)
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
          match chkStN { st with checked := true } c.assume c.noAlias
            { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } [] []
            (yulMemoryCallRangeLimit - headroom) [] (.entry specs) y ((rest1.drop c.slLen).dropLast) post with
          | none => false
          | some o => !o.rv && (declsOfM post).isEmpty && (!o.ft || namedLinksB o.S cfn.returns es specs)) = true)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx) (hSAe : c.assume.smallArraySlots = [])
    (hVF : y.usesValueCall = true → ValueCallFaithful ctx.self ans)
    (hSE : y.usesSafeERC20 = true → SafeERC20Env ctx ans)
    (hEI : ∀ name ∈ y.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans := by
  split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i rest1 hpr; split at hbranch; · exact absurd hbranch Bool.false_ne_true
  rename_i es hl; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true, beq_iff_eq] at hbranch
  obtain ⟨⟨⟨⟨⟨⟨hk, hrok⟩, hnd⟩, hretAll⟩, hpreAll⟩, hdisjP⟩, hpostC⟩ := hbranch
  split at hpostC; · exact absurd hpostC Bool.false_ne_true
  rename_i o ho; simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hpostC
  exact directCertAN_ret_sound_logs E hRangeH hp hpr hl hbody hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd
    (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩)
    (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2
    (fun h => by rcases hpostC.2 with h' | h' <;> [exact absurd h (by simp [h']); exact h']) hT hSAe hVF hSE hEI

/-- **Logs-carrying soundness of the v8 `restricted` entry checker (`directCertAN_sound_logs`).** -/
theorem directCertAN_sound_logs {st : DStatic} {c : DFnCertAN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAN st c body cfn = true)
    (T : OzFullTable st.table amSlot c.nMS c.nMD c.nCheck nAM nAuth nCC)
    (hSlice : c.toAE.slice body = ozModSlice amSlot rawField) (hraw : RawField st.fields rawField)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws) (hCd : CalldataWords world ws) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs)) (hCorr : EnvCorr ctx.self A ans)
    (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A) (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) → ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + c.headroom ≤ yulMemoryCallRangeLimit)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl) (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  have E : EnvAY st c.toAE body cfn amSlot gas rawField nAM nAuth nCC oracle ctx world bindings imm cs ws A ans decl :=
    ⟨T, hSlice, hraw, hS, hWF, hEnv, hImmL, hArgs, hCdA, hwr, hCorr, hEvA, hTxA, hCode256, hCodeA, hedecl, hefields, hUnauthCore, hUnauthModel, hErrSel, hmemLim, hns, by omega⟩
  unfold chkFnAN at hc; rw [Bool.and_eq_true] at hc; obtain ⟨hSAb, hc⟩ := hc
  unfold chkFnANCore at hc; split at hc; swap; cases hc
  rename_i rest cls nMS nMD nCheck post hp hmodB
  simp only [Bool.and_eq_true, chkFnAEBase, beq_iff_eq, List.all_eq_true, Bool.not_eq_true', bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcl⟩, hpar⟩, hpay⟩, hgd⟩, himm⟩, hcb⟩, hnm⟩, hbranch⟩ := hc
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := initState st.errs world bindings ⟨some A, some gas⟩ imm) (guardsPass_of hgd hArgs hCd)
  have hAcc : cfn.acceptsValue ctx.value = true := by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq]
  have hFrame : cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) := by simp [FunctionDef.initialFrame?, bindArgs_wordsA hpar hArgs]
  have hConf : ∀ sM, Conforms (midCtx oracle st.fields st.errs st.P ctx st.table st.evs sM c.assume.usesTime) { st with checked := true } c.assume := fun _ =>
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, (fun ib hib => by rw [show c.assume.imms = [] from List.isEmpty_iff.mp himm] at hib; cases hib), hSub, fun h => h, hWK, hcb.symm, hAK⟩
  cases hre : c.rets.isEmpty with
  | true => simp only [hre, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hbranch
            obtain ⟨⟨⟨⟨⟨⟨hpreE, hret⟩, hnd⟩, hk⟩, hl⟩, hdEq⟩, hchk⟩ := hbranch
            exact directCertAN_void_sound_logs E hRange hp (ozModBody?_eq hmodB) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hdEq hchk hT (List.isEmpty_iff.mp hSAb) hVF hSE hEI
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch
             exact directCertAN_ret_branch_logs E hRange hp (ozModBody?_eq hmodB) hcl hpar hpro hAcc hFrame hnm hConf hbranch hT (List.isEmpty_iff.mp hSAb) hVF hSE hEI

/-- **Logs-carrying soundness of `chkFnANW`** (`errWidthsOKN` + `chkFnAN`). -/
theorem directCertANW_sound_logs {st : DStatic} {c : DFnCertAN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnANW st c body cfn = true)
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
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hUnauthCore : ABI.Contract.findErrorDecl? st.P "AccessManagedUnauthorized" = some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (hUnauthModel : st.errs.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + c.headroom ≤ yulMemoryCallRangeLimit)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    DirectAgreesL oracle st.fields st.errs st.evs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs
      (ws.map Value.word) ans :=
  directCertAN_sound_logs (Bool.and_eq_true _ _ |>.mp hc).2 T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr
    hCorr hEvA hTxA hCode256 hCodeA hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange
    hK hE hErr hEv hSub hT hWK hAK hVF hSE hEI

end VscExt
