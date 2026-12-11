-- Generic library content. See README.md, section "Logs-carrying entry theorems (v4)".
import VscExt.EntryY
import VscExt.EntryFY

/-!
# Logs-carrying `restricted` entry theorems (`VscExt.EntryYLogs`)

`directCertAY_sound` (`VscExt.EntryY`) concludes the library's `DirectAgreesE` (status, bytes, storage).
`directCertAY_sound_logs` here has exactly its hypotheses and concludes the full `ResultAgrees`
(adds `LogsAgree`), for void and named-return bodies. The proof is `EntryY`'s, with:
* the post-modifier composition replaced by `restricted_agrees_postE_logs`, which uses
  `checkNormal_ozCheckCanCall_events` (any normal exit of the OZ5 `_checkCanCall` keeps the log series,
  over all its branches: immediate, delayed with `consumeScheduledOp`);
* the library's private post-body lemmas replaced by `*_logs` copies keeping the `LogsRel` component the
  body judgment already provides.
The construction is adapted from a downstream proof lane's generic lift (same cone, same hypotheses).

`chkFnAYW` is `chkFnAY` plus the declared-error-width check `errWidthsOK` (`VscExt.EntryFY`);
`directCertAYW_sound[_logs]` are the corresponding theorems.
-/

set_option autoImplicit false

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes

open private body_splitAE body_splitRetAE noAlias_ozHoist midSRelEA preRetLinksE_ok
  from VeritySolidCore.Direct.Bytes.CertModESound

/-! ## The OpenZeppelin 5 access check leaves the log series unchanged -/

theorem evalsA_det {ans : Answerer} {table : FunctionTable} {ctx : Context} {rt : Runtime}
    {s : SolidCore.Solidity.Source.Stmt} {r1 r2 : Result}
    (h1 : StmtEvalsA ans table ctx rt s r1) (h2 : StmtEvalsA ans table ctx rt s r2) : r1 = r2 := by
  obtain ⟨n1, hn1⟩ := h1
  obtain ⟨n2, hn2⟩ := h2
  exact Except.ok.inj
    ((hn1 (max n1 n2) (Nat.le_max_left _ _)).symm.trans
     (hn2 (max n1 n2) (Nat.le_max_right _ _)))

/-- The delayed branch of `_checkCanCall` (immediate flag 0, positive delay): a normal exit keeps the logs. -/
theorem ozCheck_delayed_events {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {amSlot : Nat} {nAM nAuth nCC : String} {s0 : State} {mem : MemoryMap} {cd : List Nat} {rt' : Runtime}
    (amT : OzAMTable table amSlot nAM nAuth nCC)
    (hamLt : amSlot < 2 ^ 256) (hraw : s0.loadSlot amSlot < 2 ^ 256)
    (hcLt : ctx.sender < 2 ^ 160) (hselfLt : ctx.self < 2 ^ 160)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hcd4 : 4 ≤ cd.length) (hnormCd : cd.map normByte = cd)
    (himm0' : (ozCanCallOutcome (ozCheckPostStaticState ans { ctx with checked := true } (mkRt s0 mem 0 0) amSlot ctx.sender cd).2.success
      (ozCheckPostStaticState ans { ctx with checked := true } (mkRt s0 mem 0 0) amSlot ctx.sender cd).2.returnData).1 = 0)
    (hdelPos' : 0 < (ozCanCallOutcome (ozCheckPostStaticState ans { ctx with checked := true } (mkRt s0 mem 0 0) amSlot ctx.sender cd).2.success
      (ozCheckPostStaticState ans { ctx with checked := true } (mkRt s0 mem 0 0) amSlot ctx.sender cd).2.returnData).2)
    (hn : StmtEvalsA ans table { ctx with checked := true } { mkRt s0 mem 0 0 with locals := [ozCheckFrame ctx.sender cd] }
      (ozCheckCanCallBody nAM nAuth nCC) (.normal rt')) :
    rt'.state.events = s0.events := by
  set ctxC : Context := { ctx with checked := true }
  set rtI : Runtime := mkRt s0 mem 0 0
  set st1 := (ozCheckPostStaticState ans ctxC rtI amSlot ctx.sender cd).1.storeSlot amSlot
    (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctxC rtI amSlot ctx.sender cd).1.loadSlot amSlot) 1)
  cases hhas : st1.envAccountHasCode ctxC (VeritySolidCore.Core.laneOf (st1.loadSlot amSlot) 0 20) with
  | false =>
      obtain ⟨_, _, _, hrev⟩ := ozCheckCanCall_delayed_noCode (ans := ans) (table := table)
        (ctx := ctxC) (rt := rtI) (c := ctx.sender) (cd := cd) amT hmemLim hns hamLt hraw
        hcLt hselfLt hcd4 hnormCd himm0' hdelPos' hhas
      cases evalsA_det hn hrev
  | true =>
      set resp2 := ans (EvmCompiler.Simulation.Query.external (snapshotWorld ctxC st1)
        (EvmCompiler.Simulation.ExternalRequest.call (buildCallRequest ctxC .call
          (VeritySolidCore.Core.laneOf (st1.loadSlot amSlot) 0 20) (consumePayloadBytes ctx.sender cd) 0 none)))
      cases hsucc2 : resp2.success with
      | false =>
          obtain ⟨_, _, _, hrev⟩ := ozCheckCanCall_delayed_revert (ans := ans) (table := table)
            (ctx := ctxC) (rt := rtI) (c := ctx.sender) (cd := cd) amT hmemLim hns hamLt hraw
            hcLt hselfLt hcd4 hnormCd himm0' hdelPos' hhas hsucc2
          cases evalsA_det hn hrev
      | true =>
          obtain ⟨_, _, _, hok⟩ := ozCheckCanCall_delayed_ok (ans := ans) (table := table)
            (ctx := ctxC) (rt := rtI) (c := ctx.sender) (cd := cd) amT hmemLim hns hamLt hraw
            hcLt hselfLt hcd4 hnormCd himm0' hdelPos' hhas hsucc2
          have heq := evalsA_det hn hok
          injection heq with hrt'
          rw [hrt']
          simp [ozCheckPostStaticState, State.storeSlot, rtI, mkRt, Runtime.recordExternalInteraction, adoptWorld]

/-- A normal exit of `_checkCanCall` from `mkRt s0 mem 0 0` keeps the logs (all branches). -/
theorem ozCheck_normal_events {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {amSlot : Nat} {nAM nAuth nCC : String} {s0 : State} {mem : MemoryMap} {cd : List Nat} {rt' : Runtime}
    {decl : ErrorDecl} (amT : OzAMTable table amSlot nAM nAuth nCC)
    (hamLt : amSlot < 2 ^ 256) (hraw : s0.loadSlot amSlot < 2 ^ 256)
    (hcLt : ctx.sender < 2 ^ 160) (hselfLt : ctx.self < 2 ^ 160)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address]) (hnormCd : cd.map normByte = cd)
    (hn : StmtEvalsA ans table { ctx with checked := true } { mkRt s0 mem 0 0 with locals := [ozCheckFrame ctx.sender cd] }
      (ozCheckCanCallBody nAM nAuth nCC) (.normal rt')) :
    rt'.state.events = s0.events := by
  set ctxC : Context := { ctx with checked := true }
  set rtI : Runtime := mkRt s0 mem 0 0
  by_cases hshort : cd.length < 4
  · have hrev := ozCheckCanCall_short (ans := ans) (ctx := ctxC) (rt := rtI) (c := ctx.sender)
      amT hamLt hraw hselfLt hshort
    cases evalsA_det hn hrev
  · have hcd4 : 4 ≤ cd.length := by omega
    set auth := VeritySolidCore.Core.laneOf (rtI.state.loadSlot amSlot) 0 20
    set sel := bytesToWordBE ((cd.take 4).map normByte)
    set payload := canCallPayloadBytes ctx.sender ctxC.self sel
    set resp := ans (scCallQuery ctxC rtI .staticcall (normWord auth) payload)
    have hPostEq : ozCheckPostStaticState ans ctxC rtI amSlot ctx.sender cd =
        (({ rtI with state := adoptWorld resp.postWorld ctxC rtI.state }.recordExternalInteraction
          (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state,
         resp) := rfl
    by_cases himm1 : (ozCanCallOutcome resp.success resp.returnData).1 = 1
    · obtain ⟨_, _, _, hok⟩ := ozCheckCanCall_immediate (ans := ans) (table := table) (ctx := ctxC)
        (rt := rtI) (c := ctx.sender) (cd := cd) amT hmemLim hamLt hraw hcLt hselfLt hcd4 himm1
      have heq := evalsA_det hn hok
      injection heq with hrt'
      rw [hrt']
      simp [rtI, mkRt, Runtime.recordExternalInteraction, adoptWorld]
    · have himm0 : (ozCanCallOutcome resp.success resp.returnData).1 = 0 := by
        unfold ozCanCallOutcome ozCanCallImmWord at himm1 ⊢; split at himm1 <;> simp_all
      by_cases hdel0 : (ozCanCallOutcome resp.success resp.returnData).2 = 0
      · obtain ⟨_, _, _, hrev⟩ := ozCheckCanCall_unauth (ans := ans) (table := table) (ctx := ctxC)
          (rt := rtI) (c := ctx.sender) (cd := cd) amT hmemLim hamLt hraw hcLt hselfLt hcd4
          hedecl hefields himm0 hdel0
        cases evalsA_det hn hrev
      · have hdelPos : 0 < (ozCanCallOutcome resp.success resp.returnData).2 := by omega
        exact ozCheck_delayed_events amT hamLt hraw hcLt hselfLt hmemLim hns hcd4 hnormCd
          (by rw [hPostEq]; exact himm0) (by rw [hPostEq]; exact hdelPos) hn

/-- **Any normal exit of OpenZeppelin 5 `AccessManaged._checkCanCall` preserves `state.events`.** -/
theorem checkNormal_ozCheckCanCall_events {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {amSlot : Nat} {nAM nAuth nCC : String} {rt0 : Runtime} {sM : State} {decl : ErrorDecl}
    (amT : OzAMTable table amSlot nAM nAuth nCC)
    (hamLt : amSlot < 2 ^ 256) (hraw : rt0.state.loadSlot amSlot < 2 ^ 256)
    (hcLt : ctx.sender < 2 ^ 160) (hselfLt : ctx.self < 2 ^ 160)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hrtRd : rt0.returnData = [])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hchk : CheckNormal ans table ctx (ozCheckCanCallBody nAM nAuth nCC) rt0 sM) :
    sM.events = rt0.state.events := by
  obtain ⟨mem0, nm0, nmb0, rd0, hn⟩ := hchk rt0.memory 0 0
  have hrtEq : Runtime.mk rt0.state [ozCheckFrame ctx.sender (ctx.calldata.map normByte)] rt0.memory 0 0 rt0.returnData =
      { mkRt rt0.state rt0.memory 0 0 with locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)] } := by
    simp [mkRt, hrtRd]
  rw [hrtEq] at hn
  have hnormCd : (ctx.calldata.map normByte).map normByte = ctx.calldata.map normByte := by
    rw [List.map_map]
    have hfn : (normByte ∘ normByte) = normByte := funext fun b => by
      simp [normByte, SolidCore.Solidity.Shared.Account.byte]
    rw [hfn]
  exact ozCheck_normal_events amT hamLt hraw hcLt hselfLt hmemLim hns hedecl hefields hnormCd hn

/-- After the OZ5 modifier's access check returns normally from the entry runtime, the logs are unchanged. -/
theorem modCheck_events {table : FunctionTable} {ctx : Context} {ans : Answerer} {amSlot : Nat}
    {nMS nMD nCheck nAM nAuth nCC : String} (T : OzFullTable table amSlot nMS nMD nCheck nAM nAuth nCC)
    {world : Verity.ContractState} {cs : State} {frame : Frame} {sM : State} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hE : EnvAgrees world ctx)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hchkNorm : CheckNormal ans table ctx T.modT.fnCheck.body (Bytes.entryRuntime ctx cs frame) sM) :
    sM.events = cs.events := by
  have hchkB : CheckNormal ans table ctx (ozCheckCanCallBody nAM nAuth nCC)
      (Bytes.entryRuntime ctx cs frame) sM := by
    simpa [T.hbodyCheck] using hchkNorm
  have hrtS : StorageAgrees world (Bytes.entryRuntime ctx cs frame).state := hS
  have hrawAM : (Bytes.entryRuntime ctx cs frame).state.loadSlot amSlot < 2 ^ 256 := by
    rw [hrtS amSlot T.hamLt]; exact (world.storageWords (.slot amSlot)).isLt
  have hcLt : ctx.sender < 2 ^ 160 := by rw [hE.sender]; exact world.sender.isLt
  have hselfLt : ctx.self < 2 ^ 160 := by rw [hE.self]; exact world.thisAddress.isLt
  exact checkNormal_ozCheckCanCall_events T.amT T.hamLt hrawAM hcLt hselfLt
    hmemLim hns rfl hedecl hefields hchkB

/-- `restricted_agrees_postE` with `LogsAgree`: after the OZ5 modifier returns normally, SolidCore's log series
    is unchanged (`checkNormal_ozCheckCanCall_events`), and the post-body obligation may use that. -/
theorem restricted_agrees_postE_logs {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {table : FunctionTable} {ctx : Context} {evs : List EventDef}
    {ans : Answerer} {amSlot : Nat} {nMS nMD nCheck nAM nAuth nCC : String}
    (T : OzFullTable table amSlot nMS nMD nCheck nAM nAuth nCC)
    {pro sl tail : List Bytes.MStmt} {cls : List CStmt} {post : CStmt} {cfn : FunctionDef} {ls : List LocalLink}
    {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State}
    {args : List Value} {frame : Frame} {d1 : DenoteState} {decl : ErrorDecl}
    (hpro : execStmtList oracle fields (initState errs world bindings bc imm) pro = .continue d1)
    (hbody : cfn.body = ozModBody cls nMS nMD nCheck post)
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx (Bytes.entryRuntime ctx cs frame).pushScope s
      (.normal (Bytes.entryRuntime ctx cs frame).pushScope))
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hmod : ModAgrees oracle fields errs P ans table ctx T.modT.fnCheck.body sl ls d1
      (Bytes.entryRuntime ctx cs frame) frame)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hE : EnvAgrees world ctx) (hS : StorageAgrees world cs)
    (hpost : ∀ dM rM id1, execStmtList oracle fields d1 sl = .continue dM →
      MidOK ctx errs ls dM rM.state frame → MidExtOK ctx d1 dM rM.state →
      dM.world.blockTimestamp = d1.world.blockTimestamp →
      rM.state.events = cs.events →
      rM.locals = ozHoistLocals ctx.sender id1 frame →
      ∃ r, StmtEvalsA ans table ctx rM post r ∧ ∃ fr,
        finishFrame (beginTransaction world) (execStmtList oracle fields dM tail) = .ok fr ∧
        ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
          (some (cfn.callBodyResult cs (popScope3 r)))) :
    ∃ fr, executeBody oracle fields world bindings (pro ++ (sl ++ tail)) errs bc imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
          (callAns m ans table ctx cfn cs args) := by
  rcases hmod with ⟨bs, rd, sR, hsl, henc, hchkRev⟩ | ⟨dM, sM, hsl, hM, hExt, hts, hchkNorm⟩
  · obtain ⟨rR, _, hsc⟩ := ozModBody_reverted T.modT (post := post) rfl hcls hchkRev
    refine ⟨⟨false, bs, beginTransaction world⟩, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_revert hsl]; rfl
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hsc)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact ⟨rfl, henc, storageAgrees_begin hS, logsAgree_nil _ _ _⟩⟩
  · have hsM_ev : sM.events = cs.events := modCheck_events T hS hE hmemLim hns hedecl hefields hchkNorm
    obtain ⟨rM, hstM, ⟨id1, hloc⟩, hk⟩ := ozModBody_normal_ex T.modT (post := post) (cls := cls) rfl hcls hchkNorm
    subst hstM
    obtain ⟨r, hr, fr, hfin, hres⟩ := hpost dM rM id1 hsl hM hExt hts hsM_ev hloc
    refine ⟨fr, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_continue _ hsl]
      exact hfin
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hk r hr)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact hres⟩

/-- The library's private `postBody_agreesE_void`, keeping the `LogsRel` component (`X.ev0 = cs.events`). -/
theorem postBody_agreesE_void_logs {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {keepE : Bool} {cap' : Nat} {noAlias : List String} {S S' : DScope} {ft : Bool}
    {ms : List Bytes.MStmt} {post : CStmt} {cfn : FunctionDef} {cs : State}
    {world : Verity.ContractState} {dM : DenoteState} {rM : Runtime}
    (hok : StmtOKAE X A gas ans keepE yulMemoryCallRangeLimit cap' noAlias [] S S' ft false (.entry []) ms post)
    (hR : SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S dM dM rM)
    (hret : cfn.returns = []) (hS0 : StorageAgrees world cs) (hev0 : X.ev0 = cs.events) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.stop])) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events fr
        (some (cfn.callBodyResult cs (popScope3 r))) := by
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
      exact ⟨rfl, by simp [hret]; rfl, ho.2.1.storage, hev0 ▸ ho.2.1.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    cases cws with
    | nil =>
        refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
        · cases mws with
          | nil => simp [finishFrame, hstop, hw]
          | cons _ _ => simp [WordsMatch] at hm
        · simp only [List.map_nil, callBodyResult_popScope3_returned hret]
          exact ⟨rfl, by simp [hret]; rfl, hsto, hev0 ▸ hlog⟩
    | cons _ _ => simp [WordsMatch] at hm
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩
    rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho, storageAgrees_begin hS0, logsAgree_nil _ _ _⟩

/-- The library's private `postBody_agreesE_named`, keeping the `LogsRel` component (`X.ev0 = cs.events`). -/
theorem postBody_agreesE_named_logs {X : DCtx} {A : Adv} {gas : Nat} {ans : Answerer}
    {keepE : Bool} {cap' : Nat} {noAlias : List String} {S0 S' : DScope} {ft : Bool}
    {tys : List SolType} {rets : List (Nat × Nat)} {ms : List Bytes.MStmt} {es : List Bytes.MExpr}
    {post : CStmt} {cfn : FunctionDef} {cs : State} {world : Verity.ContractState}
    {dM : DenoteState} {rM : Runtime} {c id1 : Nat} {fr0 : Frame}
    (hok : StmtOKAE X A gas ans keepE yulMemoryCallRangeLimit cap' noAlias [] S0 S' ft false (.entry rets) ms post)
    (hd : declsOf post = [])
    (hR : SRelEA X A gas yulMemoryCallRangeLimit noAlias [] S0 dM dM rM)
    (hloc : rM.locals = ozHoistLocals c id1 fr0)
    (hend : EndN S' ft cfn es tys rets)
    (hretNm : ∀ b ∈ cfn.returns, b.name ≠ "_sol_hoist_0" ∧ b.name ≠ "_sol_hoist_1")
    (hS0 : StorageAgrees world cs) (hev0 : X.ev0 = cs.events) :
    ∃ r, StmtEvalsA ans X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world) (execStmtList X.oracle X.fields dM (ms ++ [.returnValues es])) = .ok fr ∧
      ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events fr
        (some (cfn.callBodyResult cs (popScope3 r))) := by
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
    · change ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events _
        (some (cfn.callBodyResult cs (.normal rt'.popScope.popScope.popScope)))
      rw [callBodyResult_named hend.1 hm (namedVals_popScope3 hSh' hn hretNm)]
      exact ⟨rfl, encodeValues_match hend.1 hm, hR'.storage, hev0 ▸ hR'.logs⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hw, rfl, hm, hsto, hlog⟩ := ho
    refine ⟨⟨true, mws.flatMap wordBytes, d'.world⟩, by simp [finishFrame, hstop, hw], ?_⟩
    change ResultAgrees X.P (cfn.returns.map (·.ty)) X.oracle X.evs cs.events _
      (some (cfn.callBodyResult cs (.returned rt'.popScope.popScope.popScope (cws.map Value.word))))
    rw [callBodyResult_ret hend.1 hm]
    exact ⟨rfl, encodeValues_match hend.1 hm, hsto, hev0 ▸ hlog⟩
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩
    rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho, storageAgrees_begin hS0, logsAgree_nil _ _ _⟩

/-- `ExecResult` of a `restricted` entry point with full `ResultAgrees` (logs included). -/
abbrev DirectAgreesL (oracle : DenoteOracle) (fields : List Field) (errs : List ErrorDef) (evs : List EventDef)
    (body : List Bytes.MStmt) (P : Contract) (table : FunctionTable) (cfn : FunctionDef)
    (world : Verity.ContractState) (bindings : Env) (bc : ByteCallEnvironment)
    (imm : String → Verity.Core.Uint256) (ctx : Context) (cs : State) (args : List Value) (ans : Answerer) : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errs bc imm = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
      (callAns m ans table ctx cfn cs args)

theorem directCertAY_void_sound_logs {st : DStatic} {c : DFnCertAE} {y : StY} {body rest : List Bytes.MStmt}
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
    (hchk : ((chkStY { st with checked := true } c.assume c.noAlias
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
  have hB := chkStY_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (modeOK_entry _ _) ho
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

theorem directCertAY_ret_sound_logs {st : DStatic} {c : DFnCertAE} {y : StY} {body rest rest1 : List Bytes.MStmt}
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
    (ho : chkStY { st with checked := true } c.assume c.noAlias { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots }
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
  have hB := chkStY_sound (Adv0 := A) (gas := gas) (hConf rM.state) ⟨E.hns, E.hCorr, E.hEvA, E.hTxA, E.hCodeA, E.hImmL, rfl⟩ y hVF hSE (modeOK_entry _ _) ho
  rw [hrv] at hB
  have hB' : StmtOKAE (midCtx oracle st.fields st.errs st.P ctx st.table st.evs rM.state c.assume.usesTime) A gas ans o.keepE yulMemoryCallRangeLimit o.cap c.noAlias []
      { namedScope (preRetLinksE c) cfn.returns with smallArr := c.assume.smallArraySlots } o.S o.ft false (.entry (c.rets.map retSpec)) (c.post body) post := by
    simpa only [DFnCertAE.post, hr] using hB
  have hR0 := midSRel_named (oracle := oracle) (fields := st.fields) (P := st.P) (table := st.table) (evs := st.evs)
    (ut := c.assume.usesTime) hM hloc hnmL (fun b hb => ⟨lookup_default (ws := ws) hRets hnd hsr hb, (hretAll b hb).2.1, (hretAll b hb).2.2.1⟩)
    (fun ht => by rw [hts]; exact hT ht) c.assume.smallArraySlots (fun s hs => absurd hs (by rw [hSAe]; exact List.not_mem_nil))
  exact postBody_agreesE_named_logs hB' hd (midSRelEA hR0 hM hExt rfl rfl E.hCodeA E.hCode256 (by rw [hloc]; exact noAlias_ozHoist hsr))
    hloc ⟨hRets, hft⟩ (fun b hb => ⟨(hretAll b hb).2.1, (hretAll b hb).2.2.1⟩) E.hS hev

theorem directCertAY_ret_branch_logs {st : DStatic} {c : DFnCertAE} {y : StY} {body rest : List Bytes.MStmt}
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
          match chkStY { st with checked := true } c.assume c.noAlias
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
  exact directCertAY_ret_sound_logs E hp hpr hl hbody hcl hpar hpro hAcc hFrame hnm hConf hk (retsOKB_sound hrok) hnd
    (fun b hb => let ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hretAll b hb; ⟨h1, h2, h3, h4⟩) (fun r hr => let ⟨b, hb, h1, h2⟩ := hpreAll r hr; ⟨b, hb, h1, h2⟩)
    (fun l hl => not_mem_of_false (hdisjP l hl)) ho hpostC.1.1 hpostC.1.2
    (fun h => by rcases hpostC.2 with h' | h' <;> [exact absurd h (by simp [h']); exact h']) hT hSAe hVF hSE

/-- **`LogsAgree`-preserving soundness of the v3 `restricted` entry checker.** Same premises as
    `VscExt.directCertAY_sound`; the conclusion adds `LogsAgree` (full `ResultAgrees`). -/
theorem directCertAY_sound_logs {st : DStatic} {c : DFnCertAY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAY st c body cfn = true)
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
  unfold chkFnAY at hc; rw [Bool.and_eq_true] at hc; obtain ⟨hSAb, hc⟩ := hc
  have hSAe : c.assume.smallArraySlots = [] := List.isEmpty_iff.mp hSAb
  unfold chkFnAYCore at hc; split at hc; swap; exact absurd hc Bool.false_ne_true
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
            exact directCertAY_void_sound_logs E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hpreE hret hnd hk hl hchk hT hSAe hVF hSE
  | false => simp only [hre, Bool.false_eq_true, ↓reduceIte] at hbranch
             exact directCertAY_ret_branch_logs E hp (ozModBody?_eq hb) hcl hpar hpro hAcc hFrame hnm hConf hbranch hT hSAe hVF hSE

/-! ## Declared error widths at the `restricted` entry -/

/-- **`chkFnAY` with the declared-error-width check** (`errWidthsOK`): a `(uint8, uint256)` error
    assumed at the generic `[256, 256]` widths is rejected here. -/
def chkFnAYW (st : DStatic) (c : DFnCertAY) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  errWidthsOK st.errs c.assume && chkFnAY st c body cfn

theorem chkFnAYW_base {st : DStatic} {c : DFnCertAY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    (hc : chkFnAYW st c body cfn = true) : chkFnAY st c body cfn = true := by
  unfold chkFnAYW at hc; rw [Bool.and_eq_true] at hc; exact hc.2

/-- `directCertAY_sound` for `chkFnAYW`. -/
theorem directCertAYW_sound {st : DStatic} {c : DFnCertAY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAYW st c body cfn = true)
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
  directCertAY_sound (chkFnAYW_base hc) T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr hCorr hEvA hTxA hCode256 hCodeA hK hE hErr hEv hSub hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange hT hWK hAK hVF hSE

/-- `directCertAY_sound_logs` for `chkFnAYW`. -/
theorem directCertAYW_sound_logs {st : DStatic} {c : DFnCertAY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {amSlot gas : Nat} {rawField nAM nAuth nCC : String} (hc : chkFnAYW st c body cfn = true)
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
  directCertAY_sound_logs (chkFnAYW_base hc) T hSlice hraw hS hWF hEnv hV0 hL hImmL hArgs hCd hCdA hwr hCorr hEvA hTxA hCode256 hCodeA hK hE hErr hEv hSub hedecl hefields hUnauthCore hUnauthModel hErrSel hmemLim hns hRange hT hWK hAK hVF hSE

end VscExt
