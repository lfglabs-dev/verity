-- Generic library content. See README.md, section "v8 layer".
import VscExt.CertN
import VscExt.EntryFM

/-!
# Unrestricted entry points with a v8 body (`VscExt.EntryFN`)

The v7 unrestricted entry checker (`VscExt.EntryFM`) extended to v8 `StN` (`VscExt.CertN`):
* Uses `errWidthsOKN` (accepting signed error parameters alongside unsigned ones);
* Threads `chkStN` at `M = []`, `I = []`, `cap = 128`;
* Carries `hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt ... name` (discharged automatically
  when `c.body.signedErrors = []`, or by `errorAgrees_u8_i256` when signed downcasts are used);
* Provides `directCertEN_sound` (`DirectAgreesE`) and `directCertEN_sound_logs` (full `ResultAgrees`
  including `LogsAgree`).
-/

namespace VscExt

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes
open EvmCompiler.Simulation

open private body_splitE initial_sRelEA directAgreesE_of_stmtOKAE from VeritySolidCore.Direct.Bytes.CertFnESound

set_option autoImplicit false

/-! ## The certificate and the checker -/

/-- A certificate for an unrestricted entry point whose body is a v8 `StN`. -/
structure DFnCertEN where
  guards : Option (List (Nat × Nat)) := none
  fmp : Bool := true
  void : Bool := false
  params : List LocalLink := []
  rets : List SolType := []
  assume : DAssume := {}
  noAlias : List String := []
  body : StN
  deriving Repr

/-- The library certificate with the same non-body fields. -/
def DFnCertEN.toE (c : DFnCertEN) : DFnCertE :=
  { guards := c.guards, fmp := c.fmp, void := c.void, params := c.params, rets := c.rets,
    assume := c.assume, noAlias := c.noAlias, body := .skip }

/-- The checker body (with `chkStN` at `M = []`, `I = []`); use `chkFnEN`. -/
def chkFnENCore (st : DStatic) (c : DFnCertEN) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
      let ms := if c.void then rest.dropLast else rest
      c.guards.isSome && c.fmp &&
      !c.assume.cleanBoolSlots &&
      (!c.void || rest.getLast?.map MSV.isStop == some true) &&
      (declsOfM cfn.body == declsOf cfn.body) &&
      ((chkStN { st with checked := true } c.assume c.noAlias
        { locals := c.params, smallArr := c.assume.smallArraySlots } [] [] 128 [] (.entry (c.rets.map retSpec)) c.body ms
        cfn.body).map fun o => (o.ft, o.rv)) == some (c.void, false) &&
      retsOKB cfn.returns c.rets && cfn.returns.all (fun b => !b.isStorageRef) &&
      (!c.void || cfn.returns.isEmpty) &&
      paramsOKB c.params cfn.params && decide ((cfn.params.map (·.name)).Nodup) &&
      !cfn.payable && guardsOKB c.guards c.params

/-- **The v8 unrestricted entry checker**: declared error widths (`errWidthsOKN`), no small-array slot,
    and `chkFnENCore`. -/
def chkFnEN (st : DStatic) (c : DFnCertEN) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  errWidthsOKN st.errs c.assume && c.assume.smallArraySlots.isEmpty && chkFnENCore st c body cfn

/-! ## Soundness -/

/-- Bundled hypotheses of the v8 unrestricted entry theorems. -/
structure EnvEN (st : DStatic) (c : DFnCertEN) (cfn : FunctionDef) (oracle : DenoteOracle) (ctx : Context)
    (world : Verity.ContractState) (bindings : Env) (imm : String → Verity.Core.Uint256) (cs : State)
    (ws : List Nat) (A : Adv) (ans : Answerer) : Prop where
  hS : StorageAgrees world cs
  hWF : StorageMap.WF cs.storage
  hEnv : EnvAgrees world ctx
  hV0 : world.msgValue.val = 0
  hL : ctx.storageFields = st.P.storageFields
  hImmL : ctx.immutableFields = st.P.immutableFields
  hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws
  hCd : CalldataWords world ws
  hwr : WorldRel ctx.self world (snapshotWorld ctx cs)
  hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160, SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a = (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val
  hCorr : EnvCorr ctx.self A ans
  hEvA : AdversaryPreservesEvents A
  hTxA : AdversaryPreservesTxEnv A
  hns : ctx.selfDispatch? = none
  hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256
  hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) → ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256
  hK : c.assume.mappings = true → MappingKeccakAgrees oracle
  hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2
  hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls
  hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2
  hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2
  hSub : st.SubOK
  hT : c.assume.usesTime = true → TimeAgrees world ctx
  hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle
  hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle
  hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans
  hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans
  hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name

/-- The common core: the body judgment from an accepted v8 certificate, at the entry state. -/
theorem chkFnEN_core {st : DStatic} {c : DFnCertEN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEN st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (E : EnvEN st c cfn oracle ctx world bindings imm cs ws A ans) :
    let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, false⟩
    ∃ (ms tail : List Bytes.MStmt) (d1 : DenoteState) (o : OutN), body = prologueOf c.guards c.fmp ++ (ms ++ tail) ∧
      execStmtList oracle st.fields (initState st.errs world bindings ⟨some A, some gas⟩ imm)
        (prologueOf c.guards c.fmp) = .continue d1 ∧
      cfn.acceptsValue ctx.value = true ∧
      cfn.initialFrame? (ws.map Value.word) = some (bindFrame cfn.params ws ++ cfn.returnDefaultBindings) ∧
      SRelEA X A gas 128 c.noAlias [] { locals := c.params, smallArr := c.assume.smallArraySlots } d1 d1
        (Bytes.entryRuntime X.ctx cs (bindFrame cfn.params ws ++ cfn.returnDefaultBindings)) ∧
      StmtOKAE X A gas ans o.keepE 128 o.cap c.noAlias [] { locals := c.params, smallArr := c.assume.smallArraySlots } o.S c.void false
        (.entry (c.rets.map retSpec)) ms cfn.body ∧
      EndOK c.void cfn tail c.rets (c.rets.map retSpec) := by
  intro X
  obtain ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE, hEI⟩ := E
  unfold chkFnEN at hc; simp only [Bool.and_eq_true] at hc; obtain ⟨⟨_, hSAb⟩, hc⟩ := hc
  have hSAe : c.assume.smallArraySlots = [] := List.isEmpty_iff.mp hSAb
  unfold chkFnENCore at hc; split at hc; · cases hc
  rename_i rest hp; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgs, hfmpB⟩, hcb⟩, hv⟩, hdEq⟩, hchk⟩, hret⟩, hretNS⟩, hvoid⟩, hpar⟩, hnd⟩, hpay⟩, hgd⟩ := hc
  have hX : Conforms X { st with checked := true } c.assume :=
    ⟨rfl, rfl, rfl, rfl, rfl, hL, hEnv.checked, hK, hE, hErr, hEv, fun _ h => h, hSub, fun h => h, hWK, hcb.symm, hAK⟩
  obtain ⟨gs, hgc⟩ := Option.isSome_iff_exists.mp hgs
  set d0 : DenoteState := initState st.errs world bindings ⟨some A, some gas⟩ imm
  have hpro := exec_entryPrologue (oracle := oracle) (fields := st.fields) (d := d0) (guardsPass_of (hgc ▸ hgd) hArgs hCd)
  have hpro' : execStmtList oracle st.fields d0 (prologueOf c.guards c.fmp) =
      .continue { d0 with world := d0.world.writePhysicalMemoryValue 64 128 } := by
    simpa [prologueOf, hgc, hfmpB, d0] using hpro
  have hR1 := initial_sRelEA (X := X) (A := A) (gas := gas) (c := c.toE) (cfn := cfn) hS hWF hEnv hArgs hwr
    hSeedCode hCode256 hpar hnd hretNS (fun ht => hT ht) hImm rfl rfl rfl
    (fun s hs => by rw [show c.toE.assume.smallArraySlots = [] from hSAe] at hs; cases hs)
  obtain ⟨o, ho, hoo⟩ := Option.map_eq_some_iff.mp hchk; simp only [Prod.mk.injEq] at hoo
  have hB := chkStN_sound_AE (Adv0 := A) (gas := gas) hX ⟨hns, hCorr, hEvA, hTxA, hCodeA, hImmL, rfl⟩ c.body hVF hSE
    (fun nm hnm => hEI nm hnm) (modeOK_entry _ _) hdEq ho
  rw [hoo.1, hoo.2] at hB
  refine ⟨_, _, _, o, body_splitE (c := c.toE) hp hv, hpro',
    by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq],
    by simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs], hR1, hB, ?_⟩
  exact ⟨retsOKB_sound hret, fun h => ⟨by simp [DFnCertEN.toE, h], by simpa [h] using hvoid⟩,
    fun h => by simp [DFnCertEN.toE, h]⟩

/-- **Soundness of the v8 unrestricted entry checker (`directCertEN_sound`).** -/
theorem directCertEN_sound {st : DStatic} {c : DFnCertEN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEN st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨ms, tail, d1, o, hb, hpro, hAcc, hFrame, hR1, hB, hend⟩ := chkFnEN_core (gas := gas) hc
    ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE, hEI⟩
  rw [hb]
  exact directAgreesE_of_stmtOKAE (c := c.toE) (o := ⟨o.S, o.cap, o.keepE, c.void, false⟩) hpro hAcc hFrame hR1 hB hend hS rfl

/-- **`directCertEN_sound` with logs**: full `ResultAgrees` (status, bytes, storage, and `LogsAgree`). -/
theorem directCertEN_sound_logs {st : DStatic} {c : DFnCertEN} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEN st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = st.P.storageFields) (hImmL : ctx.immutableFields = st.P.immutableFields)
    (hArgs : ArgsBound bindings (c.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hK : c.assume.mappings = true → MappingKeccakAgrees oracle)
    (hE : ∀ e ∈ c.assume.errors, ErrorAgrees (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) e.1 e.2)
    (hErr : c.assume.reverts = true → ctx.errorDecls = st.P.errorDecls)
    (hImm : ∀ ib ∈ c.assume.imms, ImmAgrees ctx cs imm ib.1 ib.2)
    (hEv : ∀ e ∈ c.assume.events, EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) e.1 e.2)
    (hSub : st.SubOK := by exact DStatic.SubOK.of_none rfl)
    (hT : c.assume.usesTime = true → TimeAgrees world ctx := by intro h; cases h)
    (hWK : c.assume.wordEncodeKeccak = true → WordEncodeKeccakAgrees oracle := by intro h; cases h)
    (hAK : c.assume.arrayKeccak = true → ArrayKeccakAgrees oracle := by intro h; cases h)
    (hVF : c.body.usesValueCall = true → ValueCallFaithful ctx.self ans := by intro h; cases h)
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h)
    (hEI : ∀ name ∈ c.body.signedErrors, ErrorAgreesInt (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] [] [] false false) name := by intro _ h; cases h) :
    ∃ fr, executeBody oracle st.fields world bindings body st.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees st.P (cfn.returns.map (·.ty)) oracle st.evs cs.events fr
          (callAns m ans st.table ctx cfn cs (ws.map Value.word)) := by
  obtain ⟨ms, tail, d1, o, hb, hpro, hAcc, hFrame, hR1, hB, hend⟩ := chkFnEN_core (gas := gas) hc
    ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE, hEI⟩
  obtain ⟨r, hC, ⟨hO, _⟩, _⟩ := hB d1 d1 _ hR1
  obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame hC
  obtain ⟨fr, hfr, hres⟩ := final_of_out hO hend hS rfl
  refine ⟨fr, ?_, n, fun m hm => ?_⟩
  · rw [hb, executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append]; exact hfr
  · rw [hn m hm]; exact hres

end VscExt
