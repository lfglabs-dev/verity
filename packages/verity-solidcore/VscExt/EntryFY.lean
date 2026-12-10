-- Generic library content. See README.md, section "Unrestricted entry points (v4)".
import VscExt.CertY
import VeritySolidCore.Direct.Bytes.CertFnESound

/-!
# Unrestricted entry points with a v3 body (`VscExt.EntryFY`)

The library's `chkFnE` / `directCertE_sound` (`VeritySolidCore.Direct.Bytes.CertFnE[Sound]`) certify an
entry point without an access-control modifier (prologue, one body statement, `stop` / `return`) whose
body certificate is a library `StCA`. `DFnCertEY` / `chkFnEY` / `directCertEY_sound` are the same
checker and theorem with the body certificate a v3 `StY`, checked by `chkStY` (`VscExt.CertY`); the
prologue and return reasoning is the library's (its private helpers are reused through `open private`).

Two entry-level side conditions are added to the library's checker:
* no small-array slot in the assumption (as `chkFnAY`), so no small-array hypothesis is needed;
* `errWidthsOK`: every assumed error's widths are the widths of the model's declaration of that error
  (when its parameter types are all unsigned words / addresses). This rejects, at the entry point, the
  generic `[256, 256]` widths for a `(uint8, uint256)` error (the `SafeCast` downcast error): the
  downcast rule is then only usable with its own `[8, 256]` assumption.

`directCertEY_sound_logs` concludes the full `ResultAgrees` (adds `LogsAgree`) from the same hypotheses.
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

/-! ## Declared error widths -/

/-- The word width of a declared error parameter, when it is an unsigned word or an address. -/
def paramWidth? : ParamType → Option Nat
  | .uint256 => some 256
  | .uint8 => some 8
  | .uint16 => some 16
  | .uintN n => some n
  | .address => some 160
  | _ => none

/-- The widths of a declared error, when every parameter has one. -/
def errWidths? (ps : List ParamType) : Option (List Nat) := ps.mapM paramWidth?

/-- Every assumed error whose model declaration has computable widths is assumed at exactly those widths. -/
def errWidthsOK (errs : List ErrorDef) (A : DAssume) : Bool :=
  A.errors.all fun e => match (errs.find? (·.name == e.1)).bind (errWidths? ·.params) with
    | some ws => ws == e.2
    | none => true

/-! ## The certificate and the checker -/

/-- A certificate for an unrestricted entry point whose body is a v3 `StY`
    (the library's `DFnCertE` with `body : StY`). -/
structure DFnCertEY where
  guards : Option (List (Nat × Nat)) := none
  fmp : Bool := true
  void : Bool := false
  params : List LocalLink := []
  rets : List SolType := []
  assume : DAssume := {}
  noAlias : List String := []
  body : StY
  deriving Repr

/-- The library certificate with the same non-body fields (its body is unused by the reasoning reused here). -/
def DFnCertEY.toE (c : DFnCertEY) : DFnCertE :=
  { guards := c.guards, fmp := c.fmp, void := c.void, params := c.params, rets := c.rets,
    assume := c.assume, noAlias := c.noAlias, body := .skip }

/-- The checker body (the library's `chkFnE` with `chkStY`); use `chkFnEY`. -/
def chkFnEYCore (st : DStatic) (c : DFnCertEY) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  match chkPrologue c.guards c.fmp body with
  | none => false
  | some rest =>
      let ms := if c.void then rest.dropLast else rest
      c.guards.isSome && c.fmp &&
      !c.assume.cleanBoolSlots &&
      (!c.void || rest.getLast?.map MSV.isStop == some true) &&
      ((chkStY { st with checked := true } c.assume c.noAlias
        { locals := c.params, smallArr := c.assume.smallArraySlots } 128 [] (.entry (c.rets.map retSpec)) c.body ms
        cfn.body).map fun o => (o.ft, o.rv)) == some (c.void, false) &&
      retsOKB cfn.returns c.rets && cfn.returns.all (fun b => !b.isStorageRef) &&
      (!c.void || cfn.returns.isEmpty) &&
      paramsOKB c.params cfn.params && decide ((cfn.params.map (·.name)).Nodup) &&
      !cfn.payable && guardsOKB c.guards c.params

/-- **The v4 unrestricted entry checker**: declared error widths, no small-array slot, `chkFnEYCore`. -/
def chkFnEY (st : DStatic) (c : DFnCertEY) (body : List Bytes.MStmt) (cfn : FunctionDef) : Bool :=
  errWidthsOK st.errs c.assume && c.assume.smallArraySlots.isEmpty && chkFnEYCore st c body cfn

/-! ## Soundness -/

/-- The hypotheses of the unrestricted entry theorems (bundled; the same as the library's
    `directCertE_sound` minus the small-array one). -/
structure EnvEY (st : DStatic) (c : DFnCertEY) (cfn : FunctionDef) (oracle : DenoteOracle) (ctx : Context)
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

/-- The common core: the body judgment from an accepted certificate, at the entry state. -/
theorem chkFnEY_core {st : DStatic} {c : DFnCertEY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEY st c body cfn = true)
    {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState} {bindings : Env}
    {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (E : EnvEY st c cfn oracle ctx world bindings imm cs ws A ans) :
    let X : DCtx := ⟨oracle, st.fields, st.errs, st.P, ctx, st.table, cs.immutables, c.assume.imms, st.evs, cs.events, c.assume.usesTime, false⟩
    ∃ (ms tail : List Bytes.MStmt) (d1 : DenoteState) (o : OutE), body = prologueOf c.guards c.fmp ++ (ms ++ tail) ∧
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
  obtain ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE⟩ := E
  unfold chkFnEY at hc; simp only [Bool.and_eq_true] at hc; obtain ⟨⟨_, hSAb⟩, hc⟩ := hc
  have hSAe : c.assume.smallArraySlots = [] := List.isEmpty_iff.mp hSAb
  unfold chkFnEYCore at hc; split at hc; · cases hc
  rename_i rest hp; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgs, hfmpB⟩, hcb⟩, hv⟩, hchk⟩, hret⟩, hretNS⟩, hvoid⟩, hpar⟩, hnd⟩, hpay⟩, hgd⟩ := hc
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
  have hB := chkStY_sound (Adv0 := A) (gas := gas) hX ⟨hns, hCorr, hEvA, hTxA, hCodeA, hImmL, rfl⟩ c.body hVF hSE
    (modeOK_entry _ _) ho
  rw [hoo.1, hoo.2] at hB
  refine ⟨_, _, _, o, body_splitE (c := c.toE) hp hv, hpro',
    by simp [FunctionDef.acceptsValue, hpay, hEnv.value, hV0, wordEq],
    by simp [FunctionDef.initialFrame?, bindArgs_words hpar hArgs], hR1, hB, ?_⟩
  exact ⟨retsOKB_sound hret, fun h => ⟨by simp [DFnCertEY.toE, h], by simpa [h] using hvoid⟩,
    fun h => by simp [DFnCertEY.toE, h]⟩

/-- **Soundness of the v4 unrestricted entry checker (`directCertEY_sound`).** The library's
    `directCertE_sound` hypotheses minus the small-array one; conclusion `DirectAgreesE`. -/
theorem directCertEY_sound {st : DStatic} {c : DFnCertEY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEY st c body cfn = true)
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
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    DirectAgreesE oracle st.fields st.errs body st.P st.table cfn world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans := by
  obtain ⟨ms, tail, d1, o, hb, hpro, hAcc, hFrame, hR1, hB, hend⟩ := chkFnEY_core (gas := gas) hc
    ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE⟩
  rw [hb]
  exact directAgreesE_of_stmtOKAE (c := c.toE) hpro hAcc hFrame hR1 hB hend hS rfl

/-- **`directCertEY_sound` with logs**: the same hypotheses; the conclusion is the full `ResultAgrees`
    (status, bytes, storage and `LogsAgree`) against SolidCore's call answer. -/
theorem directCertEY_sound_logs {st : DStatic} {c : DFnCertEY} {body : List Bytes.MStmt} {cfn : FunctionDef}
    {gas : Nat} (hc : chkFnEY st c body cfn = true)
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
    (hSE : c.body.usesSafeERC20 = true → SafeERC20Env ctx ans := by intro h; cases h) :
    ∃ fr, executeBody oracle st.fields world bindings body st.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees st.P (cfn.returns.map (·.ty)) oracle st.evs cs.events fr
          (callAns m ans st.table ctx cfn cs (ws.map Value.word)) := by
  obtain ⟨ms, tail, d1, o, hb, hpro, hAcc, hFrame, hR1, hB, hend⟩ := chkFnEY_core (gas := gas) hc
    ⟨hS, hWF, hEnv, hV0, hL, hImmL, hArgs, hCd, hwr, hSeedCode, hCorr, hEvA, hTxA, hns, hCode256, hCodeA, hK, hE, hErr, hImm, hEv, hSub, hT, hWK, hAK, hVF, hSE⟩
  obtain ⟨r, hC, ⟨hO, _⟩, _⟩ := hB d1 d1 _ hR1
  obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame hC
  obtain ⟨fr, hfr, hres⟩ := final_of_out hO hend hS rfl
  refine ⟨fr, ?_, n, fun m hm => ?_⟩
  · rw [hb, executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append]; exact hfr
  · rw [hn m hm]; exact hres

end VscExt
