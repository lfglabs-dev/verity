-- Generic library content. See README.md, section "Unrestricted entry points (v4)".
import VscExt.EntryYLogs
import VscExt.ExamplesEntry

/-!
# End-to-end applications of the v3/v4 entry theorems (`VscExt.ExamplesE2E`)

On the library's public `Managed` example contract:
* `setQuota` (a `restricted` setter, v3 body certificate `ExamplesEntry.certY`): `directCertAY_sound`
  applied end to end, and the logs-carrying `directCertAYW_sound_logs`. The modifier-slice
  equality `hSlice` is **not** checked by `chkFnAY` (as in the library): it is proved separately here,
  from the library's `setQuota_slice`.
* `balanceVia` (an unrestricted view with a mid-body `staticcall`): the library certificate lifted to a
  v4 `DFnCertEY` (body `.x (.base _)`), accepted by `chkFnEY` (kernel), `directCertEY_sound` and
  `directCertEY_sound_logs` applied end to end, and a constructive non-vacuity witness.
* Mutants: wrong selector (unrestricted), a `restricted` body offered to the unrestricted checker,
  and an error assumed at widths other than its declaration's (rejected by `chkFnAYW` / `chkFnEY`).
-/

namespace VscExt.ExamplesE2E

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VscExt
open EvmCompiler.Simulation
open VeritySolidCore.Direct.Examples.Managed
open VeritySolidCore.Direct.Examples.ImportedManagedCore
open Contracts.SolidityImportSmoke.SolAstCert.Managed

open private witOracle witWorld witCtx witState witAdversary witAnswerer wit_worldRel
  from VeritySolidCore.Direct.Examples.Managed

set_option autoImplicit false

/-! ## `restricted` setter, end to end -/

/-- `hSlice` (not checked by `chkFnAY`): the v3 certificate's slice is the library certificate's. -/
theorem setQuotaY_slice : (ExamplesEntry.certY nCheck).toAE.slice (body "setQuota") = ozModSlice amSlot :=
  (show (ExamplesEntry.certY nCheck).toAE.slice (body "setQuota") = certQuota.slice (body "setQuota") from rfl).trans
    setQuota_slice

/-- Accepted with the declared-error-width check (kernel). -/
theorem setQuotaYW_chk : chkFnAYW st (ExamplesEntry.certY nCheck) (body "setQuota") (coreFn "setQuota") = true := by
  decide +kernel

/-- **End to end** (`directCertAY_sound`): the library's `managed_setQuota_direct` conclusion and hypotheses. -/
theorem managed_setQuota_directY {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {q gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (hq : lookupValue bindings "newQuota" = q) (hq' : q < 2 ^ 256)
    (hCd : world.calldata[0]? = some q) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setQuota") core core.table (coreFn "setQuota") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word q] ans :=
  directCertAY_sound (ws := [q]) ExamplesEntry.setQuotaY_chk ozTable setQuotaY_slice managed_rawField hS hWF hEnv
    hV0 hL hImmL ⟨hq, hq', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA hTxA hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [ExamplesEntry.certY, certQuota] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **End to end, with logs** (`directCertAYW_sound_logs`): the same hypotheses; `DirectAgreesL` adds `LogsAgree`. -/
theorem managed_setQuota_directY_logs {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {q gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (hq : lookupValue bindings "newQuota" = q) (hq' : q < 2 ^ 256)
    (hCd : world.calldata[0]? = some q) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A) (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesL oracle (effectiveFields managedImp.model) managedImp.model.errors managedImp.model.events
      (body "setQuota") core core.table (coreFn "setQuota") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word q] ans :=
  directCertAYW_sound_logs (ws := [q]) setQuotaYW_chk ozTable setQuotaY_slice managed_rawField hS hWF hEnv
    hV0 hL hImmL ⟨hq, hq', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA hTxA hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [ExamplesEntry.certY, certQuota] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-! ## Unrestricted entry (N4) -/

/-- The library's `balanceVia` certificate as a v4 unrestricted certificate (body `.x (.base _)`). -/
def certBalanceViaY : DFnCertEY :=
  { guards := certBalanceVia.guards, fmp := certBalanceVia.fmp, void := certBalanceVia.void,
    params := certBalanceVia.params, rets := certBalanceVia.rets, assume := certBalanceVia.assume,
    noAlias := certBalanceVia.noAlias, body := .x (.base certBalanceVia.body) }

/-- **Accepted** (kernel). -/
theorem balanceViaY_chk : chkFnEY st certBalanceViaY (body "balanceVia") (coreFn "balanceVia") = true := by
  decide +kernel

/-- **End to end** (`directCertEY_sound`): the library's `managed_balanceVia_direct` conclusion and hypotheses. -/
theorem managed_balanceVia_directY {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {tok gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (htok : lookupValue bindings "token" = tok) (htok' : tok < 2 ^ 160)
    (hCd : world.calldata[0]? = some tok)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "balanceVia") core core.table (coreFn "balanceVia") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word tok] ans :=
  directCertEY_sound (ws := [tok]) balanceViaY_chk hS hWF hEnv hV0 hL hImmL
    ⟨htok, htok', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hwr hSeedCode hCorr hEvA hTxA hns hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) st_subOK

/-- **End to end, with logs** (`directCertEY_sound_logs`). -/
theorem managed_balanceVia_directY_logs {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {tok gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (htok : lookupValue bindings "token" = tok) (htok' : tok < 2 ^ 160)
    (hCd : world.calldata[0]? = some tok)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256) :
    ∃ fr, executeBody oracle (effectiveFields managedImp.model) world bindings (body "balanceVia")
        managedImp.model.errors ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees core ((coreFn "balanceVia").returns.map (·.ty)) oracle managedImp.model.events cs.events fr
          (callAns m ans core.table ctx (coreFn "balanceVia") cs [Value.word tok]) :=
  directCertEY_sound_logs (ws := [tok]) balanceViaY_chk hS hWF hEnv hV0 hL hImmL
    ⟨htok, htok', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hwr hSeedCode hCorr hEvA hTxA hns hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) st_subOK

/-- Constructive non-vacuity for `managed_balanceVia_directY_logs` (the library's witness). -/
theorem managed_balanceVia_directY_nonvacuous :
    ∃ fr, executeBody witOracle (effectiveFields managedImp.model) witWorld [("token", 7)] (body "balanceVia")
        managedImp.model.errors ⟨some witAdversary, some 100000⟩ (fun _ => 0) = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees core ((coreFn "balanceVia").returns.map (·.ty)) witOracle managedImp.model.events witState.events fr
          (callAns m witAnswerer core.table witCtx (coreFn "balanceVia") witState [Value.word 7]) :=
  managed_balanceVia_directY_logs (tok := 7) (gas := 100000)
    (fun s _ => by simp [witState, State.loadSlot, StorageMap.lookup?, witWorld, Verity.defaultState])
    (fun _ h => by simp [witState] at h) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by decide) rfl
    wit_worldRel
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h, fun _ => rfl⟩)
    (fun _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h)
    (fun _ _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h) rfl
    (fun _ => by change 0 < 2 ^ 256; decide)
    (fun _ _ h a => by simp [witAdversary, ByteExternalCall.Response.commit]; exact h a)

/-! ## Mutants -/

/-- **Mutant** (the library's): `balanceVia` with the wrong 4-byte selector, lifted. -/
theorem mutant_balanceViaWrongSelY_rejected :
    chkFnEY st { certBalanceViaY with body := .x (.base certBalanceViaWrongSel.body) }
      (body "balanceVia") (coreFn "balanceVia") = false := by
  decide +kernel

/-- A `restricted` entry point's fields and v3 post-modifier body, offered as an unrestricted certificate. -/
def certQuotaAsE : DFnCertEY :=
  ⟨some certQuota.guards, true, true, certQuota.params, [], certQuota.assume, [], ExamplesEntry.bodyY⟩

/-- **Mutant**: the unrestricted checker on a `restricted` entry point (its modifier is not certified). -/
theorem mutant_restrictedAsUnrestricted_rejected :
    chkFnEY st certQuotaAsE (body "setQuota") (coreFn "setQuota") = false := by
  decide +kernel

/-- `setQuota` with the access-control error additionally assumed at a width other than its declaration's. -/
def certYWide : DFnCertAY :=
  { ExamplesEntry.certY nCheck with
    assume := { (ExamplesEntry.certY nCheck).assume with errors := [("AccessManagedUnauthorized", [256])] } }

/-- **Mutant**: `chkFnAY` accepts the wide assumption (its obligation is then unprovable);
    `chkFnAYW` rejects it at the entry. -/
theorem mutant_wideErrorAssumption_rejected :
    chkFnAY st certYWide (body "setQuota") (coreFn "setQuota") = true ∧
      chkFnAYW st certYWide (body "setQuota") (coreFn "setQuota") = false := by
  decide +kernel

/-- The width check on a generic `(uint8, uint256)` error: `[8, 256]` accepted, `[256, 256]` rejected. -/
theorem errWidths_downcast :
    errWidthsOK [⟨"E", [.uintN 8, .uint256]⟩] { errors := [("E", [8, 256])] } = true ∧
      errWidthsOK [⟨"E", [.uintN 8, .uint256]⟩] { errors := [("E", [256, 256])] } = false ∧
      errWidthsOK [⟨"E", [.uint8, .uint256]⟩] { errors := [("E", [256, 256])] } = false := by
  decide +kernel

end VscExt.ExamplesE2E
