-- Generic library content. See README.md, section "Unrestricted entry points (v4)".
import VscExt.ExamplesE2E

/-!
# An unrestricted entry point with a v3 body that EMITS an event (generic)

The library's managed-quota example function without its access-control modifier: an unrestricted
entry (`chkFnEY`) whose body certificate is the v3 `ExamplesEntry.bodyY` (not a wrapped library
body), and which emits `QuotaUpdated`. `emitting_chk` is decided by the kernel; `emitting_logs`
applies `directCertEY_sound_logs` end to end.

The log relation in the conclusion (`ResultAgrees`, logs included) is the agreement of the
contract's OWN ordered log series: topics and data. It has no emitter address, and logs emitted by
external callees are not related. The entry selector / dispatcher is outside the statement: the
theorem is about one `FunctionDef` called directly.
-/

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VscExt
open VeritySolidCore.Direct.Examples.Managed
open VeritySolidCore.Direct.Examples.ImportedManagedCore
open Contracts.SolidityImportSmoke.SolAstCert.Managed
open EvmCompiler.Simulation

set_option autoImplicit false

namespace VscExt.ExamplesE2EEv
abbrev MS := VeritySolidCore.Direct.Bytes.MStmt
def bodyQ : List MS := VeritySolidCore.Direct.Examples.Managed.body "setQuota"
def restQ : List MS := (chkPrologue (some certQuota.guards) true bodyQ).getD []
def postQ : SolidCore.Solidity.Source.Stmt := match ozModBody? (coreFn "setQuota").body with | some (_, _, p) => p | none => .skip
def cfnU : FunctionDef := { coreFn "setQuota" with body := postQ }
def bodyU : List MS := prologueOf (some certQuota.guards) true ++ restQ.drop certQuota.slLen
def certU : DFnCertEY :=
  { guards := some certQuota.guards, fmp := true, void := true, params := certQuota.params, rets := [],
    assume := certQuota.assume, noAlias := [], body := ExamplesEntry.bodyY }

theorem emitting_chk : chkFnEY VeritySolidCore.Direct.Examples.Managed.st certU bodyU cfnU = true := by
  decide +kernel

theorem emitting_logs {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {q gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (hq : lookupValue bindings "newQuota" = q) (hq' : q < 2 ^ 256)
    (hCd : world.calldata[0]? = some q)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256]) :
    ∃ fr, executeBody oracle (effectiveFields managedImp.model) world bindings bodyU
        managedImp.model.errors ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees core (cfnU.returns.map (·.ty)) oracle managedImp.model.events cs.events fr
          (callAns m ans core.table ctx cfnU cs [Value.word q]) :=
  directCertEY_sound_logs (ws := [q]) emitting_chk hS hWF hEnv hV0 hL hImmL
    ⟨hq, hq', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hwr hSeedCode hCorr hEvA hTxA hns hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ h => by cases h) (fun e he => by simp [certU, certQuota] at he; subst he; exact hEvQuota) st_subOK

end VscExt.ExamplesE2EEv
