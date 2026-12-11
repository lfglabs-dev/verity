-- Generic library content. See README.md, section "Model copy links (v6)".
import VscExt.ExamplesCopyLink
import VscExt.EntryFZ
import VscExt.EntryFW
import VeritySolidCore.Examples.KeccakOracle

/-!
# The pointer getters end to end, with the custom error declared (generic)

`VscExt.ExamplesGet` and `VscExt.ExamplesCopyLink` certify the getter call's statement list in a
contract that declares no error (`P := {}`). The entry theorems' premise `hE` (`ErrorAgrees`) for
`NotInit` cannot be discharged against such a contract. Here the contract **declares**
`error NotInit(uint256)` (`stP`):

* the two getter shapes wrapped as an unrestricted entry point `f(id, a, b, c, d)`:
  - the v5 shape through `chkFnEZ` (`entryZ_ok`);
  - the v6 copy-link shape through `chkFnEW` (`entryW_ok`);
  both are decided in the kernel;
* `getEntryZ_direct` / `getEntryW_direct`: `directCertEZ_sound_logs` / `directCertEW_sound_logs`
  applied end to end, with `hE` DISCHARGED from the declaration (`errorAgrees_uint256`). What
  remains is the selector's Keccak fact `hSel`. For the real Keccak oracle that fact is checked by
  evaluation (`#guard`), as in the library's own examples.

So the revert path (`NotInit(id)` with SolidCore's ABI bytes) is covered non-vacuously.
-/

namespace VscExt.ExamplesE2EGet

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open EvmCompiler.Simulation
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.Ext.ExamplesPtr (S0)
open VscExt

set_option autoImplicit false

/-- SolidCore's selector of `NotInit(uint256)`. -/
def notInitSel : Nat := 4134000691

/-- SolidCore's declaration of `NotInit`. -/
def notInitDecl : ErrorDecl := ⟨"NotInit", notInitSel, [.uint256]⟩

/-- The contract declares the error. -/
def stP : DStatic := { ExamplesGet.st with P := { errorDecls := [notInitDecl] } }

/-- `f(id, a, b, c, d)`: the getter call and the statement after it. -/
def cfnF : FunctionDef :=
  { name := "f", selector? := none,
    params := [⟨"id", .uint256, false⟩, ⟨"a", .uint256, false⟩, ⟨"b", .uint256, false⟩,
      ⟨"c", .uint256, false⟩, ⟨"d", .uint256, false⟩],
    returns := [], body := .block ExamplesGet.cs }

def bodyZ : List Bytes.MStmt := [.mstore (.literal 64) (.literal 128)] ++ ExamplesGet.ms ++ [.stop]
def certZ : DFnCertEZ :=
  { guards := some [], fmp := true, void := true, params := S0.locals, assume := ExamplesGet.A,
    body := .block ExamplesGet.lcert }

def bodyW : List Bytes.MStmt := [.mstore (.literal 64) (.literal 128)] ++ ExamplesCopyLink.ms ++ [.stop]
def certW : DFnCertEW :=
  { guards := some [], fmp := true, void := true, params := S0.locals, assume := ExamplesGet.A,
    body := .block ExamplesCopyLink.lcert }

theorem entryZ_ok : chkFnEZ stP certZ bodyZ cfnF = true := by decide +kernel
theorem entryW_ok : chkFnEW stP certW bodyW cfnF = true := by decide +kernel

/-- **Mutant** (the model reverts with another word): the v6 entry is rejected. -/
theorem entryW_wrongErrArg_rejected :
    chkFnEW stP certW ([.mstore (.literal 64) (.literal 128)] ++
      ExamplesCopyLink.msWith ExamplesCopyLink.copyStmt [] "ma" ++ [.stop]) cfnF = false := by
  decide +kernel

theorem notInit_model : stP.errs.filter (·.name == "NotInit") = [⟨"NotInit", [.uint256]⟩] := rfl
theorem notInit_core : ABI.Contract.findErrorDecl? stP.P "NotInit" = some notInitDecl := rfl

-- The selector is the real one (Keccak, by evaluation).
#guard VeritySolidCore.Examples.KeccakOracle.selectorAgrees "NotInit(uint256)" notInitSel

theorem A_errors : ExamplesGet.A.errors = [("NotInit", [256])] := rfl
theorem notInit_sig : "NotInit(uint256)" = "NotInit" ++ "(uint256)" := by decide +kernel

/-- `hE` for this contract, from the declaration and the selector's Keccak fact. -/
theorem notInit_agrees {X : DCtx} (hP : X.P = stP.P) (herrs : X.errs = stP.errs)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle "NotInit(uint256)" notInitSel) :
    ∀ e ∈ ExamplesGet.A.errors, ErrorAgrees X e.1 e.2 := by
  intro e he
  rw [A_errors, List.mem_singleton] at he
  subst he
  exact errorAgrees_uint256 (herrs ▸ notInit_model) (hP ▸ notInit_core) rfl rfl (notInit_sig ▸ hSel)

/-- **The v5 getter end to end** (`directCertEZ_sound_logs`, `hE` discharged): for every storage,
    environment and arguments, status, bytes (the `NotInit(id)` revert included), storage and logs
    agree. Premises: the library's entry premises, the mapping Keccak fact, the selector's Keccak fact. -/
theorem getEntryZ_direct {gas : Nat} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stP.P.storageFields) (hImmL : ctx.immutableFields = stP.P.immutableFields)
    (hArgs : ArgsBound bindings (certZ.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hK : MappingKeccakAgrees oracle)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "NotInit(uint256)" notInitSel) :
    ∃ fr, executeBody oracle stP.fields world bindings bodyZ stP.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees stP.P (cfnF.returns.map (·.ty)) oracle stP.evs cs.events fr
          (callAns m ans stP.table ctx cfnF cs (ws.map Value.word)) :=
  directCertEZ_sound_logs entryZ_ok hS hWF hEnv hV0 hL hImmL hArgs hCd hwr hSeedCode hCorr hEvA hTxA hns
    hCode256 hCodeA (fun _ => hK) (notInit_agrees rfl rfl hSel) (fun h => absurd h (by decide))
    (fun _ h => by simp [certZ, ExamplesGet.A] at h) (fun _ h => by simp [certZ, ExamplesGet.A] at h)

/-- **The v6 copy-link getter end to end** (`directCertEW_sound_logs`, `hE` discharged). -/
theorem getEntryW_direct {gas : Nat} {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {imm : String → Verity.Core.Uint256} {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stP.P.storageFields) (hImmL : ctx.immutableFields = stP.P.immutableFields)
    (hArgs : ArgsBound bindings (certW.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hK : MappingKeccakAgrees oracle)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "NotInit(uint256)" notInitSel) :
    ∃ fr, executeBody oracle stP.fields world bindings bodyW stP.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees stP.P (cfnF.returns.map (·.ty)) oracle stP.evs cs.events fr
          (callAns m ans stP.table ctx cfnF cs (ws.map Value.word)) :=
  directCertEW_sound_logs entryW_ok hS hWF hEnv hV0 hL hImmL hArgs hCd hwr hSeedCode hCorr hEvA hTxA hns
    hCode256 hCodeA (fun _ => hK) (notInit_agrees rfl rfl hSel) (fun h => absurd h (by decide))
    (fun _ h => by simp [certW, ExamplesGet.A] at h) (fun _ h => by simp [certW, ExamplesGet.A] at h)

end VscExt.ExamplesE2EGet
