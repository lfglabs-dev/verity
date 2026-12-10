import VeritySolidCore.Direct.Gen
import VeritySolidCore.Examples.VaultCore
import Contracts.SolidityImportSmoke.SolAstCert.Vault

/-!
# The ERC-7201 vault, by the direct checker

The model is the one `solidity_import` emits for `Vault.sol` (`vaultImp.model`, built in this
module's import); the SolidCore function is SolidCore's own lowering (`vaultCore`, checked
against its front end by `#guard` in `Examples/VaultCore.lean`). Each function is discharged by
a certificate checked with `decide +kernel` and `directCert_sound`; no SolAST is involved.
-/

namespace VeritySolidCore.Direct.Examples.Vault

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Examples.VaultCore
open Contracts.SolidityImportSmoke.SolAstCert.Vault

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((vaultImp.model.functions.find? (·.name == n)).map (·.body)).getD []

/-- The static context: the model's effective fields and errors, SolidCore's contract. -/
def st : DStatic := DStatic.mk (effectiveFields vaultImp.model) vaultImp.model.errors vaultCore
  vaultCore.table vaultImp.model.events true none

/-- `total()`: getter prelude, then a whole-word read of member 0 of the namespace struct. -/
def totalCert : DFnCert where
  rets := [.uintN 256]
  body := .block (.cons 0 .skip (.exit (.block (.getter "raw_slot" (.exit (.ret1
    (.cleanup (.letT (.letT (.packed "_verity_raw_storage" 0 32 (.member0 (.root 0))))))))))))

/-- `amountOf(owner)`: entry prologue (range check of `owner`), getter prelude, mapping entry
    keyed by `owner`, packed `uint128` member 0, the model's double mask. -/
def amountOfCert : DFnCert where
  guards := some [(0, 160)]
  params := [⟨"owner", "owner", 160, false⟩]
  rets := [.uintN 128]
  assume := { mappings := true }
  body := .block (.cons 0 .skip (.cons 0 .skip (.exit (.block (.getter "raw_slot" (.exit (.ret1
    (.cleanup (.letT (.mask 128 (.letT (.packed "_verity_raw_storage" 0 16
      (.member0 (.mapping 0 (.member (.root 0)) (.loc 0)))))))))))))))

theorem total_cert : chkFn st totalCert (body "total") totalCore = true := by decide +kernel

theorem amountOf_cert : chkFn st amountOfCert (body "amountOf") amountOfCore = true := by
  decide +kernel

/-- **`total()`**, direct: for every caller and every storage. -/
theorem vault_total_direct {oracle : DenoteOracle} {ctx : Context} {world : Verity.ContractState}
    {bindings : Env} {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = vaultCore.storageFields) :
    DirectAgrees oracle (effectiveFields vaultImp.model) vaultImp.model.errors
      vaultImp.model.events (body "total")
      vaultCore vaultCore.table totalCore world bindings bc imm ctx cs [] :=
  directCert_sound (ws := []) total_cert hS hEnv hV0 hL trivial (fun _ h => absurd h nofun)
    nofun nofun nofun nofun nofun

/-- **`amountOf(owner)`**, direct: for every caller, every storage and every `owner` below
    `2^160` bound by the model and passed in calldata. -/
theorem vault_amountOf_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {w : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = vaultCore.storageFields)
    (hb : lookupValue bindings "owner" = w) (hw : w < 2 ^ 160)
    (hcd : world.calldata[0]? = some w) (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields vaultImp.model) vaultImp.model.errors
      vaultImp.model.events (body "amountOf")
      vaultCore vaultCore.table amountOfCore world bindings bc imm ctx cs [Value.word w] :=
  directCert_sound (ws := [w]) amountOf_cert hS hEnv hV0 hL ⟨hb, hw, trivial⟩
    (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; exact hcd)
    (fun _ => hK) nofun nofun nofun nofun

/-! ## Generated certificates (`Gen.lean`): no hand-written certificate needed -/

theorem total_gen : chkFn st (genFn st (body "total") totalCore) (body "total") totalCore = true := by
  decide +kernel

theorem amountOf_gen :
    chkFn st (genFn st (body "amountOf") amountOfCore) (body "amountOf") amountOfCore = true := by
  decide +kernel

theorem amountOf_gen_params :
    (genFn st (body "amountOf") amountOfCore).params.map (fun l => (l.m, l.bits)) =
      [("owner", 160)] := by decide +kernel

theorem amountOf_gen_errors : (genFn st (body "amountOf") amountOfCore).assume.errors = [] := by
  decide +kernel

/-- `amountOf`, with the generated certificate. -/
theorem vault_amountOf_direct_gen {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {w : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = vaultCore.storageFields)
    (hb : lookupValue bindings "owner" = w) (hw : w < 2 ^ 160)
    (hcd : world.calldata[0]? = some w) (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields vaultImp.model) vaultImp.model.errors
      vaultImp.model.events (body "amountOf")
      vaultCore vaultCore.table amountOfCore world bindings bc imm ctx cs [Value.word w] :=
  directCert_sound (ws := [w]) amountOf_gen hS hEnv hV0 hL (amountOf_gen_params ▸ ⟨hb, hw, trivial⟩)
    (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; exact hcd)
    (fun _ => hK) (by rw [amountOf_gen_errors]; exact nofun)
    (fun h => absurd h (by decide +kernel)) (forall_mem_of_isEmpty (by decide +kernel))
    (forall_mem_of_isEmpty (by decide +kernel))

/-! ## Mutants: the checker rejects them -/

/-- A certificate reading member 1 (`since`) instead of 0. -/
def mutant_field_cert : DFnCert := { amountOfCert with
  body := .block (.cons 0 .skip (.cons 0 .skip (.exit (.block (.getter "raw_slot" (.exit (.ret1
    (.cleanup (.letT (.mask 128 (.letT (.packed "_verity_raw_storage" 0 16
      (.member (.mapping 0 (.member (.root 0)) (.loc 0))))))))))))))) }

theorem mutant_field_rejected :
    chkFn st mutant_field_cert (body "amountOf") amountOfCore = false := by decide +kernel

/-- The SolidCore side reading the `since` member (ordinal 1) of the position. -/
def mutantCore : SolidCore.Solidity.Source.FunctionDef :=
  { amountOfCore with
    body := .block [.skip, .skip, .block (VeritySolidCore.Core.getterPrelude
      "__internal__vault()#[]" "_ret__vault_0" "_sol_hoist_0" ++
      [.returnValues [.castOp .uintCleanup 128 (.index (.index (.index (.var "_sol_hoist_0")
        (.word 1)) (.var "owner")) (.word 1))]])] }

theorem mutant_core_rejected : chkFn st amountOfCert (body "amountOf") mutantCore = false := by
  decide +kernel

/-- A model that forgets the entry range check of `owner`. -/
theorem mutant_prologue_rejected :
    chkFn st amountOfCert ((body "amountOf").eraseIdx 1) amountOfCore = false := by decide +kernel

end VeritySolidCore.Direct.Examples.Vault
