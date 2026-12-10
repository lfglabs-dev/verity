import VeritySolidCore.Compose
import VeritySolidCore.Checker
import VeritySolidCore.Examples.VaultCore
import VeritySolidCore.Examples.KeccakOracle
import Contracts.SolidityImportSmoke.SolAstCert.Vault

/-!
# The ERC-7201 vault: Verity model ↔ SolidCore, composed across both links

`Contracts/SolidityImportSmoke/SolAstCert/Vault.sol` keeps its state in an ERC-7201
namespace reached through the one-line assembly getter, with a mapping from `address` to
a struct of three packed members. Link C (Verity's `solidity_import` model ↔ SolAST) is
the kernel-checked certificate `vault_cert_valid` of that module. Link B (SolAST ↔
SolidCore) is `entry_sim`, instantiated through `fnCorr?` decided in the kernel on the
reified literal (`vaultSol`, checked against `ReifyJson`) and SolidCore's lowering
(`vaultCore`, checked against SolidCore's front end). Both inputs come from solc 0.8.35.

The composed theorems (`vault_total_agrees`, `vault_amountOf_agrees`) say: for every
caller, every storage and every `owner` word that passes ABI validation, the Verity
model's `executeBody` succeeds, and its success flag and returned bytes are SolidCore's
`FunctionDef.call?` result ABI-encoded. Their hypotheses are those of link C (the initial
world, the decoded calldata, the Keccak facts of the oracle) and of link B (the SolidCore
context matches the SolAST transaction, and, for the mapping read, the oracle's mapping
slot is SolidCore's Keccak). `KeccakOracle.keccakOracle` satisfies every oracle hypothesis.
-/

namespace VeritySolidCore.Examples.VaultBridge

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Bridge VeritySolidCore.Core
open VeritySolidCore.Examples.VaultCore
open Contracts.SolidityImportSmoke.SolAstCert.Vault

/-- A placeholder for a missing function (never used: the lookups below succeed). -/
def noFn : SolFunction :=
  { name := "", selector := none, visibility := .external_, isPayable := false,
    isView := false, isPure := false, params := [], returns := [], modifiers := [], body := [] }

/-- The reified SolAST function named `n`. -/
def solFn (n : String) : SolFunction := (vaultSol.findFn? n).getD noFn

abbrev totalSol : SolFunction := solFn "total"
abbrev amountOfSol : SolFunction := solFn "amountOf"

theorem findFn_total : vaultSol.findFn? "total" = some totalSol := rfl
theorem findFn_amountOf : vaultSol.findFn? "amountOf" = some amountOfSol := rfl

/-! ## Link B, per function: decided in the kernel -/

theorem total_fnCorr :
    FnCorr vaultCore.storageFields vaultCore.table false [] totalSol totalCore :=
  fnCorr?_sound (by decide +kernel)

theorem amountOf_fnCorr :
    FnCorr vaultCore.storageFields vaultCore.table true [] amountOfSol amountOfCore :=
  fnCorr?_sound (by decide +kernel)

/-- Neither function raises a custom error, so the correspondence uses no error
    declaration and the error agreement is empty (no selector hypothesis). -/
theorem vault_noErrors {oracle : DenoteOracle} {ctx : Context} :
    CustomErrorsAgree oracle vaultSol [] ctx vaultCore := fun _ hd => absurd hd List.not_mem_nil

/-! ## The SolidCore context of a call -/

/-- The SolidCore call context matches the SolAST transaction: the layout of the lowered
    contract, checked arithmetic, caller / value / address, and storage. -/
structure VaultCtx (ctx : Context) (st : SolState) (cs : State) : Prop where
  layout : ctx.storageFields = vaultCore.storageFields
  checked : ctx.checked = true
  sender : ctx.sender = st.txEnv.msgSender.val
  value : ctx.value = st.txEnv.msgValue.val
  self : ctx.self = st.txEnv.thisAddress.val
  storage : StorageRel st.exec cs
  transient : TransientRel st.exec cs

/-! ## Verity model ↔ SolidCore -/

/-- The certificate of `amountOf`. -/
def amountOfCert : FnCert := vaultCert.fnCerts[1]'(by decide)

/-- The certificate of `total`. -/
def totalCert : FnCert := vaultCert.fnCerts[0]'(by decide)

/-- **`amountOf(owner)`**: the Verity model and SolidCore agree on success and on the
    returned bytes, for every `owner` below `2^160`. -/
theorem vault_amountOf_agrees {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {owner : SWord} {st : SolState} {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {fnSpec : FunctionSpec} {ctx : Context} {cs : State}
    (hFindVer : vaultImp.model.functions.find? (·.name == "amountOf") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hMap : MappingSlotAgrees oracle)
    (hInit : InitialWorldAligned st world immutables) (hDecoded : DecodedCall fnSpec world bindings)
    (hOwner : owner.val < 2 ^ 160)
    (hArgsEq : ∀ i (hi : i < [owner].length) (hc : i < world.calldata.length),
      [owner][i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : world.msgValue.val = 0) (H : VaultCtx ctx st cs) :
    ∃ frameRes, executeBody oracle (Denote.effectiveFields vaultImp.model) world bindings
        fnSpec.body vaultImp.model.errors byteCalls immutables = .ok frameRes ∧
      ∃ n, ∀ k, n ≤ k → FrameAgreesWithCall vaultCore [SolidCore.Solidity.Source.Ty.uint256]
        frameRes (amountOfCore.call? k vaultCore.table ctx cs [Value.word owner.val]) :=
  verity_model_agrees_with_solidcore (fc := amountOfCert) (assumed := assumed)
    vault_cert_valid (List.getElem_mem _) findFn_amountOf hFindVer hK hM
    (assumedOracleConsistent_of_body_empty _ _ _ _ _ _ (by decide)) hInit hDecoded
    (by rw [show amountOfSol.params = [{ name := "owner", ty := .address }] from rfl]
        simpa [SolType.inRange] using hOwner) hArgsEq
    (fun _ => hCallvalue) amountOf_fnCorr H.layout vault_noErrors
    (fun _ => hMap) H.checked H.sender H.value H.self H.storage H.transient

/-- **`total()`**: the Verity model and SolidCore agree on success and on the returned
    bytes (no mapping is read, so no mapping-slot hypothesis). -/
theorem vault_total_agrees {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {st : SolState} {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {fnSpec : FunctionSpec} {ctx : Context} {cs : State}
    (hFindVer : vaultImp.model.functions.find? (·.name == "total") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hInit : InitialWorldAligned st world immutables) (hDecoded : DecodedCall fnSpec world bindings)
    (hCallvalue : world.msgValue.val = 0) (H : VaultCtx ctx st cs) :
    ∃ frameRes, executeBody oracle (Denote.effectiveFields vaultImp.model) world bindings
        fnSpec.body vaultImp.model.errors byteCalls immutables = .ok frameRes ∧
      ∃ n, ∀ k, n ≤ k → FrameAgreesWithCall vaultCore [SolidCore.Solidity.Source.Ty.uint256]
        frameRes (totalCore.call? k vaultCore.table ctx cs []) :=
  verity_model_agrees_with_solidcore (fc := totalCert) (assumed := assumed) (argWords := [])
    vault_cert_valid (List.getElem_mem _) findFn_total hFindVer hK hM
    (assumedOracleConsistent_of_body_empty _ _ _ _ _ _ (by decide)) hInit hDecoded rfl
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun _ => hCallvalue) total_fnCorr H.layout vault_noErrors
    nofun H.checked H.sender H.value H.self H.storage H.transient

end VeritySolidCore.Examples.VaultBridge
