import VeritySolidCore.Direct.Derive
import VeritySolidCore.Examples.VaultBridge

/-!
# The ERC-7201 vault in the direct form, by the two-link route

`vault_total_agrees` / `vault_amountOf_agrees` (`Examples/VaultBridge.lean`) restated as the
direct statement `DirectAgrees` through `direct_of_twoLink`: no SolAST state in the
hypotheses, post-state storage in the conclusion. The direct certificate checker proves the
same statements independently (`Direct/Examples/Vault.lean`).
-/

namespace VeritySolidCore.Direct.Examples.VaultTwoLink

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Bridge VeritySolidCore.Direct
open VeritySolidCore.Examples.VaultCore VeritySolidCore.Examples.VaultBridge
open Contracts.SolidityImportSmoke.SolAstCert.Vault

/-- **`amountOf(owner)`**, direct form, by the two links. -/
theorem vault_amountOf_direct_twoLink {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {owner : SWord} {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {fnSpec : FunctionSpec} {ctx : Context} {cs : State}
    (hFindVer : vaultImp.model.functions.find? (·.name == "amountOf") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hMap : MappingSlotAgrees oracle) (hDecoded : DecodedCall fnSpec world bindings)
    (hOwner : owner.val < 2 ^ 160)
    (hArgsEq : ∀ i (hi : i < [owner].length) (hc : i < world.calldata.length),
      [owner][i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : world.msgValue.val = 0) (hL : ctx.storageFields = vaultCore.storageFields)
    (hS : StorageAgrees world cs) (hT : TransientClear cs) (hEnv : EnvAgrees world ctx) :
    DirectAgreesNL oracle (effectiveFields vaultImp.model) vaultImp.model.errors fnSpec.body
      vaultCore vaultCore.table amountOfCore world bindings byteCalls immutables ctx cs
      [Value.word owner.val] :=
  direct_of_twoLink (fc := amountOfCert) (assumed := assumed) (argWords := [owner])
    vault_cert_valid (List.getElem_mem _) findFn_amountOf hFindVer hK hM
    (assumedOracleConsistent_of_body_empty _ _ _ _ _ _ (by decide)) hDecoded
    (by rw [show amountOfSol.params = [{ name := "owner", ty := .address }] from rfl]
        simpa [SolType.inRange] using hOwner) hArgsEq
    (fun _ => hCallvalue) amountOf_fnCorr hL vault_noErrors (fun _ => hMap) hS hT hEnv

/-- **`total()`**, direct form, by the two links. -/
theorem vault_total_direct_twoLink {oracle : DenoteOracle} {assumed : AssumedSemantics}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    {fnSpec : FunctionSpec} {ctx : Context} {cs : State}
    (hFindVer : vaultImp.model.functions.find? (·.name == "total") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hCallvalue : world.msgValue.val = 0) (hL : ctx.storageFields = vaultCore.storageFields)
    (hS : StorageAgrees world cs) (hT : TransientClear cs) (hEnv : EnvAgrees world ctx) :
    DirectAgreesNL oracle (effectiveFields vaultImp.model) vaultImp.model.errors fnSpec.body
      vaultCore vaultCore.table totalCore world bindings byteCalls immutables ctx cs [] :=
  direct_of_twoLink (fc := totalCert) (assumed := assumed) (argWords := [])
    vault_cert_valid (List.getElem_mem _) findFn_total hFindVer hK hM
    (assumedOracleConsistent_of_body_empty _ _ _ _ _ _ (by decide)) hDecoded rfl
    (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun _ => hCallvalue) total_fnCorr hL vault_noErrors nofun hS hT hEnv

end VeritySolidCore.Direct.Examples.VaultTwoLink
