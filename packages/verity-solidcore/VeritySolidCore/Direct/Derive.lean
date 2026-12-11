import VeritySolidCore.Direct.Relations
import VeritySolidCore.Compose

/-!
# The direct statement from the two-link route

`direct_of_twoLink` derives `DirectAgreesNL` (the direct statement without logs: neither link
relates events) from link C (`verifySolAstCert_sound`) and link B
(`entry_sim`). The SolAST state is built from the Verity world (`mkInitialSolState`), so it
disappears from the statement: the hypotheses relate the Verity world and the SolidCore state
directly (`StorageAgrees`, `TransientClear`, `EnvAgrees`), and the conclusion gains post-state
storage agreement, assembled from link C's `WorldMatchesSolExec` and link B's `StorageRel`.
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source (Context State Value FunctionTable FunctionDef CallResult)
open VeritySolidCore.Bridge VeritySolidCore.Core

/-- A failed frame result is the rolled-back entry world. -/
theorem finishFrame_failure_world {initial : Verity.ContractState} {out : StmtOutcome}
    {fr : FrameResult} (h : finishFrame initial out = .ok fr) (hs : fr.success = false) :
    fr.world = initial := by
  cases out with
  | revertWithData bytes => cases h; rfl
  | stop final =>
      simp only [finishFrame] at h
      split at h
      · cases h; cases hs
      · split at h
        · cases h
        · cases h; cases hs
  | «return» v final => cases h; cases hs
  | «continue» _ => cases h
  | revert => cases h

/-- A failed frame is rolled back to the transaction's entry world. -/
theorem executeBody_failure_world {oracle : DenoteOracle} {fields : List Field}
    {world : Verity.ContractState} {bindings : Env} {body : List Stmt} {errors : List ErrorDef}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {fr : FrameResult}
    (h : executeBody oracle fields world bindings body errors bc imm = .ok fr)
    (hs : fr.success = false) : fr.world = beginTransaction world :=
  finishFrame_failure_world h hs

/-- Link B's storage relation and link C's world relation compose to `StorageAgrees`. -/
theorem storageAgrees_of_links {sx : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.SolcoreExecState}
    {w : Verity.ContractState} {cs : State} (hW : WorldMatchesSolExec sx w)
    (hR : StorageRel sx cs) : StorageAgrees w cs := by
  intro s hs
  rw [hR ⟨s, hs⟩]
  exact hW.storage_eq ⟨s, hs⟩

/-- The SolAST entry state built from the Verity world is related to the SolidCore state. -/
theorem initial_storageRel {world : Verity.ContractState} {imm : String → Verity.Core.Uint256}
    {cs : State} (hS : StorageAgrees world cs) :
    StorageRel (mkInitialSolState world imm).exec cs := fun slot => by
  rw [hS slot.val slot.isLt]
  exact ((mkInitialSolState_aligned world imm).storage_eq slot).symm

theorem initial_transientRel {world : Verity.ContractState} {imm : String → Verity.Core.Uint256}
    {cs : State} (hT : TransientClear cs) :
    TransientRel (mkInitialSolState world imm).exec cs := fun slot => by
  rw [hT slot.val slot.isLt, (mkInitialSolState_aligned world imm).transient_zero slot]

/-- The returned case of the composition. -/
theorem resultAgrees_ret {L : Layout} {table : FunctionTable} {m : Bool}
    {errs : List ErrorDef} {fn : SolFunction} {cfn : FunctionDef}
    {P : SolidCore.Solidity.Source.Contract} {fr : FrameResult} {vals : List SWord}
    {st' : SolState} {cs' : State} {vs : List Value}
    (hFn : FnCorr L table m errs fn cfn)
    (hRef : SolOutcomeRefinesFrameResult a (.ret vals st') fr)
    (hRel : StorageRel st'.exec cs' ∧ TypedVals (fn.returns.map (·.ty)) vals vs) :
    ResultAgreesNL P (cfn.returns.map (·.ty)) fr (some (.returned cs' vs)) := by
  obtain ⟨hs, hd, hW⟩ := hRef
  refine ⟨hs, ?_, storageAgrees_of_links hW hRel.1⟩
  have hw : ∀ ty ∈ fn.returns.map (·.ty), isWordTy ty = true := by
    intro ty hty; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hty; exact hFn.retTys r hr
  rw [hd, wordBytes_flatMap_toNat, hFn.cReturns]
  have := encodeValues_words hw hRel.2
  simpa [List.map_map, Function.comp_def] using this

/-- The two links' outcome relations give the direct result relation. -/
theorem resultAgrees_of_links {L : Layout} {table : FunctionTable} {m : Bool}
    {errs : List ErrorDef} {fn : SolFunction} {cfn : FunctionDef}
    {P : SolidCore.Solidity.Source.Contract} {oracle : DenoteOracle} {fields : List Field}
    {world : Verity.ContractState} {bindings : Env} {body : List Stmt} {merrs : List ErrorDef}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {fr : FrameResult}
    {cs : State} {a : Compiler.Proofs.SolidityImport.Solcore.ContractRuntime.Address}
    {o : SolOutcome} {r : Option CallResult}
    (hFn : FnCorr L table m errs fn cfn)
    (hExec : executeBody oracle fields world bindings body merrs bc imm = .ok fr)
    (hS : StorageAgrees world cs) (hRef : SolOutcomeRefinesFrameResult a o fr)
    (hr : EntryResultRel P (fn.returns.map (·.ty)) cs o r) :
    ResultAgreesNL P (cfn.returns.map (·.ty)) fr r := by
  cases o with
  | cont _ => exact False.elim hRef
  | outOfFuel => exact False.elim hRef
  | ret vals st' =>
      rcases r with _ | ⟨cs', vs⟩ | ⟨_, _⟩
      · exact False.elim hr
      · exact resultAgrees_ret hFn hRef hr
      · exact False.elim hr
  | rev bytes cp =>
      rcases r with _ | ⟨_, _⟩ | ⟨cs', rd⟩
      · exact False.elim hr
      · exact False.elim hr
      · obtain ⟨henc, rfl⟩ := hr
        obtain ⟨hs, hd, _⟩ := hRef
        refine ⟨hs, by rw [hd]; exact henc, ?_⟩
        rw [executeBody_failure_world hExec hs]
        exact storageAgrees_begin hS

/-- **Derivation lemma.** The two links give the direct statement. Hypotheses: those of link C
    (certificate, lookups, oracle facts, decoded calldata, parameter ranges, call value) and of
    link B (correspondence, layout, custom errors, mapping Keccak), with the SolAST state
    replaced by direct agreement of the Verity world and the SolidCore state. -/
theorem direct_of_twoLink
    {c : SolContract} {model : CompilationModel} {cert : ContractCert} {fc : FnCert}
    {fn : SolFunction} {fnSpec : FunctionSpec} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {argWords : List SWord}
    {world : Verity.ContractState} {bindings : Env} {byteCalls : ByteCallEnvironment}
    {immutables : String → Verity.Core.Uint256}
    {P : SolidCore.Solidity.Source.Contract} {L : Layout} {cfn : FunctionDef}
    {table : FunctionTable} {m : Bool} {errs : List ErrorDef} {ctx : Context} {cs : State}
    (hVer : verifySolAstCert c model cert = true) (hMem : fc ∈ cert.fnCerts)
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0)
    (hFn : FnCorr L table m errs fn cfn) (hL : ctx.storageFields = L)
    (hCE : CustomErrorsAgree oracle c errs ctx P) (hMap : m = true → MappingSlotAgrees oracle)
    (hS : StorageAgrees world cs) (hT : TransientClear cs) (hEnv : EnvAgrees world ctx) :
    DirectAgreesNL oracle (Denote.effectiveFields model) model.errors fnSpec.body P table cfn
      world bindings byteCalls immutables ctx cs (argWords.map (fun w => Value.word w.val)) := by
  have hInit := mkInitialSolState_aligned world immutables
  obtain ⟨fr, hExec, hRef⟩ := (verifySolAstCert_sound hVer fc hMem).2
    (byteCalls := byteCalls) hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq hCallvalue
  refine ⟨fr, hExec, ?_⟩
  have hNF : evalEntry fc.fuel c oracle assumed fn argWords
      (mkInitialSolState world immutables) ≠ .outOfFuel := by
    intro h; rw [h] at hRef; exact hRef
  obtain ⟨n, hn⟩ := entry_sim (P := P) hFn hL hCE hMap hEnv.checked
    (hEnv.sender.trans hInit.msgSender_eq.symm) (hEnv.value.trans hInit.msgValue_eq.symm)
    (hEnv.self.trans hInit.thisAddress_eq.symm) (initial_storageRel hS)
    (initial_transientRel hT) hRange hNF
  exact ⟨n, fun k hk => resultAgrees_of_links hFn hExec hS hRef (hn k hk)⟩

end VeritySolidCore.Direct
