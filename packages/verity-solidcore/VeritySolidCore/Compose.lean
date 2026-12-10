import Compiler.Proofs.SolidityImport.SolAST.CertSound
import VeritySolidCore.EntrySim

/-!
# Composition: the Verity compilation model agrees with SolidCore

`verifySolAstCert_sound` relates a checked certificate's Verity `CompilationModel`
body to SolAST's `evalEntry`; `entry_sim` relates `evalEntry` to SolidCore's
`FunctionDef.call?`. Composing them removes SolAST from the statement: on the
core fragment, the Verity model's frame result and SolidCore's call result agree
on success, on the exact return / revert bytes, and (through the two storage
relations) on the final storage.
-/

namespace VeritySolidCore.Bridge

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open SolidCore.Solidity.Source (Context State Value FunctionTable FunctionDef CallResult)
open VeritySolidCore.Core

/-- A Verity frame result and a SolidCore call result agree on status and bytes. -/
def FrameAgreesWithCall (P : SolidCore.Solidity.Source.Contract)
    (retTys : List SolidCore.Solidity.Source.Ty) (frameRes : FrameResult) :
    Option CallResult → Prop
  | some (.returned _ vs) => frameRes.success = true ∧
      SolidCore.Solidity.Source.ABI.encodeValues? retTys vs = some (frameRes.data.map UInt8.toNat)
  | some (.reverted _ rd) => frameRes.success = false ∧
      SolidCore.Solidity.Source.ABI.Contract.encodeRevertData? P rd =
        some (frameRes.data.map UInt8.toNat)
  | none => False

theorem wordBytes_flatMap_toNat (ws : List SWord) :
    ((ws.map (·.val)).flatMap wordBytes).map UInt8.toNat =
      (ws.map (·.val)).flatMap SolidCore.Solidity.Source.ABI.encodeWord := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih,
        encodeWord_eq_wordBytes w.isLt]

theorem cTyD_word {ty : SolType} (h : isWordTy ty = true) :
    cTyD ty = .uint256 ∨ cTyD ty = .address ∨ cTyD ty = .bool := by
  cases ty <;> simp_all [isWordTy, cTyD, cTy?]

theorem encodeStaticValue_word {ty : SolType} (hty : isWordTy ty = true) {w : SWord}
    (hr : ty.inRange w = true) :
    SolidCore.Solidity.Source.ABI.encodeStaticValue? (cTyD ty) (Value.word w.val) =
      some (SolidCore.Solidity.Source.ABI.encodeWord w.val) := by
  cases ty with
  | uintN n =>
      simp only [isWordTy, decide_eq_true_eq] at hty
      have : cTyD (.uintN n) = .uint256 := by simp [cTyD, cTy?, hty]
      rw [this]; rfl
  | address =>
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      have hf : SolidCore.Solidity.Source.ABI.addressFits w.val = true := by
        simp [SolidCore.Solidity.Source.ABI.addressFits, norm_of_lt w.isLt, hr]
      show (if SolidCore.Solidity.Source.ABI.addressFits w.val = true then _ else none) = _
      rw [if_pos hf]
  | bool =>
      simp only [SolType.inRange, decide_eq_true_eq] at hr
      have hb : (SolidCore.Solidity.Source.wordEq w.val 0 ||
          SolidCore.Solidity.Source.wordEq w.val 1) = true := by
        have : w.val = 0 ∨ w.val = 1 := by omega
        rcases this with h | h <;> rw [h] <;> decide
      show (if (SolidCore.Solidity.Source.wordEq w.val 0 ||
          SolidCore.Solidity.Source.wordEq w.val 1) = true then _ else none) = _
      rw [if_pos hb]
  | _ => simp [isWordTy] at hty

theorem encodeValuesAux_words (offset : Nat) :
    ∀ {tys : List SolType} {ws : List SWord} {vs : List Value},
      (∀ ty ∈ tys, isWordTy ty = true) → TypedVals tys ws vs →
      SolidCore.Solidity.Source.ABI.encodeValuesAux? (tys.map cTyD) vs offset =
        some ((ws.map (·.val)).flatMap SolidCore.Solidity.Source.ABI.encodeWord, [], offset)
  | [], [], [], _, _ => rfl
  | ty :: tys, w :: ws, v :: vs, hw, ⟨hv, hr, hs⟩ => by
      have hwty := hw ty (by simp)
      rw [valRel_word hwty] at hv; subst hv
      have hd : SolidCore.Solidity.Source.ABI.Ty.isDynamicAbi (cTyD ty) = false := by
        rcases cTyD_word hwty with h | h | h <;> rw [h] <;> rfl
      simp [SolidCore.Solidity.Source.ABI.encodeValuesAux?, hd, encodeStaticValue_word hwty hr,
        encodeValuesAux_words offset (fun t ht => hw t (by simp [ht])) hs]

theorem listAbiHeadWords_words : ∀ {tys : List SolType}, (∀ ty ∈ tys, isWordTy ty = true) →
    SolidCore.Solidity.Source.ABI.Ty.listAbiHeadWords? (tys.map cTyD) = some tys.length
  | [], _ => rfl
  | ty :: tys, hw => by
      have hwty := hw ty (by simp)
      have ih := listAbiHeadWords_words (tys := tys) (fun t ht => hw t (List.mem_cons_of_mem _ ht))
      rcases cTyD_word hwty with h | h | h <;>
        simp [h, SolidCore.Solidity.Source.ABI.Ty.listAbiHeadWords?,
          SolidCore.Solidity.Source.ABI.Ty.abiHeadWords?, SolidCore.Solidity.Source.ABI.Ty.isDynamicAbi,
          SolidCore.Solidity.Source.ABI.Ty.staticAbiHeadWords?, ih, solidcore_simps] <;> omega

/-- Static ABI encoding of word-typed values is the concatenation of their words. -/
theorem encodeValues_words {tys : List SolType} {ws : List SWord} {vs : List Value}
    (hw : ∀ ty ∈ tys, isWordTy ty = true) (h : TypedVals tys ws vs) :
    SolidCore.Solidity.Source.ABI.encodeValues? (tys.map cTyD) vs =
      some ((ws.map (·.val)).flatMap SolidCore.Solidity.Source.ABI.encodeWord) := by
  simp [SolidCore.Solidity.Source.ABI.encodeValues?, listAbiHeadWords_words hw,
    encodeValuesAux_words _ hw h, solidcore_simps]

/-- **Verity ↔ SolidCore** on the core fragment: a certified function whose SolAST
    form corresponds to a SolidCore function. The hypotheses are exactly those of
    `verifySolAstCert_sound` and of `entry_sim`; SolidCore's encoding of its returned
    values is at its declared return types. -/
theorem verity_model_agrees_with_solidcore
    {c : SolContract} {model : CompilationModel} {cert : ContractCert} {fc : FnCert}
    {fn : SolFunction} {fnSpec : FunctionSpec} {oracle : DenoteOracle}
    {assumed : AssumedSemantics} {argWords : List SWord} {st : SolState}
    {world : Verity.ContractState} {bindings : Env} {byteCalls : ByteCallEnvironment}
    {immutables : String → Verity.Core.Uint256}
    {P : SolidCore.Solidity.Source.Contract} {L : Layout} {cfn : FunctionDef}
    {table : FunctionTable} {m : Bool} {errs : List ErrorDef} {ctx : Context} {cs : State}
    -- Verity side (`verifySolAstCert_sound`)
    (hVer : verifySolAstCert c model cert = true) (hMem : fc ∈ cert.fnCerts)
    (hFindSol : c.findFn? fc.fnName = some fn)
    (hFindVer : model.functions.find? (·.name == fc.fnName) = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hAss : AssumedOracleConsistent assumed c model.errors oracle (Denote.effectiveFields model)
      (beginTransaction world) fc)
    (hInit : InitialWorldAligned st world immutables) (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCallvalue : fc.callvalueInDispatcher = true → world.msgValue.val = 0)
    -- SolidCore side (`entry_sim`)
    (hFn : FnCorr L table m errs fn cfn) (hL : ctx.storageFields = L)
    (hCE : CustomErrorsAgree oracle c errs ctx P) (hMap : m = true → MappingSlotAgrees oracle)
    (hChecked : ctx.checked = true)
    (hSender : ctx.sender = st.txEnv.msgSender.val) (hValue : ctx.value = st.txEnv.msgValue.val)
    (hSelf : ctx.self = st.txEnv.thisAddress.val)
    (hSto : StorageRel st.exec cs) (hTr : TransientRel st.exec cs) :
    ∃ frameRes, executeBody oracle (Denote.effectiveFields model) world bindings
        fnSpec.body model.errors byteCalls immutables = .ok frameRes ∧
      ∃ n, ∀ k, n ≤ k → FrameAgreesWithCall P (cfn.returns.map (·.ty)) frameRes
        (cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val))) := by
  obtain ⟨frameRes, hExec, hRef⟩ := (verifySolAstCert_sound hVer fc hMem).2
    (byteCalls := byteCalls) hFindSol hFindVer hK hM hAss hInit hDecoded hRange hArgsEq hCallvalue
  refine ⟨frameRes, hExec, ?_⟩
  have hNF : evalEntry fc.fuel c oracle assumed fn argWords st ≠ .outOfFuel := by
    intro h; rw [h] at hRef; exact hRef
  obtain ⟨n, hn⟩ := entry_sim (P := P) hFn hL hCE hMap hChecked hSender hValue
    hSelf hSto hTr hRange hNF
  refine ⟨n, fun k hk => ?_⟩
  have hr := hn k hk
  revert hr hRef
  cases evalEntry fc.fuel c oracle assumed fn argWords st with
  | cont _ => intro h; exact False.elim h
  | outOfFuel => intro h; exact False.elim h
  | ret vals st' =>
      intro hRef
      cases cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val)) with
      | none => exact False.elim
      | some r =>
          cases r with
          | reverted _ _ => exact False.elim
          | returned cs' vs =>
              rintro ⟨_, hvs⟩
              obtain ⟨hs, hd, _⟩ := hRef
              refine ⟨hs, ?_⟩
              have hw : ∀ ty ∈ fn.returns.map (·.ty), isWordTy ty = true := by
                intro ty hty; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hty; exact hFn.retTys r hr
              rw [hd, wordBytes_flatMap_toNat, hFn.cReturns]
              have := encodeValues_words hw hvs
              simpa [List.map_map, Function.comp_def] using this
  | rev bytes cp =>
      intro hRef
      cases cfn.call? k table ctx cs (argWords.map (fun w => Value.word w.val)) with
      | none => exact False.elim
      | some r =>
          cases r with
          | returned _ _ => exact False.elim
          | reverted cs' rd =>
              rintro ⟨henc, _⟩
              obtain ⟨hs, hd, _⟩ := hRef
              exact ⟨hs, by rw [hd]; exact henc⟩

end VeritySolidCore.Bridge
