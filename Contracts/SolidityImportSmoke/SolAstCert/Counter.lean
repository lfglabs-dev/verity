import Compiler.SolidityImport.Import
import Compiler.Proofs.SolidityImport.SolAST.Compose
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Certified link for an imported model: a counter (kernel-checked)

`Counter.sol` has one `uint256` state variable, a `view` getter, and a setter with a
custom-error `require` and a checked addition. The Verity model is the one the real
`solidity_import` macro produces from it (`counterImp.model`), not a hand-written model:

* every operand is let-bound to an importer temporary (`_verity_slice_tmp_*`);
* the field is addressed by name (`Expr.storage` / `Stmt.setStorage`);
* there is no `msg.value` guard in the bodies: the model's dispatcher rejects call value for a
  nonpayable `FunctionSpec`, so the certificates use `callvalueInDispatcher`.

`counterSol` is `ReifyJson`'s reading of solc's standard-JSON output (`Counter.out.json`, from
`Counter.in.json`), checked by `#guard`. `counterCert` is the output of
`CertGen.generateContractCert counterSol counterImp.model`. The kernel checks it
(`counter_cert_valid`); `counter_refines` instantiates `verifySolAstCert_sound`. Two semantic
mutants are rejected: a model whose bound check is off by one (`mutant_model_bound_rejected`)
and a source whose setter does not add (`mutant_source_store_rejected`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Counter

open Compiler.CompilationModel
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.Proofs.SolidityImport.SolAST.Proofs.StorageLayout

solidity_profile counterBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import counterImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Counter.sol"
    using counterBuild
  contract Counter
  function get()
  function add(uint256)

/-- `Counter` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def counterSol : SolContract :=
  { name := "Counter"
    solcVersion := "0.8.35"
    structs := [

    ]
    errors := [
    { name := "Unused", params := [.address] },
    { name := "TooLarge", params := [.uint256] }
    ]
    immutables := [

    ]
    modifiers := [

    ]
    functions := [
    { name := "get"
      selector := (some 1833756220)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := []
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.returnStmts [(.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256))])
      ] },
    { name := "add"
      selector := (some 268690130)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "delta", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.reqError (.binOp .lt (.uintN 256) false (.var "delta" (.uintN 256)) (.lit (Word.ofNatModulo 1000) (.uintN 256))) "TooLarge" [(.var "delta" (.uintN 256))]),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.binOp .add (.uintN 256) true (.storageRead (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256)) (.var "delta" (.uintN 256))))
      ] }
    ] }

/-- solc standard-JSON output for `Counter.sol`. -/
def standardJson : String := include_str "Counter.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "Counter" with
      | .ok c => toString (repr c) == toString (repr counterSol)
      | .error _ => false
  | .error _ => false

/-- Certificate produced by `CertGen.generateContractCert counterSol counterImp.model`. -/
def counterCert : ContractCert :=
  { contractName := "Counter"
    solcVersion := "0.8.35"
    fnCerts := [
    { fnName := "get"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      paramBindings := []
      bodyCert :=
        (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_0" (.storage "count") (.directStorageRead "count")))
      assumedTags := [] },
    { fnName := "add"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      paramBindings := [("delta", "delta")]
      bodyCert :=
        (.seq
          (.reqErrorDirect (.withDeadTempLet "_verity_slice_tmp_0" (.lt (.param "delta") (.literal 1000)) (.binOpPure (.var "delta" false) .lit)) (.cons (.var "delta" false) .nil))
          (.directStorageWrite "count" (.withDeadTempLet "_verity_slice_tmp_3" (.localVar "_verity_slice_tmp_2") (.binOpCheckedArith (.withDeadTempLet "_verity_slice_tmp_1" (.storage "count") (.directStorageRead "count")) (.var "delta" false) "_verity_slice_tmp_2" none))))
      assumedTags := [] }
    ] }

/-- Kernel-checked validation of the generated certificate against the imported model. -/
theorem counter_cert_valid :
    verifySolAstCert counterSol counterImp.model counterCert = true := by
  decide +kernel

/-- Every certified entry point of the imported model refines its SolAST function
    (`verifySolAstCert_sound` applied to `counter_cert_valid`). -/
theorem counter_refines : Compose.SolAstCertRefines counterSol counterImp.model counterCert :=
  Compose.verifySolAstCert_refines counter_cert_valid

/-- The certificate of `add` (the second entry of `counterCert`). -/
def addCert : FnCert :=
  match counterCert.fnCerts with
  | _ :: a :: _ => a
  | _ => { fnName := "", fuel := 0, bodyCert := .nil }

theorem addCert_mem : addCert ∈ counterCert.fnCerts := List.Mem.tail _ (List.Mem.head _)

/-- `add` of the imported model refines SolAST's `add`, for any oracle and any call with
    zero call value (the model's dispatcher rejects a nonzero one), from
    `verifySolAstCert_sound` and the kernel-checked certificate. -/
theorem counter_add_refines
    {oracle : DenoteOracle} (assumed : AssumedSemantics)
    {fn : SolFunction} {fnSpec : FunctionSpec}
    {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hFindSol : counterSol.findFn? "add" = some fn)
    (hFindVer : counterImp.model.functions.find? (·.name == "add") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hValue : world.msgValue.val = 0) :
    ∃ frameRes,
      executeBody oracle (Denote.effectiveFields counterImp.model)
        world bindings fnSpec.body counterImp.model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry addCert.fuel counterSol oracle assumed fn argWords sState) frameRes :=
  verifyFnCert_sound_proved assumed
    ((verifySolAstCert_sound counter_cert_valid addCert addCert_mem).1) rfl
    hFindSol hFindVer hK hM hInit hDecoded hRange hArgsEq (fun _ => hValue)

/-- Replace the body of model function `name`. -/
def withModelBody (m : CompilationModel) (name : String) (body : List Stmt) : CompilationModel :=
  { m with functions := m.functions.map fun f =>
      if f.name == name then { f with body := body } else f }

/-- The imported body of `add` with its bound `delta < 1000` weakened to `delta < 1001`. -/
def addOffByOne : List Stmt :=
  ((counterImp.model.functions.find? (·.name == "add")).map (·.body)).getD [] |>.map fun s =>
    match s with
    | .letVar n (.lt d (.literal 1000)) => .letVar n (.lt d (.literal 1001))
    | s => s

/-- Mutant model: `require(delta < 1001)`. -/
theorem mutant_model_bound_rejected :
    verifySolAstCert counterSol (withModelBody counterImp.model "add" addOffByOne)
      counterCert = false := by
  decide +kernel

/-- Replace the body of SolAST function `name`. -/
def withBody (c : SolContract) (name : String) (body : List SolStmt) : SolContract :=
  { c with functions := c.functions.map fun f => if f.name == name then { f with body := body } else f }

/-- Mutant source: the setter stores `delta` instead of `count + delta`. -/
theorem mutant_source_store_rejected :
    verifySolAstCert
      (withBody counterSol "add"
        [((counterSol.findFn? "add").map (·.body)).getD [] |>.headD .skip,
         .storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256)
           (.var "delta" (.uintN 256))])
      counterImp.model counterCert = false := by
  decide +kernel

/-! ### Error tables

The source declares `Unused` and `TooLarge`; the imported model only knows `TooLarge`, the
error its functions use. The certificate is still valid (`counter_cert_valid`): the checker
compares, at each custom-error use site, the declarations of the referenced name in both
tables (`errorTableAgreesAt`). A referenced error declared differently in the model is
rejected. -/

/-- The SolAST table is a strict superset of the model's. -/
example : counterSol.errors.length = 2 ∧ counterImp.model.errors.length = 1 := by
  decide +kernel

/-- Replace the model's error table. -/
def withModelErrors (m : CompilationModel) (errors : List ErrorDef) : CompilationModel :=
  { m with errors := errors }

/-- Mutant model: the referenced error `TooLarge` is declared as `TooLarge(address)`. -/
theorem mutant_model_error_signature_rejected :
    verifySolAstCert counterSol
      (withModelErrors counterImp.model [{ name := "TooLarge", params := [.address] }])
      counterCert = false := by
  decide +kernel

/-- Mutant model: the referenced error is missing from the model's table. -/
theorem mutant_model_error_missing_rejected :
    verifySolAstCert counterSol
      (withModelErrors counterImp.model [{ name := "Unused", params := [.address] }])
      counterCert = false := by
  decide +kernel

/-- Mutant model: the referenced error is declared twice (the model's `customErrorBytes`
    then has no unique definition). -/
theorem mutant_model_error_duplicate_rejected :
    verifySolAstCert counterSol
      (withModelErrors counterImp.model
        [{ name := "TooLarge", params := [.uint256] }, { name := "TooLarge", params := [.uint256] }])
      counterCert = false := by
  decide +kernel

end Contracts.SolidityImportSmoke.SolAstCert.Counter
