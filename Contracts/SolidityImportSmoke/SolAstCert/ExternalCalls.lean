import Compiler.SolidityImport.Import
import Compiler.Proofs.SolidityImport.SolAST.CallFn
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Certified link for an imported model: typed external calls (kernel-checked)

`view` interface calls returning one word (`uint256`, `bool`, `address`) are imported as the
model's `solidityStaticUint256` transport followed by the decoder's validation. SolAST reads
each such call as `SolStmt.extCall`, evaluated against the explicit environment
`AssumedSemantics.ext`. What solc does on each failure is measured in
`test/SolAstExternalCalls.t.sol` (via-IR and legacy, solc 0.8.35): callee revert data is passed
through, short return data and an out-of-range `bool`/`address` revert with empty data, a call
with return values to an account without code fails decoding.

`externalCalls_cert_valid` certifies `readPrice`, `readLive`, `readOwner`, `readRatio`,
`storePrice` and `sumPrices` (two calls and a checked addition). `readPrice_refines` is the
soundness theorem instantiated for `readPrice`: its hypotheses show the one assumption about the
callee, `ExtCallEnvAgrees`. Not certified: `setRemote` (a call without return values) and
`readQuote` (two return words), which the importer compiles through memory-encoded transports
(`yulMemoryCall`, `yulMemoryStaticCall` with a copy loop) that have no certificate rule yet.

Mutants: `mutant_selector_rejected` (wrong selector), `mutant_arg_order_rejected` (arguments
swapped), `mutant_model_range_check_rejected` (the model without the `bool` range check),
`mutant_unchecked_bool_rejected` (SolAST reading the `bool` result as `uint256`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.ExternalCalls

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound
open Compiler.Proofs.SolidityImport.SolAST.ExtCall
open Compiler.Proofs.SolidityImport.SolAST.CallLayer
open Compiler.Proofs.SolidityImport.SolAST.CallFn

solidity_profile externalCallsBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import externalCallsImp from "Contracts/SolidityImportSmoke/SolAstCert"
    entry "ExternalCalls.sol" using externalCallsBuild
  contract ExternalCalls
  function readPrice(address)
  function readLive(address,address)
  function readOwner(address,uint256)
  function readRatio(address,uint256,uint256)
  function storePrice(address)
  function sumPrices(address,address)
  function setRemote(address,uint256)
  function readQuote(address,uint256,uint256)

/-- `ExternalCalls` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def externalCallsSol : SolContract :=
  { name := "ExternalCalls"
    solcVersion := "0.8.35"
    structs := [

    ]
    errors := [

    ]
    immutables := [

    ]
    modifiers := [

    ]
    functions := [
    { name := "readPrice"
      selector := (some 54348154)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "o", ty := .address }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 2687873534, argTys := [], retTys := [(.uintN 256)], isStatic := true } (.var "o" .address) []),
        (.returnStmts [(.var "__reify_call_0" (.uintN 256))])
      ] },
    { name := "readLive"
      selector := (some 645185770)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "o", ty := .address }, { name := "who", ty := .address }]
      returns := [{ name := "", ty := .bool }]
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 1354831544, argTys := [.address], retTys := [.bool], isStatic := true } (.var "o" .address) [(.var "who" .address)]),
        (.returnStmts [(.var "__reify_call_0" .bool)])
      ] },
    { name := "readOwner"
      selector := (some 3852710337)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "o", ty := .address }, { name := "id", ty := (.uintN 256) }]
      returns := [{ name := "", ty := .address }]
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 1666326814, argTys := [(.uintN 256)], retTys := [.address], isStatic := true } (.var "o" .address) [(.var "id" (.uintN 256))]),
        (.returnStmts [(.var "__reify_call_0" .address)])
      ] },
    { name := "readRatio"
      selector := (some 2969702270)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "o", ty := .address }, { name := "num", ty := (.uintN 256) }, { name := "den", ty := (.uintN 256) }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 1405390495, argTys := [(.uintN 256), (.uintN 256)], retTys := [(.uintN 256)], isStatic := true } (.var "o" .address) [(.var "num" (.uintN 256)), (.var "den" (.uintN 256))]),
        (.returnStmts [(.var "__reify_call_0" (.uintN 256))])
      ] },
    { name := "storePrice"
      selector := (some 1548275905)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "o", ty := .address }]
      returns := []
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 2687873534, argTys := [], retTys := [(.uintN 256)], isStatic := true } (.var "o" .address) []),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.var "__reify_call_0" (.uintN 256)))
      ] },
    { name := "sumPrices"
      selector := (some 4180521007)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "a", ty := .address }, { name := "b", ty := .address }]
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.extCall ["__reify_call_0"] { selector := 2687873534, argTys := [], retTys := [(.uintN 256)], isStatic := true } (.var "a" .address) []),
        (.declLocal "x" (.uintN 256) (some (.var "__reify_call_0" (.uintN 256)))),
        (.extCall ["__reify_call_1"] { selector := 2687873534, argTys := [], retTys := [(.uintN 256)], isStatic := true } (.var "b" .address) []),
        (.declLocal "y" (.uintN 256) (some (.var "__reify_call_1" (.uintN 256)))),
        (.returnStmts [(.binOp .add (.uintN 256) true (.var "x" (.uintN 256)) (.var "y" (.uintN 256)))])
      ] },
    { name := "setRemote"
      selector := (some 2900475442)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "r", ty := .address }, { name := "x", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.assumedStmt { id := "extcall_set_174", category := .externalCall, solcNodeId := 174, status := .assumed } [(.var "r" .address), (.var "x" (.uintN 256))] [])
      ] },
    { name := "readQuote"
      selector := (some 2761345753)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "o", ty := .address }, { name := "a", ty := (.uintN 256) }, { name := "b", ty := (.uintN 256) }]
      returns := [{ name := "", ty := (.uintN 256) }, { name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.declLocal "lo" (.uintN 256) none),
        (.declLocal "hi" (.uintN 256) none),
        (.assignTuple [(some "lo"), (some "hi")] (.assumedExpr { id := "extcall_quote_200", category := .externalCall, solcNodeId := 200, status := .assumed } [(.var "o" .address), (.var "a" (.uintN 256)), (.var "b" (.uintN 256))] [(.uintN 256), (.uintN 256)])),
        (.returnStmts [(.var "lo" (.uintN 256)), (.var "hi" (.uintN 256))])
      ] }
    ] }

/-- solc standard-JSON output for `ExternalCalls.sol`. -/
def standardJson : String := include_str "ExternalCalls.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "ExternalCalls" with
      | .ok c => toString (repr c) == toString (repr externalCallsSol)
      | .error _ => false
  | .error _ => false

/-- Certificate produced by `CertGenCalls.generateContractCertX externalCallsSol
    externalCallsImp.model`. -/
def externalCallsCert : CallFn.ContractCertX :=
  { base :=
    { contractName := "ExternalCalls"
      solcVersion := "0.8.35"
      fnCerts := [

      ] }
    segCerts := [
      { base :=
          { fnName := "readPrice"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("o", "o")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 2 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "o") (.literal 1461501637330902918203684832716283019655932542975)) (.var "o" true)) .nil), resultVar := "_verity_slice_tmp_1" }),
          (.plain 1 2
          (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_2" (.localVar "_verity_slice_tmp_1") (.var "_verity_slice_tmp_1" false))))
        ] },
      { base :=
          { fnName := "readLive"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("o", "o"), ("who", "who")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 4 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "o") (.literal 1461501637330902918203684832716283019655932542975)) (.var "o" true)) (.cons (.withDeadTempLet "_verity_slice_tmp_1" (.bitAnd (.param "who") (.literal 1461501637330902918203684832716283019655932542975)) (.var "who" true)) .nil)), resultVar := "_verity_slice_tmp_2" }),
          (.plain 1 2
          (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_3" (.logicalNot (.logicalNot (.localVar "_verity_slice_tmp_2"))) (.var "_verity_slice_tmp_2" true))))
        ] },
      { base :=
          { fnName := "readOwner"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("o", "o"), ("id", "id")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 3 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "o") (.literal 1461501637330902918203684832716283019655932542975)) (.var "o" true)) (.cons (.var "id" false) .nil)), resultVar := "_verity_slice_tmp_1" }),
          (.plain 1 2
          (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_2" (.bitAnd (.localVar "_verity_slice_tmp_1") (.literal 1461501637330902918203684832716283019655932542975)) (.var "_verity_slice_tmp_1" true))))
        ] },
      { base :=
          { fnName := "readRatio"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("o", "o"), ("num", "num"), ("den", "den")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 2 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "o") (.literal 1461501637330902918203684832716283019655932542975)) (.var "o" true)) (.cons (.var "num" false) (.cons (.var "den" false) .nil))), resultVar := "_verity_slice_tmp_1" }),
          (.plain 1 2
          (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_2" (.localVar "_verity_slice_tmp_1") (.var "_verity_slice_tmp_1" false))))
        ] },
      { base :=
          { fnName := "storePrice"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("o", "o")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 2 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "o") (.literal 1461501637330902918203684832716283019655932542975)) (.var "o" true)) .nil), resultVar := "_verity_slice_tmp_1" }),
          (.plain 1 2
          (.directStorageWrite "last" (.withDeadTempLet "_verity_slice_tmp_2" (.localVar "_verity_slice_tmp_1") (.var "_verity_slice_tmp_1" false))))
        ] },
      { base :=
          { fnName := "sumPrices"
            fuel := 64
            rawStorageField := "_verity_raw_storage"
            hasNonpayableGuard := false
            callvalueInDispatcher := true
            entryPrologue := true
            rawParams := []
            foldSlots := false
            paramBindings := [("a", "a"), ("b", "b")]
            bodyCert :=
              .nil
            assumedTags := [] }
        segs := [
          (.plain 0 0
          .nil),
          (.staticWord 2 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.param "a") (.literal 1461501637330902918203684832716283019655932542975)) (.var "a" true)) .nil), resultVar := "_verity_slice_tmp_1" }),
          (.plain 1 1
          (.declLocalSome "x" (.var "_verity_slice_tmp_1" false))),
          (.staticWord 2 { argCerts := (.cons (.withDeadTempLet "_verity_slice_tmp_2" (.bitAnd (.param "b") (.literal 1461501637330902918203684832716283019655932542975)) (.var "b" true)) .nil), resultVar := "_verity_slice_tmp_3" }),
          (.plain 2 5
          (.seq
            (.declLocalSome "y" (.var "_verity_slice_tmp_3" false))
            (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_5" (.localVar "_verity_slice_tmp_4") (.binOpCheckedArith (.var "x" false) (.var "y" false) "_verity_slice_tmp_4" none)))))
        ] }
    ] }

/-- Kernel-checked validation of the generated certificate against the imported model. -/
theorem externalCalls_cert_valid :
    verifySolAstCertX externalCallsSol externalCallsImp.model externalCallsCert = true := by
  decide +kernel

/-- The certificate of `readPrice`. -/
def readPriceCert : SegFnCert :=
  match externalCallsCert.segCerts with
  | sfc :: _ => sfc
  | [] => { base := { fnName := "", fuel := 0, bodyCert := .nil }, segs := [] }

theorem readPriceCert_mem : readPriceCert ∈ externalCallsCert.segCerts :=
  List.mem_cons_self ..

theorem readPriceCert_name : readPriceCert.base.fnName = "readPrice" := rfl

/-- `readPrice` of the imported model refines its SolAST reading, for every environment that
    agrees with the model's call boundary (`ExtCallEnvAgrees`, the one hypothesis about the
    callee). -/
theorem readPrice_refines
    {oracle : Denote.DenoteOracle} {assumed : AssumedSemantics}
    {fn : SolFunction} {fnSpec : FunctionSpec} {argWords : List Word} {sState : SolState}
    {world : Verity.ContractState} {bindings : Denote.Env}
    {byteCalls : Denote.ByteCallEnvironment} {immutables : String → Verity.Core.Uint256}
    (hFn : externalCallsSol.findFn? "readPrice" = some fn)
    (hSpec : externalCallsImp.model.functions.find? (·.name == "readPrice") = some fnSpec)
    (hK : KeccakLocal oracle) (hM : MappingSlotConsistent oracle)
    (hEnv : ExtCallEnvAgrees assumed.ext byteCalls)
    (hInit : InitialWorldAligned sState world immutables)
    (hDecoded : Compiler.CompilationModel.SolidityImport.Transactions.DecodedCall fnSpec world bindings)
    (hRange : paramsInRange fn.params argWords = true)
    (hArgsEq : ∀ i (hi : i < argWords.length) (hc : i < world.calldata.length),
      argWords[i].val = Denote.wordNormalize world.calldata[i])
    (hCv : world.msgValue.val = 0) :
    ∃ frameRes,
      Compiler.CompilationModel.SolidityImport.Transactions.executeBody oracle
        (Denote.effectiveFields externalCallsImp.model) world bindings
        fnSpec.body externalCallsImp.model.errors byteCalls immutables = .ok frameRes ∧
      SolOutcomeRefinesFrameResult sState.exec.contractAddress
        (evalEntry readPriceCert.base.fuel externalCallsSol oracle assumed fn argWords sState)
        frameRes :=
  (verifySolAstCertX_sound externalCalls_cert_valid).2 readPriceCert readPriceCert_mem
    (readPriceCert_name ▸ hFn) (readPriceCert_name ▸ hSpec)
    hK hM hEnv hInit hDecoded hRange hArgsEq (fun _ => hCv)

/-- The hypothesis is satisfiable: a callee answering the word `42` (`constWord_envAgrees`). -/
example (gas : Nat) :
    ExtCallEnvAgrees (constWordEnv 42)
      { adversary := some (constWordAdversary 42), gas := some gas } :=
  constWord_envAgrees 42 gas

/-! ## Mutants -/

/-- Rewrite one function's body. -/
def mapFn (c : SolContract) (name : String) (f : List SolStmt → List SolStmt) : SolContract :=
  { c with functions := c.functions.map fun fn =>
      if fn.name == name then { fn with body := f fn.body } else fn }

/-- Rewrite the first statement's external call. -/
def mapCall (g : List String → ExtCallSpec → SolExpr → List SolExpr → SolStmt) :
    List SolStmt → List SolStmt
  | .extCall outs spec t args :: rest => g outs spec t args :: rest
  | ss => ss

/-- `readPrice` calling another selector. -/
def solWrongSelector : SolContract :=
  mapFn externalCallsSol "readPrice" <| mapCall fun outs spec t args =>
    .extCall outs { spec with selector := spec.selector + 1 } t args

theorem mutant_selector_rejected :
    verifySolAstCertX solWrongSelector externalCallsImp.model externalCallsCert = false := by
  decide +kernel

/-- `readRatio` passing its arguments in the other order. -/
def solSwappedArgs : SolContract :=
  mapFn externalCallsSol "readRatio" <| mapCall fun outs spec t args =>
    .extCall outs spec t args.reverse

theorem mutant_arg_order_rejected :
    verifySolAstCertX solSwappedArgs externalCallsImp.model externalCallsCert = false := by
  decide +kernel

/-- The model of `readLive` without the decoder's `bool` range check. -/
def modelNoRangeCheck : CompilationModel :=
  { externalCallsImp.model with
    functions := externalCallsImp.model.functions.map fun f =>
      if f.name == "readLive" then
        { f with body := f.body.filter fun s =>
            match s with
            | .ite (.gt _ (.literal 1)) _ _ => false
            | _ => true }
      else f }

theorem mutant_model_range_check_rejected :
    verifySolAstCertX externalCallsSol modelNoRangeCheck externalCallsCert = false := by
  decide +kernel

/-- SolAST decoding `readLive`'s result as `uint256`: no range check on the returned word. -/
def solUncheckedBool : SolContract :=
  mapFn externalCallsSol "readLive" <| mapCall fun outs spec t args =>
    .extCall outs { spec with retTys := [.uintN 256] } t args

theorem mutant_unchecked_bool_rejected :
    verifySolAstCertX solUncheckedBool externalCallsImp.model externalCallsCert = false := by
  decide +kernel

end Contracts.SolidityImportSmoke.SolAstCert.ExternalCalls
