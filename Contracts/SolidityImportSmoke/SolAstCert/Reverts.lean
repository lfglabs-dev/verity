import Compiler.SolidityImport.Import
import Compiler.Proofs.SolidityImport.SolAST.Compose
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Certified link for an imported model: revert data without a message (kernel-checked)

solc reverts with empty data for `require(c)` and `revert()`, and with `Error("")` for
`require(c, "")` (`test/RevertData.t.sol`). The imported model agrees: `if c {} else
revert(0, 0)`, `revert(0, 0)`, and `Stmt.require c ""`. SolAST used to read all three as
`Error("")` (`reqString c ""`); it now has `SolStmt.reqEmpty c` for the first two.

`reverts_cert_valid` certifies the three setters. `mutant_old_encoding_rejected` takes the
old reading of `reqNoMsg` (`reqString c ""`) and shows that it no longer matches the model.
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Reverts

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound

solidity_profile revertsBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import revertsImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Reverts.sol"
    using revertsBuild
  contract Reverts
  function reqNoMsg(uint256)
  function reqEmptyMsg(uint256)
  function bareRevert(uint256)

/-- `Reverts` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def revertsSol : SolContract :=
  { name := "Reverts"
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
    { name := "reqNoMsg"
      selector := (some 2165108449)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "v", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.reqEmpty (.binOp .lt (.uintN 256) false (.var "v" (.uintN 256)) (.lit (Word.ofNatModulo 10) (.uintN 256)))),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.var "v" (.uintN 256)))
      ] },
    { name := "reqEmptyMsg"
      selector := (some 2427902646)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "v", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.reqString (.binOp .lt (.uintN 256) false (.var "v" (.uintN 256)) (.lit (Word.ofNatModulo 10) (.uintN 256))) ""),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.var "v" (.uintN 256)))
      ] },
    { name := "bareRevert"
      selector := (some 3137395102)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "v", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.ifStmt (.binOp .ge (.uintN 256) false (.var "v" (.uintN 256)) (.lit (Word.ofNatModulo 10) (.uintN 256))) [
          (.reqEmpty (.lit (Word.ofNatModulo 0) .bool))
        ] []),
        (.storageWrite (.topSlot (Word.ofNatModulo 0) (.uintN 256)) none (.uintN 256) (.var "v" (.uintN 256)))
      ] }
    ] }

/-- solc standard-JSON output for `Reverts.sol`. -/
def standardJson : String := include_str "Reverts.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "Reverts" with
      | .ok c => toString (repr c) == toString (repr revertsSol)
      | .error _ => false
  | .error _ => false

/-- Certificate produced by `CertGen.generateContractCert revertsSol revertsImp.model`. -/
def revertsCert : ContractCert :=
  { contractName := "Reverts"
    solcVersion := "0.8.35"
    fnCerts := [
    { fnName := "reqNoMsg"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      foldSlots := false
      paramBindings := [("v", "v")]
      bodyCert :=
        (.seq
          (.reqEmptyIte (.withDeadTempLet "_verity_slice_tmp_0" (.lt (.param "v") (.literal 10)) (.binOpPure (.var "v" false) .lit)))
          (.directStorageWrite "x" (.var "v" false)))
      assumedTags := [] },
    { fnName := "reqEmptyMsg"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      foldSlots := false
      paramBindings := [("v", "v")]
      bodyCert :=
        (.seq
          (.reqString (.withDeadTempLet "_verity_slice_tmp_0" (.lt (.param "v") (.literal 10)) (.binOpPure (.var "v" false) .lit)))
          (.directStorageWrite "x" (.var "v" false)))
      assumedTags := [] },
    { fnName := "bareRevert"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      foldSlots := false
      paramBindings := [("v", "v")]
      bodyCert :=
        (.seq
          (.ifStmt (.withDeadTempLet "_verity_slice_tmp_0" (.ge (.param "v") (.literal 10)) (.binOpPure (.var "v" false) .lit))
            .revertEmpty
            .nil)
          (.directStorageWrite "x" (.var "v" false)))
      assumedTags := [] }
    ] }

/-- Kernel-checked validation of the generated certificate against the imported model. -/
theorem reverts_cert_valid :
    verifySolAstCert revertsSol revertsImp.model revertsCert = true := by
  decide +kernel

/-- The three setters of the imported model refine their SolAST functions. -/
theorem reverts_refines :
    Compose.SolAstCertRefines revertsSol revertsImp.model revertsCert :=
  Compose.verifySolAstCert_refines reverts_cert_valid

/-- `reqNoMsg` as the reifier read it before `reqEmpty`: `require(c)` as `Error("")`. -/
def revertsSolOldEncoding : SolContract :=
  { revertsSol with
    functions := revertsSol.functions.map fun f =>
      if f.name == "reqNoMsg" then
        { f with body := f.body.map fun s =>
            match s with
            | .reqEmpty cd => .reqString cd ""
            | s => s }
      else f }

/-- The old reading does not match the model's empty revert. -/
theorem mutant_old_encoding_rejected :
    verifySolAstCert revertsSolOldEncoding revertsImp.model revertsCert = false := by
  decide +kernel

end Contracts.SolidityImportSmoke.SolAstCert.Reverts
