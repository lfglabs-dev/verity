import Compiler.SolidityImport.Import
import Compiler.Proofs.SolidityImport.SolAST.Compose
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Certified link for an imported model: ERC-7201 storage and a packed struct mapping
# (kernel-checked)

`Vault.sol` keeps its state in an ERC-7201 namespace reached through the one-line assembly
idiom `$.slot := CONST`, with a `uint256` total and a `mapping(uint256 => Position)` of a
struct with three packed fields. The model is the one `solidity_import` emits
(`vaultImp.model`): the root is let-bound to `raw_slot`, the mapping slot is computed with
`mstore`/`keccak256`, the packed read is masked twice (field extraction, then the `uint128`
cleanup), and `amountOf` starts with the importer's entry prologue.

Certified (`vault_cert_valid`): `total`, `amountOf` and `open`. `open` writes three packed
fields of one mapping entry: the model evaluates each value before the slot, as solc does and
as SolAST's `storageWrite` does (`CERT_DESIGN.md` §10.2); the `bool` field is spliced without a
mask (`packedWritePrecleanedExpr`).
The mapping is keyed by `address`: the model hashes the raw calldata word of `owner` (its
entry prologue has checked `owner < 2^160`), while SolAST reads `owner` through the `address`
cleanup. The certificates of `amountOf` and `open` set `rawParams := ["owner"]`: the checker
certifies the function with `owner` read at `uint256`, which `Retype.evalEntry_retype` proves
equal to the original function because a parameter's local is always clean
(`CERT_DESIGN.md` §10.3).

Mutants: a source that reads `since` instead of `amount` (`mutant_field_rejected`) and a
model whose getter drops the mapping key (`mutant_model_key_rejected`).
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Vault

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound

solidity_profile vaultBuild where
  solc := "0.8.35+commit.47b9dedd"
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import vaultImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Vault.sol"
    using vaultBuild
  contract Vault
  function total()
  function amountOf(address)
  function «open»(address, uint256, uint256)

/-- `Vault` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def vaultSol : SolContract :=
  { name := "Vault"
    solcVersion := "0.8.35"
    structs := [
    { structName := "Vault.Position"
      members := [
      { memberName := "amount", ty := (.uintN 128), wordOffset := 0, packed := (some { offset := 0, width := 128 }) },
      { memberName := "since", ty := (.uintN 64), wordOffset := 0, packed := (some { offset := 128, width := 64 }) },
      { memberName := "active", ty := .bool, wordOffset := 0, packed := (some { offset := 192, width := 8 }) }
      ] },
    { structName := "Vault.VaultStorage"
      members := [
      { memberName := "total", ty := (.uintN 256), wordOffset := 0, packed := none },
      { memberName := "positions", ty := (.opaqueDynamic "mapping(address => struct Vault.Position)"), wordOffset := 1, packed := none }
      ] }
    ]
    errors := [
    { name := "NullAmount", params := [] }
    ]
    immutables := [

    ]
    modifiers := [

    ]
    functions := [
    { name := "_vault"
      selector := none
      visibility := .private_
      isPayable := false
      isView := false
      isPure := true
      params := []
      returns := [{ name := "$", ty := (.storagePtr "Vault.VaultStorage") }]
      modifiers := []
      body := [
        (.assignLocal "$" (.storagePtr "Vault.VaultStorage") (.erc7201Root (Word.ofNatModulo 19048589064020329684997145409100542272842403605378091873720897932811549105664) "Vault.VaultStorage"))
      ] },
    { name := "total"
      selector := (some 769380666)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := []
      returns := [{ name := "", ty := (.uintN 256) }]
      modifiers := []
      body := [
        (.returnStmts [(.storageRead (.structFieldSlot (.erc7201Root (Word.ofNatModulo 19048589064020329684997145409100542272842403605378091873720897932811549105664) "Vault.VaultStorage") 0 (.uintN 256)) none (.uintN 256))])
      ] },
    { name := "amountOf"
      selector := (some 23105375)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := [{ name := "owner", ty := .address }]
      returns := [{ name := "", ty := (.uintN 128) }]
      modifiers := []
      body := [
        (.returnStmts [(.storageRead (.structFieldSlot (.mapIndex (.structFieldSlot (.erc7201Root (Word.ofNatModulo 19048589064020329684997145409100542272842403605378091873720897932811549105664) "Vault.VaultStorage") 1 (.opaqueDynamic "mapping(address => struct Vault.Position)")) (.var "owner" .address) .address (.storagePtr "Vault.Position")) 0 (.uintN 128)) (some { offset := 0, width := 128 }) (.uintN 128))])
      ] },
    { name := "open"
      selector := (some 2309515987)
      visibility := .external_
      isPayable := false
      isView := false
      isPure := false
      params := [{ name := "owner", ty := .address }, { name := "amount", ty := (.uintN 256) }, { name := "since", ty := (.uintN 256) }]
      returns := []
      modifiers := []
      body := [
        (.reqError (.binOp .neq (.uintN 256) false (.var "amount" (.uintN 256)) (.lit (Word.ofNatModulo 0) (.uintN 256))) "NullAmount" []),
        (.declLocal "$" (.storagePtr "Vault.VaultStorage") (some (.erc7201Root (Word.ofNatModulo 19048589064020329684997145409100542272842403605378091873720897932811549105664) "Vault.VaultStorage"))),
        (.storageWrite (.structFieldSlot (.mapIndex (.structFieldSlot (.var "$" (.storagePtr "Vault.VaultStorage")) 1 (.opaqueDynamic "mapping(address => struct Vault.Position)")) (.var "owner" .address) .address (.storagePtr "Vault.Position")) 0 (.uintN 128)) (some { offset := 0, width := 128 }) (.uintN 128) (.cast (.uintN 256) (.uintN 128) (.var "amount" (.uintN 256)))),
        (.storageWrite (.structFieldSlot (.mapIndex (.structFieldSlot (.var "$" (.storagePtr "Vault.VaultStorage")) 1 (.opaqueDynamic "mapping(address => struct Vault.Position)")) (.var "owner" .address) .address (.storagePtr "Vault.Position")) 0 (.uintN 64)) (some { offset := 128, width := 64 }) (.uintN 64) (.cast (.uintN 256) (.uintN 64) (.var "since" (.uintN 256)))),
        (.storageWrite (.structFieldSlot (.mapIndex (.structFieldSlot (.var "$" (.storagePtr "Vault.VaultStorage")) 1 (.opaqueDynamic "mapping(address => struct Vault.Position)")) (.var "owner" .address) .address (.storagePtr "Vault.Position")) 0 .bool) (some { offset := 192, width := 8 }) .bool (.lit (Word.ofNatModulo 1) .bool)),
        (.storageWrite (.structFieldSlot (.var "$" (.storagePtr "Vault.VaultStorage")) 0 (.uintN 256)) none (.uintN 256) (.binOp .add (.uintN 256) true (.storageRead (.structFieldSlot (.var "$" (.storagePtr "Vault.VaultStorage")) 0 (.uintN 256)) none (.uintN 256)) (.var "amount" (.uintN 256))))
      ] }
    ] }

/-- solc standard-JSON output for `Vault.sol`. -/
def standardJson : String := include_str "Vault.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "Vault" with
      | .ok c => toString (repr c) == toString (repr vaultSol)
      | .error _ => false
  | .error _ => false

/-- Certificate produced by `CertGen.generateContractCert vaultSol vaultImp.model`. -/
def vaultCert : ContractCert :=
  { contractName := "Vault"
    solcVersion := "0.8.35"
    fnCerts := [
    { fnName := "total"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      paramBindings := []
      bodyCert :=
        (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_1" (.localVar "_verity_slice_tmp_0") (.withDeadTempLet "_verity_slice_tmp_0" (.storageArrayElement "_verity_raw_storage" (.localVar "raw_slot")) (.storageReadUnpacked (.structFieldSlot (.withDeadTempLet "raw_slot" (.literal 19048589064020329684997145409100542272842403605378091873720897932811549105664) .erc7201Root) false) false))))
      assumedTags := [] },
    { fnName := "amountOf"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := true
      rawParams := ["owner"]
      paramBindings := [("owner", "owner")]
      bodyCert :=
        (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_2" (.bitAnd (.localVar "_verity_slice_tmp_1") (.literal 340282366920938463463374607431768211455)) (.cleaned (Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 128) (.withDeadTempLet "_verity_slice_tmp_1" (.bitAnd (.storageArrayElement "_verity_raw_storage" (.localVar "_verity_slice_tmp_0")) (.literal 340282366920938463463374607431768211455)) (.storageReadPacked (.structFieldSlot (.mapIndex (.structFieldSlot (.withDeadTempLet "raw_slot" (.literal 19048589064020329684997145409100542272842403605378091873720897932811549105664) .erc7201Root) false) (.var "owner" false) "_verity_slice_tmp_0" none) false) true)))))
      assumedTags := [] },
    { fnName := "open"
      fuel := 106
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := true
      rawParams := ["owner"]
      paramBindings := [("owner", "owner"), ("amount", "amount"), ("since", "since")]
      bodyCert :=
        (.seq
          (.reqErrorDirect (.withDeadTempLet "_verity_slice_tmp_0" (.logicalNot (.eq (.param "amount") (.literal 0))) (.binOpPure (.var "amount" false) .lit)) .nil)
          (.seq
            (.declLocalSome "raw_slot" .erc7201Root)
            (.seq
              (.storageWritePacked (.structFieldSlot (.mapIndex (.structFieldSlot (.var "raw_slot" false) false) (.var "owner" false) "_verity_slice_tmp_1" none) false) (.withDeadTempLet "_verity_slice_tmp_4" (.localVar "_verity_slice_tmp_3") (.withDeadTempLet "_verity_slice_tmp_3" (.localVar "_verity_slice_tmp_2") (.withDeadTempLet "_verity_slice_tmp_2" (.bitAnd (.param "amount") (.literal 340282366920938463463374607431768211455)) (.castScalar (.var "amount" false))))) "" "_verity_slice_tmp_5" true)
              (.seq
                (.storageWritePacked (.structFieldSlot (.mapIndex (.structFieldSlot (.var "raw_slot" false) false) (.var "owner" false) "_verity_slice_tmp_6" none) false) (.withDeadTempLet "_verity_slice_tmp_9" (.localVar "_verity_slice_tmp_8") (.withDeadTempLet "_verity_slice_tmp_8" (.localVar "_verity_slice_tmp_7") (.withDeadTempLet "_verity_slice_tmp_7" (.bitAnd (.param "since") (.literal 18446744073709551615)) (.castScalar (.var "since" false))))) "" "_verity_slice_tmp_10" false)
                (.seq
                  (.storageWritePacked (.structFieldSlot (.mapIndex (.structFieldSlot (.var "raw_slot" false) false) (.var "owner" false) "_verity_slice_tmp_11" none) false) (.cleaned (Compiler.Proofs.SolidityImport.SolAST.SolType.bool) (.withDeadTempLet "_verity_slice_tmp_12" (.literal 1) .lit)) "" "_verity_slice_tmp_13" false)
                  (.storageWriteUnpacked (.structFieldSlot (.var "raw_slot" false) false) (.withDeadTempLet "_verity_slice_tmp_18" (.localVar "_verity_slice_tmp_17") (.withDeadTempLet "_verity_slice_tmp_17" (.localVar "_verity_slice_tmp_16") (.binOpCheckedArith (.withDeadTempLet "_verity_slice_tmp_15" (.localVar "_verity_slice_tmp_14") (.withDeadTempLet "_verity_slice_tmp_14" (.storageArrayElement "_verity_raw_storage" (.localVar "raw_slot")) (.storageReadUnpacked (.structFieldSlot (.var "raw_slot" false) false) false))) (.var "amount" false) "_verity_slice_tmp_16" none)))))))))
      assumedTags := [] }
    ] }

/-- Kernel-checked validation of the generated certificate against the imported model. -/
theorem vault_cert_valid :
    verifySolAstCert vaultSol vaultImp.model vaultCert = true := by
  decide +kernel

/-- Every certified entry point of the imported model refines its SolAST function
    (`verifySolAstCert_sound` applied to `vault_cert_valid`). -/
theorem vault_refines : Compose.SolAstCertRefines vaultSol vaultImp.model vaultCert :=
  Compose.verifySolAstCert_refines vault_cert_valid

/-- Replace the body of SolAST function `name`. -/
def withBody (c : SolContract) (name : String) (body : List SolStmt) : SolContract :=
  { c with functions := c.functions.map fun f =>
      if f.name == name then { f with body := body } else f }

/-- Replace the body of model function `name`. -/
def withModelBody (m : CompilationModel) (name : String) (body : List Stmt) : CompilationModel :=
  { m with functions := m.functions.map fun f =>
      if f.name == name then { f with body := body } else f }

/-- Mutant source: `amountOf` reads the packed field `since` (bits 128..191). -/
theorem mutant_field_rejected :
    verifySolAstCert
      (withBody vaultSol "amountOf"
        (((vaultSol.findFn? "amountOf").map (·.body)).getD [] |>.map fun s =>
          match s with
          | .returnStmts [.storageRead sl (some _) ty] =>
              .returnStmts [.storageRead sl (some { offset := 128, width := 64 }) ty]
          | s => s))
      vaultImp.model vaultCert = false := by
  decide +kernel

/-- Mutant model: `amountOf` hashes the key `0` instead of `id`. -/
theorem mutant_model_key_rejected :
    verifySolAstCert vaultSol
      (withModelBody vaultImp.model "amountOf"
        (((vaultImp.model.functions.find? (·.name == "amountOf")).map (·.body)).getD [] |>.map
          fun s =>
            match s with
            | .mstore (.literal 0) (.param _) => .mstore (.literal 0) (.literal 0)
            | s => s))
      vaultCert = false := by
  decide +kernel

/-- The imported body of `open`, with `f` applied to its top-level statements. -/
def openBodyWith (f : Stmt → Stmt) : List Stmt :=
  (((vaultImp.model.functions.find? (·.name == "open")).map (·.body)).getD []).map f

/-- Mutant model: `open` splices `since` at bit 136 instead of 128. -/
theorem mutant_model_packed_offset_rejected :
    verifySolAstCert vaultSol
      (withModelBody vaultImp.model "open" (openBodyWith fun s =>
        match s with
        | .setStorageArrayElement rf sl (.bitOr cur (.shl (.literal 128) v)) =>
            .setStorageArrayElement rf sl (.bitOr cur (.shl (.literal 136) v))
        | s => s))
      vaultCert = false := by
  decide +kernel

/-- Mutant model: `open` stores `active = false`. -/
theorem mutant_model_bool_value_rejected :
    verifySolAstCert vaultSol
      (withModelBody vaultImp.model "open" (openBodyWith fun s =>
        match s with
        | .letVar n (.literal 1) => .letVar n (.literal 0)
        | s => s))
      vaultCert = false := by
  decide +kernel

/-- Mutant source: `open` writes `amount` into the `since` field (bits 128..191). -/
theorem mutant_source_packed_target_rejected :
    verifySolAstCert
      (withBody vaultSol "open"
        (((vaultSol.findFn? "open").map (·.body)).getD [] |>.map fun s =>
          match s with
          | .storageWrite sl (some { offset := 0, width := 128 }) ty rhs =>
              .storageWrite sl (some { offset := 128, width := 128 }) ty rhs
          | s => s))
      vaultImp.model vaultCert = false := by
  decide +kernel

/-- Mutant source: `amountOf` overwrites its parameter before reading it. The raw read of
    `owner` is then not justified, and `Retype` refuses the function. -/
theorem mutant_source_param_written_rejected :
    verifySolAstCert
      (withBody vaultSol "amountOf"
        (.assignLocal "owner" .address (.lit (Word.ofNatModulo 1) .address) ::
          ((vaultSol.findFn? "amountOf").map (·.body)).getD []))
      vaultImp.model vaultCert = false := by
  decide +kernel

end Contracts.SolidityImportSmoke.SolAstCert.Vault
