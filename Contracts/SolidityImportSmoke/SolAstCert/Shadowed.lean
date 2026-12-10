import Compiler.SolidityImport.Import
import Compiler.Proofs.SolidityImport.SolAST.Compose
import Compiler.Proofs.SolidityImport.SolAST.ReifyJson

set_option autoImplicit false

/-!
# Certified link for an imported model: two structs with the same name (kernel-checked)

`Shadowed.sol` declares `struct Pair { lo; hi }` in two libraries. In `LibPacked` both
members share one word (`hi` at bits 128..255); in `LibWide`, `lo` takes a whole word and `hi`
is in the next one. The contract has a state variable of each type.

`ReifyJson` used to key struct layouts by the bare name, so both types were `Pair` and the
first layout found (`LibPacked`'s) was used for both: `wide.hi` was read at word 0, bits
128..255, instead of word 1, bits 0..127. Layouts are now keyed by solc's `canonicalName`
(`LibPacked.Pair`, `LibWide.Pair`; with `#id` appended if two definitions still share it).

`shadowed_cert_valid` certifies both getters against the imported model, which reads the
right words. `mutant_old_keying_rejected` takes the SolAST the old reifier produced for
`wideHi` (the `LibPacked` layout) and shows that the same certificate is rejected: the
certificate is wrong under the old keying.
-/

namespace Contracts.SolidityImportSmoke.SolAstCert.Shadowed

open Compiler.CompilationModel
open Compiler.Proofs.SolidityImport.Solcore.Core (Word)
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.CertSound

solidity_profile shadowedBuild where
  evmVersion := "osaka"
  viaIR := true
  optimizerRuns := some 200
  bytecodeHash := "none"

solidity_import shadowedImp from "Contracts/SolidityImportSmoke/SolAstCert" entry "Shadowed.sol"
    using shadowedBuild
  contract Shadowed
  function wideHi()
  function packedHi()

/-- `Shadowed` as `ReifyJson` reads it (rendered with `renderSolContractLean`). -/
def shadowedSol : SolContract :=
  { name := "Shadowed"
    solcVersion := "0.8.35"
    structs := [
    { structName := "LibPacked.Pair"
      members := [
      { memberName := "lo", ty := (.uintN 128), wordOffset := 0, packed := (some { offset := 0, width := 128 }) },
      { memberName := "hi", ty := (.uintN 128), wordOffset := 0, packed := (some { offset := 128, width := 128 }) }
      ] },
    { structName := "LibWide.Pair"
      members := [
      { memberName := "lo", ty := (.uintN 256), wordOffset := 0, packed := none },
      { memberName := "hi", ty := (.uintN 128), wordOffset := 1, packed := (some { offset := 0, width := 128 }) }
      ] }
    ]
    errors := [

    ]
    immutables := [

    ]
    modifiers := [

    ]
    functions := [
    { name := "wideHi"
      selector := (some 1616608410)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := []
      returns := [{ name := "", ty := (.uintN 128) }]
      modifiers := []
      body := [
        (.returnStmts [(.storageRead (.structFieldSlot (.topSlot (Word.ofNatModulo 1) (.storagePtr "LibWide.Pair")) 1 (.uintN 128)) (some { offset := 0, width := 128 }) (.uintN 128))])
      ] },
    { name := "packedHi"
      selector := (some 299098635)
      visibility := .external_
      isPayable := false
      isView := true
      isPure := false
      params := []
      returns := [{ name := "", ty := (.uintN 128) }]
      modifiers := []
      body := [
        (.returnStmts [(.storageRead (.structFieldSlot (.topSlot (Word.ofNatModulo 0) (.storagePtr "LibPacked.Pair")) 0 (.uintN 128)) (some { offset := 128, width := 128 }) (.uintN 128))])
      ] }
    ] }

/-- solc standard-JSON output for `Shadowed.sol`. -/
def standardJson : String := include_str "Shadowed.out.json"

#guard match Lean.Json.parse standardJson with
  | .ok json =>
      match ReifyJson.reifyStandardJson json "Shadowed" with
      | .ok c => toString (repr c) == toString (repr shadowedSol)
      | .error _ => false
  | .error _ => false

/-- Certificate produced by `CertGen.generateContractCert shadowedSol shadowedImp.model`. -/
def shadowedCert : ContractCert :=
  { contractName := "Shadowed"
    solcVersion := "0.8.35"
    fnCerts := [
    { fnName := "wideHi"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      foldSlots := true
      paramBindings := []
      bodyCert :=
        (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.storage "_verity_struct_wide_hi") (.literal 340282366920938463463374607431768211455)) (.cleaned (Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 128) (.directStorageRead "_verity_struct_wide_hi"))))
      assumedTags := [] },
    { fnName := "packedHi"
      fuel := 64
      rawStorageField := "_verity_raw_storage"
      hasNonpayableGuard := false
      callvalueInDispatcher := true
      entryPrologue := false
      rawParams := []
      foldSlots := true
      paramBindings := []
      bodyCert :=
        (.returnSingleValues (.withDeadTempLet "_verity_slice_tmp_0" (.bitAnd (.storage "_verity_struct_packed_hi") (.literal 340282366920938463463374607431768211455)) (.cleaned (Compiler.Proofs.SolidityImport.SolAST.SolType.uintN 128) (.directStorageRead "_verity_struct_packed_hi"))))
      assumedTags := [] }
    ] }

/-- Kernel-checked validation of the generated certificate against the imported model. -/
theorem shadowed_cert_valid :
    verifySolAstCert shadowedSol shadowedImp.model shadowedCert = true := by
  decide +kernel

/-- Both getters of the imported model refine their SolAST functions. -/
theorem shadowed_refines :
    Compose.SolAstCertRefines shadowedSol shadowedImp.model shadowedCert :=
  Compose.verifySolAstCert_refines shadowed_cert_valid

/-- `wideHi` as the reifier read it when layouts were keyed by the bare name `Pair`: the first
    layout found, `LibPacked`'s, puts `hi` in word 0 at bits 128..255. -/
def shadowedSolOldKeying : SolContract :=
  { shadowedSol with
    functions := shadowedSol.functions.map fun f =>
      if f.name == "wideHi" then
        { f with body := [.returnStmts [.storageRead
            (.structFieldSlot (.topSlot (Word.ofNatModulo 1) (.storagePtr "Pair")) 0 (.uintN 128))
            (some { offset := 128, width := 128 }) (.uintN 128)]] }
      else f }

/-- The certificate does not hold for the old reading. -/
theorem mutant_old_keying_rejected :
    verifySolAstCert shadowedSolOldKeying shadowedImp.model shadowedCert = false := by
  decide +kernel

end Contracts.SolidityImportSmoke.SolAstCert.Shadowed
