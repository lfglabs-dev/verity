import VeritySolidCore.Direct.Bytes.GenMod
import VeritySolidCore.Direct.Bytes.CertModSound
import VeritySolidCore.Direct.Bytes.GenFnE
import VeritySolidCore.Direct.Bytes.CertFnESound
import VeritySolidCore.Direct.Bytes.GenModE
import VeritySolidCore.Direct.Bytes.CertModESound
import VeritySolidCore.Direct.Examples.ImportedManagedCore
import Contracts.SolidityImportSmoke.SolAstCert.Managed

/-!
# Direct example: OpenZeppelin 5 `AccessManaged` (`restricted`) guarded writers

`Contracts/SolidityImportSmoke/SolAstCert/Managed.sol`, imported by `solidity_import`
(`managedImp.model`) and lowered by SolidCore's front end (`ImportedManagedCore.core`,
`#guard`-checked).

* `setQuota(uint256 newQuota)`: `restricted` whole-word write to an ERC-7201 vault struct +
  `emit QuotaUpdated(newQuota)`.
* `setCap(uint64 newCap)`: `restricted` packed `uint64` write to an ERC-7201 vault struct
  with ABI entry guard (`newCap < 2^64`).

Both certify end-to-end via `directCertA_sound` with `hSlice := rfl`, zero per-function
`ModAgrees` assumptions, and zero `KeepsWF` assumptions, accompanied by a constructive
non-vacuity witness and 3 rejected mutants.
-/

namespace VeritySolidCore.Direct.Examples.Managed

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes
open VeritySolidCore.Direct.Examples.ImportedManagedCore
open Contracts.SolidityImportSmoke.SolAstCert.Managed
open EvmCompiler.Simulation

/-- ERC-7201 `AccessManagedStorage` slot. -/
def amSlot : Nat :=
  0xf3177357ab46d8af007ab3fdb9af81da189e1068fefdc0073dca88a2cab40a00

def nMS : String := "__internal__msgSender()#[]"
def nMD : String := "__internal__msgData()#[]"
def nCheck : String :=
  "__internal__checkCanCall(address,bytes)#[SolidCore.Solidity.Ty.address false, SolidCore.Solidity.Ty.bytes]"
def nAM : String := "__internal__getAccessManagedStorage()#[]"
def nAuth : String := "__internal_authority()#[]"
def nCC : String :=
  "__internal___library_AuthorityUtils_canCallWithDelay(address,address,address,bytes4)#[SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.address false,\n SolidCore.Solidity.Ty.bytesN 4]"
def nVault : String := "__internal__vault()#[]"
def nSetBit : String :=
  "__internal___library_FlagLib_setBit(?)#[SolidCore.Solidity.Ty.mapping (SolidCore.Solidity.Ty.uint 32) (SolidCore.Solidity.Ty.uint 256),\n SolidCore.Solidity.Ty.uint 32,\n SolidCore.Solidity.Ty.uint 8,\n SolidCore.Solidity.Ty.bool]"
def nSetAvail : String :=
  "__internal___library_BucketLib_setAvailable((uint104,uint32),uint104)#[SolidCore.Solidity.Ty.struct\n   { segments := [\"Bucket\"] }\n   [SolidCore.Solidity.Ty.uint 104, SolidCore.Solidity.Ty.uint 32],\n SolidCore.Solidity.Ty.uint 104]"

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((managedImp.model.functions.find? (·.name == n)).map (·.body)).getD []

/-- Minimal 3-entry callee subtable (`_vault`, `FlagLib.setBit`, `BucketLib.setAvailable`) so kernel checking is fast. -/
def subTable : FunctionTable :=
  [nVault, nSetBit, nSetAvail].filterMap (core.table.lookup? ·)

def st : DStatic := DStatic.mk (effectiveFields managedImp.model) managedImp.model.errors core
  core.table managedImp.model.events true (some subTable)

theorem st_subOK : st.SubOK := by
  intro sub hsub k fn hk
  cases hsub
  unfold FunctionTable.lookup? at hk
  have hmem : fn ∈ subTable ∧ (fn.name == k) = true :=
    ⟨List.mem_of_find?_eq_some hk, List.find?_some (p := fun (f : InternalFunction) => f.name == k) hk⟩
  have hfn : fn.name = k := beq_iff_eq.mp hmem.2
  have h1 : fn ∈ [nVault, nSetBit, nSetAvail].filterMap (core.table.lookup? ·) := hmem.1
  rw [List.mem_filterMap] at h1
  obtain ⟨nm, hnm, hl⟩ := h1
  have hname : fn.name = nm := beq_iff_eq.mp
    (List.find?_some (p := fun (f : InternalFunction) => f.name == nm) (by unfold FunctionTable.lookup? at hl; exact hl))
  rw [← hfn, hname]; exact hl

set_option maxRecDepth 4000 in
/-- OpenZeppelin 5 `AccessManaged` callee table bundle for `Managed` (proved once per contract). -/
def ozTable : OzFullTable core.table amSlot nMS nMD nCheck nAM nAuth nCC :=
  let getFn (k : String) := (core.table.lookup? k).getD { name := "", params := [], returns := [], body := .skip }
  { modT :=
      { fnMS := getFn nMS, fnMD := getFn nMD, fnCheck := getFn nCheck
        hlMS := rfl, hpMS := rfl, hretMS := rfl, hbodyMS := rfl
        hlMD := rfl, hpMD := rfl, hretMD := rfl, hbodyMD := rfl
        hlCheck := rfl, hpCheck := rfl, hretCheck := rfl }
    amT :=
      { fnAM := getFn nAM, fnAuth := getFn nAuth, fnCC := getFn nCC
        hlAM := rfl, hpAM := rfl, hretAM := rfl, hbodyAM := rfl
        hlAuth := rfl, hpAuth := rfl, hretAuth := rfl, hbodyAuth := rfl
        hlCC := rfl, hpCC := rfl, hretCC := rfl, hbodyCC := rfl }
    hbodyCheck := rfl
    hamLt := by decide }

theorem managed_rawField : RawField (effectiveFields managedImp.model) "_verity_raw_storage" :=
  ⟨{ name := "_verity_raw_storage", ty := .uint256, slot := some 1000 }, 1000, rfl, rfl, rfl⟩

theorem managed_unauthCore :
    ABI.Contract.findErrorDecl? core "AccessManagedUnauthorized" =
      some { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] } :=
  rfl

theorem managed_unauthModel :
    managedImp.model.errors.filter (·.name == "AccessManagedUnauthorized") =
      [⟨"AccessManagedUnauthorized", [.address]⟩] :=
  rfl

/-! ## Literal certificates (`#guard`-checked against `genFnA`) and kernel checks -/

private def bucketLayout : StorageLayout :=
  .struct [.packedScalar 0 13 false .uint256, .packedScalar 13 4 false .uint256]

private def vaultLayout : StorageLayout :=
  .struct [.packedScalar 0 32 false .uint256, .packedScalar 0 8 false .uint256,
    .packedScalar 8 1 false .bool, .mapping .uint256 (.scalar .uint256),
    .mapping .uint256 (.struct [.packedScalar 0 32 false .uint256, bucketLayout]),
    .mapping .uint256 (.scalar .uint256)]

private def vaultCallCert : StC :=
  .callPtr "raw_slot_3" vaultLayout []
    (.block (.cons 0 .skip (.cons 1 (.block (.cons 1 .aliasAssignSlot .nil)) .nil)))

def certQuota : DFnCertA :=
  { guards := [], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "newQuota", c := "newQuota", bits := 256, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false, events := [("QuotaUpdated", [256])], imms := [] }
    body := .captureVoid (.block (.cons 0 .aliasDecl (.mlet "newQuota" (.local 0)
      (.cons 1 vaultCallCert (.cons 0 (.aliasFrom 0)
        (.cons 1 (.storePath 0 (.cleanup (.local 0)) (.member0 (.root 0)))
          (.cons 1 (.emit [(0, .local 1)]) .nil))))))) }

def certCap : DFnCertA :=
  { guards := [(0, 64)], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "newCap", c := "newCap", bits := 64, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false, events := [], imms := [] }
    body := .captureVoid (.block (.cons 0 .aliasDecl (.mlet "newCap" (.local 0)
      (.cons 1 vaultCallCert (.cons 0 (.aliasFrom 0)
        (.cons 2 (.storePacked 0 (.cleanup (.local 0)) (.member (.root 0))) .nil)))))) }

def certFlag : DFnCertA :=
  { guards := [(0, 32), (1, 8), (2, 1)], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "id", c := "id", bits := 32, fb32 := false },
               { m := "flag", c := "flag", bits := 8, fb32 := false },
               { m := "allowed", c := "allowed", bits := 1, fb32 := false }]
    assume := { mappings := true, errors := [], reverts := false, events := [("FlagUpdated", [32, 8, 1])], imms := [] }
    body := .captureVoid (.block (.getter "raw_slot_3" (.cons 18 (.block
      (.cons 1 (.aliasFromPath "_verity_slice_tmp_58" (.letT (.member (.root 0))))
      (.cons 0 (.declAlias (.localVar "id") (.cleanup (.local 0)))
      (.cons 0 (.declAlias (.localVar "flag") (.cleanup (.local 2)))
      (.cons 0 (.declAlias (.localVar "allowed") (.local 4))
      (.cons 17 (.callVoid
        [.ptr { c := "_ic_arg_0", slot := 0, layout := .mapping .uint256 (.scalar .uint256), src := some "_verity_slice_tmp_58" },
         .loc { m := "id", c := "_ic_arg_1", bits := 32, fb32 := false },
         .loc { m := "flag", c := "_ic_arg_2", bits := 8, fb32 := false },
         .loc { m := "allowed", c := "_ic_arg_3", bits := 1, fb32 := false }]
        (.block (.cons 0 .skip (.cons 0 (.selfCleanup 0) (.cons 0 (.selfCleanup 1) (.cons 0 .skip
          (.cons 17 (.block
            (.cons 5 (.declBind (.cleanup (.scalarRead "_verity_raw_storage" 32
              (.mapping 0 (.root 0) (.chain (.letLoc 0) [.cleanup])))))
            (.mlet "data" (.local 0)
            (.cons 2 (.declBind (.cleanup (.castFit (.arith .shl 0 (.lit 1)
              (.letT (.mask 8 (.castFit (.local 3))))))))
            (.cons 9 (.storePath 4
              (.letT (.letT (.cleanup (.cleanup (.cleanup (.cleanup
                (.ternary (.local 5)
                  (.cleanup (.bit .bor 0 (.cleanup (.local 1)) (.cleanup (.local 0))))
                  (.cleanup (.bit .band 0 (.cleanup (.local 1))
                    (.letT (.cleanup (.cleanup (.bitNot (.cleanup (.local 0)))))))))))))))
              (.mapping 0 (.root 0) (.chain (.letLoc 3) [.cleanup]))) .nil))))) .nil))))))) .nil))))))
      (.cons 2 (.emit [(0, .local 0), (0, .local 1), (1, .letT (.notnot (.local 2)))]) .nil)))) }

def certPaused : DFnCertA :=
  { guards := [(0, 1)], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "frozen_", c := "frozen_", bits := 1, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false, events := [("FreezeUpdated", [1])], imms := [] }
    body := .captureVoid (.block (.cons 0 .aliasDecl (.mlet "frozen_" (.local 0)
      (.cons 1 vaultCallCert (.cons 0 (.aliasFrom 0)
        (.cons 2 (.storePacked 0 (.local 0) (.member (.root 0)))
          (.cons 2 (.emit [(1, .letT (.notnot (.local 1)))]) .nil))))))) }

def certBumpQuota : DFnCertA :=
  { guards := [], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "delta", c := "delta", bits := 256, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false, events := [("QuotaUpdated", [256])], imms := [] }
    body := .skip
    rets := [.uintN 256]
    preRets := []
    retBody := some (.getter "raw_slot_3"
      (.cons 5 (.declBind (.cleanup (.cleanup (.checkedAdd 2
        (.letT (.letT (.cleanup (.packed "_verity_raw_storage" 0 32 (.member0 (.root 0))))))
        (.cleanup (.local 0))))))
        (.cons 2 (.storePath 1 (.letT (.cleanup (.local 0))) (.member0 (.root 0)))
          (.cons 1 (.emit [(0, .local 0)]) .nil))),
      9, [(0, .cleanup (.local 0))]) }

def certSwapQuota : DFnCertA :=
  { guards := [], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "newQuota", c := "newQuota", bits := 256, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false, events := [("QuotaUpdated", [256])], imms := [] }
    body := .captureVoid (.block (.getter "raw_slot_3"
      (.cons 3 (.assignBind (.letT (.letT (.cleanup (.packed "_verity_raw_storage" 0 32 (.member0 (.root 0)))))))
        (.cons 2 (.storePath 1 (.letT (.cleanup (.local 1))) (.member0 (.root 0)))
          (.cons 1 (.emit [(0, .local 1)]) .nil)))))
    rets := [.uintN 256]
    preRets := ["prev"]
    retBody := none }

def certStampBucket : DFnCertA :=
  { guards := [(0, 32), (1, 104)], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "id", c := "id", bits := 32, fb32 := false },
               { m := "available", c := "available", bits := 104, fb32 := false }]
    assume := { mappings := true, errors := [], reverts := false,
                events := [("BucketStamped", [32, 104])], imms := [], usesTime := true }
    body := .captureVoid (.block (.getter "raw_slot_3" (.cons 11 (.block
      (.cons 3 (.aliasFromPathOff "_verity_slice_tmp_58" (.mapping 0 (.member (.root 0)) (.loc 0)))
      (.cons 0 (.declAlias (.localVar "available") (.cleanup (.local 1)))
      (.cons 8 (.callVoid
        [.ptr { c := "_ic_arg_0", slot := 1, layout := bucketLayout, src := some "_verity_slice_tmp_58" },
         .loc { m := "available", c := "_ic_arg_1", bits := 104, fb32 := false }]
        (.block (.cons 0 .skip (.cons 0 (.selfCleanup 0) (.cons 8 (.block
          (.cons 3 (.storePacked 1 (.letT (.cleanup (.local 0))) (.member0 (.root 0)))
          (.cons 5 (.storePacked 3 (.letT (.letT (.letT (.castMask (.cleanup .blockTimestamp)))))
            (.member0 (.root 0))) .nil))) .nil))))) .nil))))
      (.cons 1 (.emit [(0, .local 0), (0, .local 1)]) .nil)))) }

def certAdjustLedger : DFnCert :=
  { guards := some [(0, 32)], fmp := true, void := true
    params := [{ m := "id", c := "id", bits := 32, fb32 := false },
               { m := "addAmt", c := "addAmt", bits := 256, fb32 := false },
               { m := "subAmt", c := "subAmt", bits := 256, fb32 := false }]
    rets := []
    assume := { mappings := true, errors := [], reverts := false, events := [], imms := [], usesTime := false }
    body := .block (.cons 0 (.selfCleanup 0) (.cons 0 (.selfCleanup 1) (.cons 0 (.selfCleanup 2)
      (.cons 21 (.block (.getter "raw_slot" (.cons 20 (.unchecked (.block
        (.cons 10 (.compoundWrap false 1 (.letT (.local 1)) 4
          (.mapping 0 (.member (.root 0)) (.letLoc 0))
          (.mapping 0 (.member (.root 0)) (.loc 0))
          [({ m := "_verity_slice_tmp_0", c := "id", bits := 32, fb32 := false }, 0)] [])
        (.cons 10 (.compoundWrap true 1 (.letT (.local 2)) 4
          (.mapping 0 (.member (.root 0)) (.letLoc 0))
          (.mapping 0 (.member (.root 0)) (.loc 0))
          [({ m := "_verity_slice_tmp_5", c := "id", bits := 32, fb32 := false }, 0)] [])
        .nil)))) .nil))) .nil)))) }

#guard reprStr (genFnA st (body "setQuota") (coreFn "setQuota")) == reprStr (some certQuota)
#guard reprStr (genFnA st (body "setCap") (coreFn "setCap")) == reprStr (some certCap)
#guard reprStr (genFnA st (body "setFlag") (coreFn "setFlag")) == reprStr (some certFlag)
#guard reprStr (genFnA st (body "setFrozen") (coreFn "setFrozen")) == reprStr (some certPaused)
#guard reprStr (genFnA st (body "bumpQuota") (coreFn "bumpQuota")) == reprStr (some certBumpQuota)
#guard reprStr (genFnA st (body "swapQuota") (coreFn "swapQuota")) == reprStr (some certSwapQuota)
#guard reprStr (genFnA st (body "stampBucket") (coreFn "stampBucket")) == reprStr (some certStampBucket)
#guard reprStr (genFn st (body "adjustLedger") (coreFn "adjustLedger")) == reprStr certAdjustLedger

theorem setQuota_chk :
    chkFnA st certQuota (body "setQuota") (coreFn "setQuota") = true := by
  decide +kernel

theorem setCap_chk :
    chkFnA st certCap (body "setCap") (coreFn "setCap") = true := by
  decide +kernel

theorem setFlag_chk :
    chkFnA st certFlag (body "setFlag") (coreFn "setFlag") = true := by
  decide +kernel

theorem setFrozen_chk :
    chkFnA st certPaused (body "setFrozen") (coreFn "setFrozen") = true := by
  decide +kernel

theorem bumpQuota_chk :
    chkFnA st certBumpQuota (body "bumpQuota") (coreFn "bumpQuota") = true := by
  decide +kernel

theorem swapQuota_chk :
    chkFnA st certSwapQuota (body "swapQuota") (coreFn "swapQuota") = true := by
  decide +kernel

theorem stampBucket_chk :
    chkFnA st certStampBucket (body "stampBucket") (coreFn "stampBucket") = true := by
  decide +kernel

theorem adjustLedger_chk :
    chkFn st certAdjustLedger (body "adjustLedger") (coreFn "adjustLedger") = true := by
  decide +kernel

theorem setQuota_slice : certQuota.slice (body "setQuota") = ozModSlice amSlot := rfl
theorem setCap_slice : certCap.slice (body "setCap") = ozModSlice amSlot := rfl
theorem setFlag_slice : certFlag.slice (body "setFlag") = ozModSlice amSlot := rfl
theorem setFrozen_slice : certPaused.slice (body "setFrozen") = ozModSlice amSlot := rfl
theorem bumpQuota_slice : certBumpQuota.slice (body "bumpQuota") = ozModSlice amSlot := rfl
theorem swapQuota_slice : certSwapQuota.slice (body "swapQuota") = ozModSlice amSlot := rfl
theorem stampBucket_slice : certStampBucket.slice (body "stampBucket") = ozModSlice amSlot := rfl

/-! ## End-to-end theorems (zero `ModAgrees` / `KeepsWF` assumptions) -/

/-- **`setQuota(uint256 newQuota)`**, end-to-end across all 6 `restricted` modifier branches. -/
theorem managed_setQuota_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {q gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hq : lookupValue bindings "newQuota" = q) (hq' : q < 2 ^ 256)
    (hCd : world.calldata[0]? = some q) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setQuota") core core.table (coreFn "setQuota") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word q] ans :=
  directCertA_sound (ws := [q]) setQuota_chk ozTable setQuota_slice managed_rawField hS hWF hEnv
    hV0 hL ⟨hq, hq', trivial⟩
    (fun j hj => by have : j = 0 := by simp at hj; omega
                    subst this; exact hCd)
    hCdA hwr hCorr hEvA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certQuota] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`setCap(uint64 newCap)`**, end-to-end across all 6 `restricted` modifier branches. -/
theorem managed_setCap_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {cap gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hcap : lookupValue bindings "newCap" = cap) (hcap' : cap < 2 ^ 64)
    (hCd : world.calldata[0]? = some cap) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setCap") core core.table (coreFn "setCap") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word cap] ans :=
  directCertA_sound (ws := [cap]) setCap_chk ozTable setCap_slice managed_rawField hS hWF hEnv
    hV0 hL ⟨hcap, hcap', trivial⟩
    (fun j hj => by have : j = 0 := by simp at hj; omega
                    subst this; exact hCd)
    hCdA hwr hCorr hEvA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h) (fun _ h => by cases h)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`setFlag(uint32 id, uint8 flag, bool allowed)`**, end-to-end across all 6 `restricted`
    branches, exercising `SCert.letT`, `ECert.bitNot`, and `ECert.ternary` through a library
    mapping-storage-ref helper. -/
theorem managed_setFlag_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {id flag allowed gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hid : lookupValue bindings "id" = id) (hid' : id < 2 ^ 32)
    (hfl : lookupValue bindings "flag" = flag) (hfl' : flag < 2 ^ 8)
    (hal : lookupValue bindings "allowed" = allowed) (hal' : allowed < 2 ^ 1)
    (hCd0 : world.calldata[0]? = some id) (hCd1 : world.calldata[1]? = some flag)
    (hCd2 : world.calldata[2]? = some allowed) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hK : MappingKeccakAgrees oracle)
    (hEvFlag : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "FlagUpdated" [32, 8, 1])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setFlag") core core.table (coreFn "setFlag") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word id, Value.word flag, Value.word allowed] ans :=
  directCertA_sound (ws := [id, flag, allowed]) setFlag_chk ozTable setFlag_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hid, hid', hfl, hfl', hal, hal', trivial⟩
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
      rcases this with rfl | rfl | rfl <;> assumption)
    hCdA hwr hCorr hEvA
    (fun _ => hK) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certFlag] at he; subst he; exact hEvFlag)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`setFrozen(bool frozen_)`**, end-to-end across all 6 `restricted` branches, exercising
    packed `bool` lane writes (`!!ev`) with `Expr.var` RHS. -/
theorem managed_setFrozen_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {paused gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hp : lookupValue bindings "frozen_" = paused) (hp' : paused < 2 ^ 1)
    (hCd : world.calldata[0]? = some paused) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hEvPause : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "FreezeUpdated" [1])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setFrozen") core core.table (coreFn "setFrozen") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word paused] ans :=
  directCertA_sound (ws := [paused]) setFrozen_chk ozTable setFrozen_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hp, hp', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certPaused] at he; subst he; exact hEvPause)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`bumpQuota(uint256 delta) returns (uint256)`**, end-to-end (unnamed return, checked add,
    event, all 6 `restricted` modifier branches). -/
theorem managed_bumpQuota_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {delta gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hd : lookupValue bindings "delta" = delta) (hd' : delta < 2 ^ 256)
    (hCd : world.calldata[0]? = some delta) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "bumpQuota") core core.table (coreFn "bumpQuota") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word delta] ans :=
  directCertA_sound (ws := [delta]) bumpQuota_chk ozTable bumpQuota_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hd, hd', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certBumpQuota] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`swapQuota(uint256 newQuota) returns (uint256 prev)`**, end-to-end (named return with
    pre-slice `letVar prev 0`, all 6 `restricted` modifier branches). -/
theorem managed_swapQuota_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {q gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hq : lookupValue bindings "newQuota" = q) (hq' : q < 2 ^ 256)
    (hCd : world.calldata[0]? = some q) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "swapQuota") core core.table (coreFn "swapQuota") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word q] ans :=
  directCertA_sound (ws := [q]) swapQuota_chk ozTable swapQuota_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hq, hq', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certSwapQuota] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- **`stampBucket(uint32 id, uint104 available)`**, end-to-end (`block.timestamp` via `TimeAgrees`,
    nested struct member `aliasFromPathOff`, packed `uint104` + `uint32` writes, all 6 `restricted` branches). -/
theorem managed_stampBucket_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {id avail gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hid : lookupValue bindings "id" = id) (hid' : id < 2 ^ 32)
    (hav : lookupValue bindings "available" = avail) (hav' : avail < 2 ^ 104)
    (hCd0 : world.calldata[0]? = some id) (hCd1 : world.calldata[1]? = some avail)
    (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hK : MappingKeccakAgrees oracle)
    (hEvStamp : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "BucketStamped" [32, 104])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hT : TimeAgrees world ctx) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "stampBucket") core core.table (coreFn "stampBucket") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word id, Value.word avail] ans :=
  directCertA_sound (ws := [id, avail]) stampBucket_chk ozTable stampBucket_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hid, hid', hav, hav', trivial⟩
    (fun j hj => by
      have : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases this with rfl | rfl <;> assumption)
    hCdA hwr hCorr hEvA
    (fun _ => hK) (fun _ h => by cases h) (fun h => by cases h)
    (fun e he => by simp [certStampBucket] at he; subst he; exact hEvStamp)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange
    (fun _ => hT)

/-- **`adjustLedger(uint32 id, uint256 addAmt, uint256 subAmt)`**, end-to-end (unchecked `+=` and
    `-=` on a whole-word mapping slot via `StC.compoundWrap`). -/
theorem managed_adjustLedger_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {id addAmt subAmt : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hid : lookupValue bindings "id" = id) (hid' : id < 2 ^ 32)
    (hadd : lookupValue bindings "addAmt" = addAmt) (hadd' : addAmt < 2 ^ 256)
    (hsub : lookupValue bindings "subAmt" = subAmt) (hsub' : subAmt < 2 ^ 256)
    (hCd0 : world.calldata[0]? = some id) (hCd1 : world.calldata[1]? = some addAmt)
    (hCd2 : world.calldata[2]? = some subAmt) (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields managedImp.model) managedImp.model.errors
      managedImp.model.events (body "adjustLedger") core core.table (coreFn "adjustLedger")
      world bindings bc imm ctx cs [Value.word id, Value.word addAmt, Value.word subAmt] :=
  directCert_sound (ws := [id, addAmt, subAmt]) adjustLedger_chk hS hEnv hV0 hL
    ⟨hid, hid', hadd, hadd', hsub, hsub', trivial⟩
    (fun j hj => by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by simp at hj; omega
      rcases this with rfl | rfl | rfl <;> assumption)
    (fun _ => hK) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) st_subOK

/-! ## Constructive non-vacuity witness -/

private def witOracle : DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ _ => 109881816 * 2 ^ 224 }

private def witWorld : Verity.ContractState :=
  { Verity.defaultState with
    sender := Verity.Core.Address.ofNat 1
    thisAddress := Verity.Core.Address.ofNat 2
    msgValue := Verity.Core.Uint256.ofNat 0
    calldataSize := Verity.Core.Uint256.ofNat 36
    calldata := [7]
    selector := 0 }

private def witCtx : Context :=
  { storageFields := core.storageFields
    errorDecls := core.errorDecls
    eventDecls := []
    checked := true
    calldata := [0, 0, 0, 0] ++ wordToBytesBE 32 7
    sender := 1
    value := 0
    self := 2
    accountBalances := []
    accountCodes := []
    accountCodehashes := []
    blockEnv := { basefee := 0, blobbasefee := 0, chainid := 0, coinbase := 0, difficulty := 0,
                  gaslimit := 0, number := 0, prevrandao := 0, timestamp := 0, blockHashes := {} }
    txEnv := { gasprice := 0, origin := 0, blobHashes := [] }
    gasleft := 1000000
    selfDispatch? := none
    memoryAllocationLimit? := none }

private def witState : State := { storage := {}, events := [] }

private def witAdversary : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey :=
  { accepts := fun _ _ => true
    respond := fun _ _ => .revert [] []
    valid := fun _ _ => trivial }

private def witAnswerer : Answerer := fun q =>
  match q with
  | .external ow (.call _) => { success := false, returnData := ByteArray.empty, returnedGas := 0, postWorld := ow }
  | .external ow (.create _) => { address := 0, returnData := ByteArray.empty, returnedGas := 0, postWorld := ow }
  | .resource .gas => wordToU256 0
  | .resource .msize => wordToU256 0

private theorem wit_calldataAgrees : CalldataAgrees witWorld witCtx := by
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, by decide⟩
  · have hi36 : i < 36 := hi
    by_cases h4 : i < 4
    · match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    · simp only [witCtx, witWorld, modelCdByte, h4, ↓reduceIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [wordToBytesBE_getElem 32 7 (i - 4) (by omega)]
      rw [show (i - 4) / 32 = 0 by omega, show (i - 4) % 32 = i - 4 by omega]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        show 7 % 2 ^ 256 = 7 by decide, show 32 - 1 - (i - 4) = 31 - (i - 4) by omega]
  · have h36 : 36 ≤ i := hi
    have hge : ([7] : List Nat).length ≤ (i - 4) / 32 := by simp; omega
    simp [witWorld, modelCdByte, show ¬ i < 4 by omega, List.getElem?_eq_none hge]

private theorem wit_worldRel : WorldRel witCtx.self witWorld (snapshotWorld witCtx witState) := by
  refine ⟨worldRel_snapshotWorld_self (w := witWorld) (ctx := witCtx) (cs := witState)
    (fun s _ => by simp [witState, State.loadSlot, StorageMap.lookup?, witWorld, Verity.defaultState])
    (Or.inr rfl) (fun _ h => by simp [witState] at h), fun a _ => ?_⟩
  simp only [witWorld, witState, snapshotWorld, snapshotWorldSeed, snapshotSelfAccount,
    Verity.defaultState, Std.TreeMap.get?_eq_getElem?]
  by_cases h : wordToAddress witCtx.self = wordToAddress a
  · rw [h, Std.TreeMap.getElem?_insert_self]; rfl
  · have hne : compare (wordToAddress witCtx.self) (wordToAddress a) ≠ Ordering.eq := fun hc =>
      h (Std.LawfulEqCmp.eq_of_compare hc)
    rw [Std.TreeMap.getElem?_insert, if_neg hne]; rfl

/-- Constructive non-vacuity: all hypotheses of `managed_setCap_direct` are simultaneously
    inhabited, yielding a concrete `DirectAgreesE` instance. -/
theorem managed_setCap_nonvacuous :
    DirectAgreesE witOracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setCap") core core.table (coreFn "setCap") witWorld [("newCap", 7)]
      ⟨some witAdversary, some 100000⟩ (fun _ => 0) witCtx witState [Value.word 7] witAnswerer :=
  managed_setCap_direct (cap := 7) (gas := 100000)
    (decl := { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (fun s _ => by simp [witState, State.loadSlot, StorageMap.lookup?, witWorld, Verity.defaultState])
    (fun _ h => by simp [witState] at h) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl (by decide) rfl
    wit_calldataAgrees wit_worldRel
    (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h, fun _ => rfl⟩)
    (fun _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h)
    rfl rfl (by unfold ErrorSelectorAgrees oracleBytesHash witOracle; decide) rfl rfl (by decide)

/-! ## Mutants (each rejected by `chkFnA` in the kernel) -/

/-- Mutant 1: `setCap` checks `uint32` instead of `uint64` in its entry guard. -/
def capGuardUint32 : List MStmt :=
  (body "setCap").set 1 (.ite (.lt (.calldataload (.literal 4)) (.literal (2 ^ 32))) [] [.revertEmpty])

theorem mutant_cap_guard_rejected :
    chkFnA st certCap capGuardUint32 (coreFn "setCap") = false := by
  decide +kernel

/-- Mutant 2: `setQuota` writes to `VAULT_LOCATION + 1` instead of `VAULT_LOCATION`. -/
def quotaWrongSlot : List MStmt :=
  (body "setQuota").set 61
    (.letVar "raw_slot_3" (.literal (0x7334964e6b4990a783007346b80b19a75c66964c277a075ee87bef496eb6d400 + 1)))

theorem mutant_quota_slot_rejected :
    chkFnA st certQuota quotaWrongSlot (coreFn "setQuota") = false := by
  decide +kernel

/-- Mutant 3: `setCap` omits the `AccessManaged` modifier check (wrong `nCheck` callee). -/
def certCapWrongCheck : DFnCertA :=
  { certCap with nCheck := "__internal_wrong()" }

theorem mutant_wrong_check_rejected :
    chkFnA st certCapWrongCheck (body "setCap") (coreFn "setCap") = false := by
  decide +kernel

/-- Mutant 4: `setFlag` drops `bitNot` in the `false` branch of the ternary (`data & bit` instead of `data & ~bit`). -/
def flagDropBitNot : List MStmt :=
  (body "setFlag").map fun s => match s with
    | .ite c t _ => .ite c t [.assignVar "_verity_slice_tmp_65" (.bitAnd (.localVar "data_2") (.localVar "bit"))]
    | other => other

theorem mutant_flag_bitnot_rejected :
    chkFnA st certFlag flagDropBitNot (coreFn "setFlag") = false := by
  decide +kernel

/-- Mutant 5: `setFrozen` writes to byte offset 0 instead of byte offset 8 (wrong shift `0` vs `64`). -/
def pausedWrongOffset : List MStmt :=
  (body "setFrozen").map fun s => match s with
    | .setStorageArrayElement raw es (.bitOr a (.shl (.literal 64) v)) =>
        .setStorageArrayElement raw es (.bitOr a (.shl (.literal 0) v))
    | other => other

theorem mutant_frozen_offset_rejected :
    chkFnA st certPaused pausedWrongOffset (coreFn "setFrozen") = false := by
  decide +kernel

/-- Mutant 6: `bumpQuota` returns `0` instead of `next`. -/
def bumpQuotaWrongRet : List MStmt :=
  (body "bumpQuota").dropLast ++ [.returnValues [.literal 0]]

theorem mutant_bumpQuota_wrong_ret_rejected :
    chkFnA st certBumpQuota bumpQuotaWrongRet (coreFn "bumpQuota") = false := by
  decide +kernel

/-- Mutant 7: `swapQuota` returns `newQuota` instead of `prev`. -/
def swapQuotaWrongRet : List MStmt :=
  (body "swapQuota").dropLast ++ [.returnValues [.param "newQuota"]]

theorem mutant_swapQuota_wrong_ret_rejected :
    chkFnA st certSwapQuota swapQuotaWrongRet (coreFn "swapQuota") = false := by
  decide +kernel

/-- Mutant 8: `stampBucket` drops `usesTime := true` from its declared assumptions. -/
def certStampBucketNoTime : DFnCertA :=
  { certStampBucket with assume := { certStampBucket.assume with usesTime := false } }

theorem mutant_stampBucket_no_time_rejected :
    chkFnA st certStampBucketNoTime (body "stampBucket") (coreFn "stampBucket") = false := by
  decide +kernel

/-- Mutant 9: `adjustLedger` flips unchecked `sub` to `add` in the second compound assignment. -/
def adjustLedgerFlipSub : List MStmt :=
  (body "adjustLedger").map fun s => match s with
    | .setStorageArrayElement raw es (.sub a b) => .setStorageArrayElement raw es (.add a b)
    | other => other

theorem mutant_adjustLedger_flip_sub_rejected :
    chkFn st certAdjustLedger adjustLedgerFlipSub (coreFn "adjustLedger") = false := by
  decide +kernel

/-! ## `setBounds`: short-circuit `&&` + safe checked `*` (`bl + br ≤ 256`) -/

def certSetBounds : DFnCertA :=
  { guards := [(0, 16), (1, 16)],
    slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck,
    params := [⟨"lo", "lo", 16, false⟩, ⟨"hi", "hi", 16, false⟩],
    assume := { mappings := false,
                errors := [("InvalidBounds", [256, 256]), ("InvalidBounds", [256, 256])],
                reverts := false,
                events := [("BoundsUpdated", [16, 16])],
                imms := [], usesTime := false },
    body := .captureVoid (.block
      (.cons 7 (.requireCustomArgs 4
        (.letT (.shortCircuit false
          (.cmp .ne 0 (.mask 16 (.local 0)) (.lit 1))
          (.cmp .le 0 (.mask 16 (.local 0)) (.mask 16 (.local 1)))))
        [(1, .letT (.mask 16 (.local 0))), (1, .letT (.mask 16 (.local 1)))])
      (.cons 17 (.requireCustomArgs 14
        (.letT (.cmp .le 8
          (.letT (.tail .mul 4
            (.letT (.checkedAdd 0 (.lit 14) (.letT (.mask 16 (.local 1)))))
            (.letT (.mask 16 (.local 0)))))
          (.letT (.tail .mul 1
            (.letT (.mask 16 (.castFit (.local 1))))
            (.letT (.mask 16 (.castFit (.local 1))))))))
        [(1, .letT (.mask 16 (.local 0))), (1, .letT (.mask 16 (.local 1)))])
      (.cons 0 .aliasDecl
      (.mlet "hi" (.mask 16 (.local 1))
      (.mlet "hi" (.local 0)
      (.cons 1 (.callPtr "raw_slot_3" vaultLayout []
        (.block (.cons 0 .skip (.cons 1 (.block (.cons 1 .aliasAssignSlot .nil)) .nil))))
      (.cons 0 (.aliasFrom 0)
      (.cons 1 (.storePath 0 (.cleanup (.local 0)) (.member0 (.root 0)))
      (.cons 1 (.emit [(0, .local 2), (0, .local 3)]) .nil)))))))))) }

#guard (genFnA st (body "setBounds") (coreFn "setBounds")).isSome

theorem setBounds_chk : chkFnA st certSetBounds (body "setBounds") (coreFn "setBounds") = true := by
  decide +kernel

theorem setBounds_slice : certSetBounds.slice (body "setBounds") = ozModSlice amSlot := rfl

/-- **`setBounds(uint16 lo, uint16 hi)`**, end-to-end across all 6 `restricted` branches,
    exercising `ECert.shortCircuit` (`&&`) and `exprOK_mul_safe` (`bl + br ≤ 256`). -/
theorem managed_setBounds_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {lo hi gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hlo : lookupValue bindings "lo" = lo) (hlo' : lo < 2 ^ 16)
    (hhi : lookupValue bindings "hi" = hi) (hhi' : hi < 2 ^ 16)
    (hCd0 : world.calldata[0]? = some lo) (hCd1 : world.calldata[1]? = some hi)
    (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hErrBounds : ErrorAgrees (DCtx.mk oracle (effectiveFields managedImp.model)
      managedImp.model.errors core ctx core.table {} [] managedImp.model.events [] false false)
      "InvalidBounds" [256, 256])
    (hEvBounds : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "BoundsUpdated" [16, 16])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "setBounds") core core.table (coreFn "setBounds") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word lo, Value.word hi] ans :=
  directCertA_sound (ws := [lo, hi]) setBounds_chk ozTable setBounds_slice managed_rawField
    hS hWF hEnv hV0 hL ⟨hlo, hlo', hhi, hhi', trivial⟩
    (fun j hj => by
      have : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases this with rfl | rfl <;> assumption)
    hCdA hwr hCorr hEvA
    (fun h => by cases h)
    (fun e he => by simp [certSetBounds] at he; subst he; exact hErrBounds)
    (fun h => by cases h)
    (fun e he => by simp [certSetBounds] at he; subst he; exact hEvBounds)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

/-- Mutant 10: `setBounds` swaps the `then`/`else` branches of the short-circuit `&&` `ite`
    (turning `&&` into `||`). -/
def setBoundsFlipAndOr : List MStmt :=
  (body "setBounds").map fun s => match s with
    | .ite (.localVar c) [asg] [] => .ite (.localVar c) [] [asg]
    | other => other

theorem mutant_setBounds_flip_and_or_rejected :
    chkFnA st certSetBounds setBoundsFlipAndOr (coreFn "setBounds") = false := by
  decide +kernel

/-! ## `balanceVia(address token)`: general environment-relative `staticcall` view (`directCertE_sound`) -/

def certBalanceVia : DFnCertE :=
  { guards := some [(0, 160)]
    fmp := true
    void := false
    params := [{ m := "token", c := "token", bits := 160, fb32 := false }]
    rets := [.uintN 256]
    assume := { mappings := false, errors := [], reverts := false, events := [], imms := [] }
    noAlias := ["_sol_hoist_0"]
    body := .block (.cons 0 .skip (.cons 0 .skip (.cons 5 (.block
      (.mLetAddr "_verity_slice_tmp_0" "token"
        (.mLetSelf "_verity_slice_tmp_1"
          (.staticUint256 "_verity_slice_tmp_2" "_sol_hoist_0" "__ext0" 1889567281
            (.expr (.local 0)) [.selfVar "_verity_slice_tmp_1"]
            (.tailPureList (.exit (.ret1 (.letT (.cleanup (.local 0)))))))))) .nil))) }

#guard reprStr (genFnE st (genFn st (body "balanceVia") (coreFn "balanceVia")).assume
  (body "balanceVia") (coreFn "balanceVia")) == reprStr (some certBalanceVia)

theorem balanceVia_chk :
    chkFnE st certBalanceVia (body "balanceVia") (coreFn "balanceVia") = true := by
  decide +kernel

/-- **`balanceVia(address token)`**, end-to-end via `directCertE_sound` (mid-body `staticcall`
    word view returning `IBalanceOf(token).balanceOf(address(this))`). -/
theorem managed_balanceVia_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {tok gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (htok : lookupValue bindings "token" = tok) (htok' : tok < 2 ^ 160)
    (hCd : world.calldata[0]? = some tok)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "balanceVia") core core.table (coreFn "balanceVia") world bindings ⟨some A, some gas⟩ imm
      ctx cs [Value.word tok] ans :=
  directCertE_sound (ws := [tok]) balanceVia_chk hS hWF hEnv hV0 hL hImmL
    ⟨htok, htok', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hwr hSeedCode hCorr hEvA hTxA hns hCode256 hCodeA
    (fun h => by cases h) (fun _ h => by cases h) (fun h => by cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) st_subOK

/-- Constructive non-vacuity for `managed_balanceVia_direct`. -/
theorem managed_balanceVia_nonvacuous :
    DirectAgreesE witOracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "balanceVia") core core.table (coreFn "balanceVia") witWorld [("token", 7)]
      ⟨some witAdversary, some 100000⟩ (fun _ => 0) witCtx witState [Value.word 7] witAnswerer :=
  managed_balanceVia_direct (tok := 7) (gas := 100000)
    (fun s _ => by simp [witState, State.loadSlot, StorageMap.lookup?, witWorld, Verity.defaultState])
    (fun _ h => by simp [witState] at h) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by decide) rfl
    wit_worldRel
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h, fun _ => rfl⟩)
    (fun _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h)
    (fun _ _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h) rfl
    (fun _ => by change 0 < 2 ^ 256; decide)
    (fun _ _ h a => by simp [witAdversary, ByteExternalCall.Response.commit]; exact h a)

/-- Mutant 11: `balanceVia` uses the wrong 4-byte selector (`0` instead of `0x70a08231`). -/
def certBalanceViaWrongSel : DFnCertE :=
  { certBalanceVia with
    body := .block (.cons 0 .skip (.cons 0 .skip (.cons 5 (.block
      (.mLetAddr "_verity_slice_tmp_0" "token"
        (.mLetSelf "_verity_slice_tmp_1"
          (.staticUint256 "_verity_slice_tmp_2" "_sol_hoist_0" "__ext0" 0
            (.expr (.local 0)) [.selfVar "_verity_slice_tmp_1"]
            (.tailPureList (.exit (.ret1 (.letT (.cleanup (.local 0)))))))))) .nil))) }

theorem mutant_balanceVia_wrong_selector_rejected :
    chkFnE st certBalanceViaWrongSel (body "balanceVia") (coreFn "balanceVia") = false := by
  decide +kernel

/-! ## `syncQuotaFrom(address token)`: `restricted` + `staticcall` + storage write (`directCertAE_sound`) -/

def certSyncQuotaFrom : DFnCertAE :=
  { guards := [(0, 160)], slLen := 60, nMS := nMS, nMD := nMD, nCheck := nCheck
    params := [{ m := "token", c := "token", bits := 160, fb32 := false }]
    assume := { mappings := false, errors := [], reverts := false,
                events := [("QuotaUpdated", [256])], imms := [] }
    noAlias := ["_sol_hoist_0", "bal"]
    body := .captureVoid (.block (.mLetAddr "_verity_slice_tmp_58" "token"
      (.mLetSelf "_verity_slice_tmp_59"
        (.staticUint256 "_verity_slice_tmp_60" "_sol_hoist_0" "__ext0" 1889567281
          (.expr (.local 0)) [.selfVar "_verity_slice_tmp_59"]
          (.tailPureList (.cons 1 (.declBind (.cleanup (.local 0)))
            (.getter "raw_slot_3"
              (.cons 2 (.storePath 1 (.letT (.cleanup (.local 0))) (.member0 (.root 0)))
                (.cons 1 (.emit [(0, .local 0)]) .nil))))))))) }

#guard reprStr (genFnAE st (body "syncQuotaFrom") (coreFn "syncQuotaFrom")) ==
  reprStr (some certSyncQuotaFrom)

theorem syncQuotaFrom_chk :
    chkFnAE st certSyncQuotaFrom (body "syncQuotaFrom") (coreFn "syncQuotaFrom") = true := by
  decide +kernel

theorem syncQuotaFrom_slice :
    certSyncQuotaFrom.slice (body "syncQuotaFrom") = ozModSlice amSlot := rfl

/-- **`syncQuotaFrom(address token)`**, end-to-end across all 6 `restricted` branches plus a
    mid-body `staticcall` (`IBalanceOf(token).balanceOf(address(this))`), ERC-7201 storage write,
    and `QuotaUpdated` event via `directCertAE_sound`. -/
theorem managed_syncQuotaFrom_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {tok gas : Nat}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey} {ans : Answerer}
    {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage) (hEnv : EnvAgrees world ctx)
    (hV0 : world.msgValue.val = 0) (hL : ctx.storageFields = core.storageFields)
    (hImmL : ctx.immutableFields = core.immutableFields)
    (htok : lookupValue bindings "token" = tok) (htok' : tok < 2 ^ 160)
    (hCd : world.calldata[0]? = some tok) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hEvQuota : EventOK (DCtx.mk oracle (effectiveFields managedImp.model) managedImp.model.errors
      core ctx core.table {} [] managedImp.model.events [] false false) "QuotaUpdated" [256])
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl)
    (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    DirectAgreesE oracle (effectiveFields managedImp.model) managedImp.model.errors
      (body "syncQuotaFrom") core core.table (coreFn "syncQuotaFrom") world bindings
      ⟨some A, some gas⟩ imm ctx cs [Value.word tok] ans :=
  directCertAE_sound (ws := [tok]) syncQuotaFrom_chk ozTable syncQuotaFrom_slice managed_rawField
    hS hWF hEnv hV0 hL hImmL ⟨htok, htok', trivial⟩
    (fun j hj => by
      have : j = 0 := by simp at hj; omega
      subst this; exact hCd)
    hCdA hwr hCorr hEvA hTxA hCode256 hCodeA (fun h => by cases h) (fun _ h => by cases h)
    (fun h => by cases h) (fun e he => by simp [certSyncQuotaFrom] at he; subst he; exact hEvQuota)
    st_subOK hedecl hefields managed_unauthCore managed_unauthModel hErrSel hmemLim hns hRange

private def witOracleAE : DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ len =>
      if len == "QuotaUpdated(uint256)".length then
        55983619870644896564386558864360614854804135552488759625884092310427373903728
      else
        2962407899049659846199878733061115046068552754203029437903290378340066656256 }

private def witQuotaDecl : EventDecl :=
  { name := "QuotaUpdated"
    indexedCount := 0
    topic? := some 55983619870644896564386558864360614854804135552488759625884092310427373903728
    fields := [{ ty := Ty.uint256, indexed := false }] }

private def witCtxAE : Context :=
  { witCtx with eventDecls := core.eventDecls }

/-- Constructive non-vacuity for `managed_syncQuotaFrom_direct`. -/
theorem managed_syncQuotaFrom_nonvacuous :
    DirectAgreesE witOracleAE (effectiveFields managedImp.model) managedImp.model.errors
      (body "syncQuotaFrom") core core.table (coreFn "syncQuotaFrom") witWorld [("token", 7)]
      ⟨some witAdversary, some 100000⟩ (fun _ => 0) witCtxAE witState [Value.word 7] witAnswerer :=
  managed_syncQuotaFrom_direct (tok := 7) (gas := 100000)
    (decl := { name := "AccessManagedUnauthorized", selector := 109881816, fields := [Ty.address] })
    (fun s _ => by simp [witState, State.loadSlot, StorageMap.lookup?, witWorld, Verity.defaultState])
    (fun _ h => by simp [witState] at h) ⟨rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl (by decide) rfl
    ⟨wit_calldataAgrees.1, wit_calldataAgrees.2, wit_calldataAgrees.3, wit_calldataAgrees.4⟩
    (by simpa [witCtxAE, snapshotWorld, snapshotWorldSeed, snapshotSelfAccount, snapshotOtherAccounts, witState] using wit_worldRel)
    (fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h, fun _ => rfl⟩)
    (fun _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h)
    (fun _ _ _ h => by simp [witAdversary, ByteExternalCall.Response.succeeded] at h)
    (fun _ => by change 0 < 2 ^ 256; decide)
    (fun _ _ h a => by simp [witAdversary, ByteExternalCall.Response.commit]; exact h a)
    (eventOK_of_decl (decl := witQuotaDecl)
      (t := 55983619870644896564386558864360614854804135552488759625884092310427373903728)
      rfl rfl rfl rfl (by unfold EventTopicAgrees oracleBytesHash witOracleAE; decide))
    rfl rfl (by unfold ErrorSelectorAgrees oracleBytesHash witOracleAE; decide) rfl rfl (by decide)

/-- Mutant 12: `syncQuotaFrom` uses the wrong 4-byte selector (`0` instead of `0x70a08231`). -/
def certSyncQuotaFromWrongSel : DFnCertAE :=
  { certSyncQuotaFrom with
    body := .captureVoid (.block (.mLetAddr "_verity_slice_tmp_58" "token"
      (.mLetSelf "_verity_slice_tmp_59"
        (.staticUint256 "_verity_slice_tmp_60" "_sol_hoist_0" "__ext0" 0
          (.expr (.local 0)) [.selfVar "_verity_slice_tmp_59"]
          (.tailPureList (.cons 1 (.declBind (.cleanup (.local 0)))
            (.getter "raw_slot_3"
              (.cons 2 (.storePath 1 (.letT (.cleanup (.local 0))) (.member0 (.root 0)))
                (.cons 1 (.emit [(0, .local 0)]) .nil))))))))) }

theorem mutant_syncQuotaFrom_wrong_selector_rejected :
    chkFnAE st certSyncQuotaFromWrongSel (body "syncQuotaFrom") (coreFn "syncQuotaFrom") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Managed
