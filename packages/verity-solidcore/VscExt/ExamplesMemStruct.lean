-- Generic library content. See README.md, section "Memory structs (v7)".
import VscExt.EntryFM
import VscExt.EntryMLogs
import VeritySolidCore.Examples.KeccakOracle

/-!
# Flat value-field memory structs end to end and adversarial mutants (generic)

Exercises the v7 memory-struct layer (`VscExt.MemStruct`, `VscExt.MemCalls`, `VscExt.CertM`,
`VscExt.EntryFM`):

1. **Positive end-to-end example (`memStructEntry_direct`)**:
   A contract with flat 2-field struct `P2 = { uint256 a; uint64 b; }`, storage fields `slotA`,
   `slotB`, `slotC`, and custom error `NotInit(uint256)`:
   * producer `_snap(uint64 k) returns (P2 memory r)` (fallthrough named return, localized, writes
     `r[0] = slotA`, `r[1] = k`);
   * modifier-shaped entry `f(uint64 k)`: declares `_h` and `_r`, calls `_snap(k)` into `_r` (L6),
     assigns `_h = _r` (freezes both), aliases `snap = _h` (freezes), executes a storage write
     `slotB = uint256(k)` across live `snap` (L1–L4 via `StM.w`), and calls consumer `_apply(k, snap)`
     (L5: `memoryLocalize` no-op, read-hoisting both fields, custom-error revert `NotInit(k)` if
     `ta == 0`, storage write `slotC = uint256(tb)`);
   * kernel-decided via `chkFnEM` (`memStructEntry_ok`) and proved end to end with logs via
     `directCertEM_sound_logs` (`memStructEntry_direct`, `hE` discharged).
2. **Positive control (`unfrozenMutation_direct`)**:
   Explicit-return producer `_snapRet(k)` (`return r;`) returns a FRESH, UNFROZEN struct `_r`;
   the caller mutates `_r[1] = k` in place BEFORE aliasing and passes `_r` to `_apply(k, _r)`.
   Accepted by `chkFnEM` (`unfrozenMutation_ok`) and proved via `directCertEM_sound_logs`.
3. **V1 importer aliasing bug guard (gated negative mutants)**:
   Rejects all four shapes of the V1 importer memory-struct aliasing bug (external/live struct
   parameter returned by an internal helper and subsequently mutated):
   * `mutant_v1_ident_rejected` (`return p`),
   * `mutant_v1_identTuple_rejected` (`return (p, 1)`),
   * `mutant_v1_identCond_rejected` (`if (c) return p else return r`),
   * `mutant_v1_identNamed_rejected` (`memoryLocalize P2 "r"; r = p`),
   * `mutant_v1_callerMutate_rejected` (caller invokes `ident(x)` then mutates `y[0] = 7`).
4. **Memory-struct alias/escape attacks & L1–L4 / field mutants (all kernel-decided `= false`)**:
   * Program C duplicate return (`mutant_dupReturn_rejected`),
   * Program A writing frozen alias/source/copy/assign (`mutant_writeFrozen*_rejected`),
   * Program E nested non-scalar struct (`mutant_nestedStruct*_rejected`),
   * T6 memory array / bytes params (`mutant_arrayParam_rejected`, `mutant_bytesParam_rejected`),
   * L4 clobbered model field (`mutant_l4_modelFieldClobbered_rejected`),
   * L1–L3 frame write & rebind (`mutant_frameWriteMem_rejected`, `mutant_frameRebind_rejected`),
   * field index & width errors (`mutant_wrongFieldIndex_rejected`, `mutant_wrongFieldWidth_rejected`).
-/

namespace VscExt.ExamplesMemStruct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open EvmCompiler.Simulation
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VscExt

set_option autoImplicit false

/-! ## Generic contract & internal helpers -/

/-- Flat 2-field value struct `P2 = { uint256 a; uint64 b; }`. -/
def P2 : Ty := .tuple [.uint256, .uint256]

/-- SolidCore selector of `NotInit(uint256)` (checked by `#guard` against real Keccak below). -/
def notInitSel : Nat := 4134000691

def notInitDecl : ErrorDecl := ⟨"NotInit", notInitSel, [.uint256]⟩

#guard VeritySolidCore.Examples.KeccakOracle.selectorAgrees "NotInit(uint256)" notInitSel

/-- Storage fields `slotA` (slot 0) and raw storage `_raw` (for storage-pointer writes). -/
def fieldsM : List Field :=
  [{ name := "slotA", ty := .uint256, slot := some 0 },
   { name := "_raw", ty := .uint256, slot := some 1 }]

def storageDeclsM : List StorageField :=
  [{ name := "slotA", slot := 0, ty? := some .uint256, layout? := some (.scalar .uint256) }]

def errsM : List ErrorDef := [⟨"NotInit", [.uint256]⟩]

def uninitPtr : String := "__solidcore_uninitialized_storage_return"
def boxLay : StorageLayout := .struct [.scalar .uint256]

/-- Storage-pointer getter `_boxB()` at slot 100. -/
def fnBoxB : InternalFunction :=
  { name := "_boxB", params := [], returns := [⟨"$", .uint256, true⟩],
    body := .block [.skip, .block [.storageAliasAssignSlot "$" 100 boxLay]] }

/-- Storage-pointer getter `_boxC()` at slot 101. -/
def fnBoxC : InternalFunction :=
  { name := "_boxC", params := [], returns := [⟨"$", .uint256, true⟩],
    body := .block [.skip, .block [.storageAliasAssignSlot "$" 101 boxLay]] }

/-- Producer `_snap(uint64 n) returns (P2 memory r)` (fallthrough named return). -/
def fnSnap : InternalFunction :=
  { name := "_snap",
    params := [⟨"n", .uint256, false⟩],
    returns := [⟨"r", P2, false⟩],
    body := .block [
      .memoryLocalize P2 "r",
      .assign (.index (.var "r") (.word 0)) (.storageIdent "slotA"),
      .assign (.index (.var "r") (.word 1)) (.var "n")
    ] }

/-- Producer `_snapRet(uint64 n) returns (P2 memory r)` (explicit `return r;`). -/
def fnSnapRet : InternalFunction :=
  { name := "_snapRet",
    params := [⟨"n", .uint256, false⟩],
    returns := [⟨"r", P2, false⟩],
    body := .block [
      .memoryLocalize P2 "r",
      .assign (.index (.var "r") (.word 0)) (.storageIdent "slotA"),
      .assign (.index (.var "r") (.word 1)) (.var "n"),
      .returnValues [.var "r"]
    ] }

/-- Read-only consumer `_apply(uint256 k, P2 memory s)`: localizes `s`, read-hoists both fields
    (field 0 plain, field 1 with `uintCleanup 64`), reverts `NotInit(k)` if `ta == 0`, writes `tb`
    to storage slot 101 via pointer getter `_boxC()`. -/
def fnApply : InternalFunction :=
  { name := "_apply",
    params := [⟨"k", .uint256, false⟩, ⟨"s", P2, false⟩],
    returns := [],
    body := .block [
      .memoryLocalize P2 "s",
      .varDecl .uint256 "ta" (some (.index (.var "s") (.word 0))),
      .varDecl .uint256 "tb" (some (.castOp .uintCleanup 64 (.index (.var "s") (.word 1)))),
      .requireCustom (.binary .ne (.var "ta") (.word 0)) "NotInit" [.var "k"],
      .block [
        .storageAlias "_ret_c" uninitPtr,
        .captureReturn ["_ret_c"] (.internalCall ["_ret_c"] "_boxC" []),
        .storageAliasFrom "pc" "_ret_c",
        .assign (.index (.var "pc") (.word 0)) (.castOp .uintCleanup 256 (.var "tb"))
      ]
    ] }

/-- V1 bug helper: `ident(P2 memory p) returns (P2 memory r) { return p; }` (MUST be rejected!). -/
def fnV1Ident : InternalFunction :=
  { name := "_v1Ident",
    params := [⟨"p", P2, false⟩],
    returns := [⟨"r", P2, false⟩],
    body := .block [.returnValues [.var "p"]] }

def tableM : FunctionTable := [fnBoxB, fnBoxC, fnSnap, fnSnapRet, fnApply, fnV1Ident]

def contractM : Contract :=
  { storageFields := storageDeclsM, errorDecls := [notInitDecl] }

def stM : DStatic :=
  { fields := fieldsM, errs := errsM, P := contractM, table := tableM, checked := true }

def assumeM : DAssume :=
  { errors := [("NotInit", [256])], reverts := true }

/-! ## Example 1: Modifier-shaped producer → alias → storage-writing body → consumer -/

def cfnMain : FunctionDef :=
  { name := "f", selector? := none,
    params := [⟨"k", .uint256, false⟩, ⟨"n", .uint256, false⟩],
    returns := [],
    body := .block [
      .memoryVarDecl P2 "_h" none,
      .memoryVarDecl P2 "_r" none,
      .captureReturn ["_r"] (.internalCall ["_r"] "_snap" [.var "n"]),
      .assign (.var "_h") (.var "_r"),
      .memoryVarDecl P2 "snap" (some (.var "_h")),
      .block [
        .storageAlias "_ret_b" uninitPtr,
        .captureReturn ["_ret_b"] (.internalCall ["_ret_b"] "_boxB" []),
        .storageAliasFrom "pb" "_ret_b",
        .assign (.index (.var "pb") (.word 0)) (.castOp .uintCleanup 256 (.var "k"))
      ],
      .captureReturn [] (.internalCall [] "_apply" [.var "k", .var "snap"])
    ] }

def msMain : List Bytes.MStmt :=
  [ .letVar "s0" (.storage "slotA"),
    .letVar "s1" (.localVar "n"),
    .letVar "pb" (.literal 100),
    .setStorageArrayElement "_raw" (.localVar "pb") (.localVar "k"),
    .requireError (.logicalNot (.eq (.localVar "s0") (.literal 0))) "NotInit" [.localVar "k"],
    .letVar "pc" (.literal 101),
    .setStorageArrayElement "_raw" (.localVar "pc") (.localVar "s1") ]

def bodyMain : List Bytes.MStmt :=
  prologueOf (some [(1, 64)]) true ++ msMain ++ [.stop]

/-- Certificate for `_snap` / `_snapRet` rest statements: write field 0 (`slotA`) and field 1 (`n`). -/
def snapRestCert : LCM :=
  .item 1 (.memFieldWrite .storageField) (.last (.memFieldWrite (.local 0)))

/-- Certificate for `_apply`: `memoryLocalizeNoop`, two `memFieldRead`s, `requireCustom`, pointer store. -/
def applyBodyCert : StM :=
  let storeC : StW := .z (.y (.x (.mutPureX (.block
    (.getter "pc" (.cons 1 (.storePath 0 (.cleanup (.local 0)) (.member0 (.root 0))) .nil))))))
  let reqC : StW := .z (.y (.x (.mutPureX (.require (.cmp .ne 1 (.local 1) (.lit 256))))))
  .block (
    .item 0 .memLocalizeNoop (
    .item 0 .memFieldRead (
    .item 0 .memFieldRead (
    .item 1 (.w [] 4 reqC) (
    .last (.w [] 8 storeC))))))

def certMain : DFnCertEM :=
  let storeB : StW := .z (.y (.x (.mutPureX (.block
    (.getter "pb" (.cons 1 (.storePath 0 (.cleanup (.local 0)) (.member0 (.root 0))) .nil))))))
  { guards := some [(1, 64)], fmp := true, void := true,
    params := [⟨"k", "k", 256, false⟩, ⟨"n", "n", 64, false⟩], assume := assumeM,
    body := .block (
      .item 0 (.memDeclEmpty [256, 64]) (
      .item 0 (.memDeclEmpty [256, 64]) (
      .item 2 (.memCallProd [.scalar (.loc ⟨"n", "n", 64, false⟩)] [] 8 0 .nil snapRestCert) (
      .item 0 .memAssignAlias (
      .item 0 .memAliasShare (
      .item 2 (.w [] 8 storeB) (
      .last (.memCallCons [.scalar (.loc ⟨"k", "k", 256, false⟩), .mem "snap"] [] 8 applyBodyCert)))))))) }

/-- **Accepted (kernel)**: full producer + alias + storage-writing body + consumer entry point. -/
theorem memStructEntry_ok : chkFnEM stM certMain bodyMain cfnMain = true := by decide +kernel

theorem notInitM_model : stM.errs.filter (·.name == "NotInit") = [⟨"NotInit", [.uint256]⟩] := rfl
theorem notInitM_core : ABI.Contract.findErrorDecl? stM.P "NotInit" = some notInitDecl := rfl
theorem notInitM_sig : "NotInit(uint256)" = "NotInit" ++ "(uint256)" := by decide +kernel

theorem notInitM_agrees {X : DCtx} (hP : X.P = stM.P) (herrs : X.errs = stM.errs)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle "NotInit(uint256)" notInitSel) :
    ∀ e ∈ assumeM.errors, ErrorAgrees X e.1 e.2 := by
  intro e he
  simp only [assumeM, List.mem_singleton] at he; subst he
  exact errorAgrees_uint256 (herrs ▸ notInitM_model) (hP ▸ notInitM_core) rfl rfl (notInitM_sig ▸ hSel)

/-- **End to end with logs (`directCertEM_sound_logs`, `hE` discharged)**:
    producer → alias → storage write → consumer agrees on status, bytes, storage, and logs. -/
theorem memStructEntry_direct {gas : Nat} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stM.P.storageFields) (hImmL : ctx.immutableFields = stM.P.immutableFields)
    (hArgs : ArgsBound bindings (certMain.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hErr : ctx.errorDecls = stM.P.errorDecls)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "NotInit(uint256)" notInitSel) :
    ∃ fr, executeBody oracle stM.fields world bindings bodyMain stM.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees stM.P (cfnMain.returns.map (·.ty)) oracle stM.evs cs.events fr
          (callAns m ans stM.table ctx cfnMain cs (ws.map Value.word)) :=
  directCertEM_sound_logs memStructEntry_ok hS hWF hEnv hV0 hL hImmL hArgs hCd hwr hSeedCode hCorr hEvA hTxA hns
    hCode256 hCodeA (fun h => absurd h (by decide)) (notInitM_agrees rfl rfl hSel) (fun _ => hErr)
    (fun _ h => by simp [certMain, assumeM] at h) (fun _ h => by simp [certMain, assumeM] at h)

/-! ## Example 2 (positive control): Mutating an UNFROZEN fresh producer result in place -/

def cfnUnfrozen : FunctionDef :=
  { name := "fMut", selector? := none,
    params := [⟨"k", .uint256, false⟩, ⟨"n", .uint256, false⟩],
    returns := [],
    body := .block [
      .memoryVarDecl P2 "_r" none,
      .captureReturn ["_r"] (.internalCall ["_r"] "_snapRet" [.var "n"]),
      .assign (.index (.var "_r") (.word 1)) (.word 7),
      .captureReturn [] (.internalCall [] "_apply" [.var "k", .var "_r"])
    ] }

def msUnfrozen : List Bytes.MStmt :=
  [ .letVar "s0" (.storage "slotA"),
    .letVar "s1" (.localVar "n"),
    .letVar "s1b" (.literal 7),
    .requireError (.logicalNot (.eq (.localVar "s0") (.literal 0))) "NotInit" [.localVar "k"],
    .letVar "pc" (.literal 101),
    .setStorageArrayElement "_raw" (.localVar "pc") (.localVar "s1b") ]

def bodyUnfrozen : List Bytes.MStmt :=
  prologueOf (some [(1, 64)]) true ++ msUnfrozen ++ [.stop]

def certUnfrozen : DFnCertEM :=
  { guards := some [(1, 64)], fmp := true, void := true,
    params := [⟨"k", "k", 256, false⟩, ⟨"n", "n", 64, false⟩], assume := assumeM,
    body := .block (
      .item 0 (.memDeclEmpty [256, 64]) (
      .item 2 (.memCallProd [.scalar (.loc ⟨"n", "n", 64, false⟩)] [] 8 0 .nil snapRestCert) (
      .item 1 (.memFieldWrite (.lit 64)) (
      .last (.memCallCons [.scalar (.loc ⟨"k", "k", 256, false⟩), .mem "_r"] [] 8 applyBodyCert))))) }

/-- **Positive control (kernel)**: explicit-return producer `_snapRet` yields an UNFROZEN struct,
    so in-place mutation `_r[1] = 7` is accepted before passing `_r` to `_apply`. -/
theorem unfrozenMutation_ok : chkFnEM stM certUnfrozen bodyUnfrozen cfnUnfrozen = true := by
  decide +kernel

/-- **Positive control end to end (`directCertEM_sound_logs`)**. -/
theorem unfrozenMutation_direct {gas : Nat} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stM.P.storageFields) (hImmL : ctx.immutableFields = stM.P.immutableFields)
    (hArgs : ArgsBound bindings (certUnfrozen.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hErr : ctx.errorDecls = stM.P.errorDecls)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "NotInit(uint256)" notInitSel) :
    ∃ fr, executeBody oracle stM.fields world bindings bodyUnfrozen stM.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees stM.P (cfnUnfrozen.returns.map (·.ty)) oracle stM.evs cs.events fr
          (callAns m ans stM.table ctx cfnUnfrozen cs (ws.map Value.word)) :=
  directCertEM_sound_logs unfrozenMutation_ok hS hWF hEnv hV0 hL hImmL hArgs hCd hwr hSeedCode hCorr hEvA hTxA hns
    hCode256 hCodeA (fun h => absurd h (by decide)) (notInitM_agrees rfl rfl hSel) (fun _ => hErr)
    (fun _ h => by simp [certUnfrozen, assumeM] at h) (fun _ h => by simp [certUnfrozen, assumeM] at h)

/-! ## Gated Negative Mutants: V1 Importer Aliasing Bug Guard -/

/-- **V1 Mutant 1**: `ident(P2 memory p) returns (P2 memory r) { return p; }` rejected by `producerOK`. -/
theorem mutant_v1_ident_rejected : producerOK tableM 8 fnV1Ident = false := by decide +kernel

/-- **V1 Mutant 2**: `identTuple(P2 memory p) returns (P2 memory, uint256) { return (p, 1); }` rejected. -/
theorem mutant_v1_identTuple_rejected :
    producerOK tableM 8
      { name := "_v1Tuple", params := [⟨"p", P2, false⟩],
        returns := [⟨"r", P2, false⟩, ⟨"n", .uint256, false⟩],
        body := .block [.returnValues [.var "p", .word 1]] } = false := by decide +kernel

/-- **V1 Mutant 3**: conditional return `if (c) return p; else return r;` rejected by `producerOK`. -/
theorem mutant_v1_identCond_rejected :
    producerOK tableM 8
      { name := "_v1Cond", params := [⟨"c", .bool, false⟩, ⟨"p", P2, false⟩],
        returns := [⟨"r", P2, false⟩],
        body := .block [
          .memoryLocalize P2 "r",
          .ifElse (.var "c") (.returnValues [.var "p"]) (.returnValues [.var "r"])
        ] } = false := by decide +kernel

/-- **V1 Mutant 4**: named return aliasing param `memoryLocalize P2 "r"; r = p;` rejected by `producerOK`. -/
theorem mutant_v1_identNamed_rejected :
    producerOK tableM 8
      { name := "_v1Named", params := [⟨"p", P2, false⟩],
        returns := [⟨"r", P2, false⟩],
        body := .block [.memoryLocalize P2 "r", .assign (.var "r") (.var "p")] } = false := by decide +kernel

/-- **V1 Mutant 5 (end-to-end caller shape)**: caller passes live `x` into `_v1Ident(x)` into `y`
    and then mutates `y[0] = 7` — rejected by `chkListM`! -/
theorem mutant_v1_callerMutate_rejected :
    (chkListM stM assumeM [] { locals := [] } [] 128 [] (.entry [])
      (.item 0 (.memDeclEmpty [256, 64]) (
       .item 0 (.memDeclEmpty [256, 64]) (
       .item 0 (.memCallProd [.mem "x"] [] 8 0 .nil .nil) (
       .last (.memFieldWrite (.lit 256))))))
      [.letVar "v" (.literal 7)]
      [.memoryVarDecl P2 "x" none,
       .memoryVarDecl P2 "y" none,
       .captureReturn ["y"] (.internalCall ["y"] "_v1Ident" [.var "x"]),
       .assign (.index (.var "y") (.word 0)) (.word 7)]).isSome = false := by decide +kernel

/-! ## Gated Negative Mutants: Alias, Escape, and Nested-Struct Attacks -/

/-- **Duplicate-return mutant**: producer returning the same freshly localized struct twice `(r, r)` rejected. -/
theorem mutant_dupReturn_rejected :
    producerOK tableM 8
      { name := "_dup", params := [],
        returns := [⟨"a", P2, false⟩, ⟨"b", P2, false⟩],
        body := .block [.memoryLocalize P2 "a", .returnValues [.var "a", .var "a"]] } = false := by
  decide +kernel

/-- **Alias-write mutant**: `y = x` (`memAliasShare`), then `y[0] = 7` rejected. -/
theorem mutant_writeFrozenAlias_rejected :
    (chkListM stM assumeM [] { locals := [] } [] 128 [] (.entry [])
      (.item 0 (.memDeclEmpty [256, 64]) (
       .item 0 .memAliasShare (
       .last (.memFieldWrite (.lit 256)))))
      [.letVar "v" (.literal 7)]
      [.memoryVarDecl P2 "x" none,
       .memoryVarDecl P2 "y" (some (.var "x")),
       .assign (.index (.var "y") (.word 0)) (.word 7)]).isSome = false := by decide +kernel

/-- **Source-write mutant**: `y = x` (`memAliasShare`), then `x[0] = 7` rejected. -/
theorem mutant_writeFrozenSource_rejected :
    (chkListM stM assumeM [] { locals := [] } [] 128 [] (.entry [])
      (.item 0 (.memDeclEmpty [256, 64]) (
       .item 0 .memAliasShare (
       .last (.memFieldWrite (.lit 256)))))
      [.letVar "v" (.literal 7)]
      [.memoryVarDecl P2 "x" none,
       .memoryVarDecl P2 "y" (some (.var "x")),
       .assign (.index (.var "x") (.word 0)) (.word 7)]).isSome = false := by decide +kernel

/-- **Copy-alias-write mutant**: `y = x` (`memAliasCopy`), then `y[0] = 7` rejected. -/
theorem mutant_writeFrozenCopyAlias_rejected :
    (chkListM stM assumeM [] { locals := [] } [] 128 [] (.entry [])
      (.item 0 (.memDeclEmpty [256, 64]) (
       .item 2 (.memAliasCopy ["y0", "y1"]) (
       .last (.memFieldWrite (.lit 256)))))
      [.letVar "y0" (.literal 0), .letVar "y1" (.literal 0), .letVar "v" (.literal 7)]
      [.memoryVarDecl P2 "x" none,
       .memoryVarDecl P2 "y" (some (.var "x")),
       .assign (.index (.var "y") (.word 0)) (.word 7)]).isSome = false := by decide +kernel

/-- **Assign-alias-write mutant**: `y = x` (`memAssignAlias`), then `y[0] = 7` rejected. -/
theorem mutant_writeFrozenAssignAlias_rejected :
    (chkListM stM assumeM [] { locals := [] } [] 128 [] (.entry [])
      (.item 0 (.memDeclEmpty [256, 64]) (
       .item 0 (.memDeclEmpty [256, 64]) (
       .item 0 .memAssignAlias (
       .last (.memFieldWrite (.lit 256))))))
      [.letVar "v" (.literal 7)]
      [.memoryVarDecl P2 "x" none,
       .memoryVarDecl P2 "y" none,
       .assign (.var "y") (.var "x"),
       .assign (.index (.var "y") (.word 0)) (.word 7)]).isSome = false := by decide +kernel

/-- **Nested-struct decl mutant**: nested struct `Ty.tuple [P2, .uint256]` rejected. -/
theorem mutant_nestedStructDecl_rejected :
    (chkStM stM assumeM [] { locals := [] } [] 128 [] (.entry []) (.memDeclEmpty [256, 256]) []
      (.memoryVarDecl (.tuple [P2, .uint256]) "bad" none)).isSome = false := by decide +kernel

/-- **Nested-struct producer mutant**: producer returning nested struct rejected. -/
theorem mutant_nestedStructProd_rejected :
    producerOK tableM 8
      { name := "_badProd", params := [], returns := [⟨"r", .tuple [P2, .uint256], false⟩],
        body := .block [.memoryLocalize (.tuple [P2, .uint256]) "r"] } = false := by decide +kernel

/-- **Nested-struct param mutant**: consumer taking nested struct rejected by `memParamsOK`. -/
theorem mutant_nestedStructParam_rejected :
    memParamsOK
      { name := "_badCons", params := [⟨"p", .tuple [P2, .uint256], false⟩],
        returns := [], body := .skip } = false := by decide +kernel

/-- **Memory-array param mutant**: dynamic array parameter rejected by `memParamsOK`. -/
theorem mutant_arrayParam_rejected :
    memParamsOK
      { name := "_arrCons", params := [⟨"a", .dynamicArray .uint256, false⟩],
        returns := [], body := .skip } = false := by decide +kernel

/-- **Fixed-array / bytes-ref param mutant**: non-struct memory-ref parameter rejected by `memParamsOK`. -/
theorem mutant_bytesParam_rejected :
    memParamsOK
      { name := "_bytesCons", params := [⟨"b", .fixedArray 2 .uint256, false⟩],
        returns := [], body := .skip } = false := by decide +kernel

/-! ## Gated Negative Mutants: L1–L4 & Field Bounds -/

/-- **L4 mutant**: a valid `StW` declaration whose model `letVar "s0" (literal 99)` clobbers a
    live memory-struct field scalar `s0` is rejected by `StM.w`'s L4 check. -/
theorem mutant_l4_modelFieldClobbered_rejected :
    (chkStM stM assumeM [] { locals := [] } [⟨"snap", [⟨some "s0", 256⟩, ⟨some "s1", 64⟩], true⟩]
      128 [] (.entry []) (.w [] 4 (.z (.y (.x (.mutPureX (.declBind (.lit 256)))))))
      [.letVar "s0" (.literal 99)] (.varDecl .uint256 "tmp" (some (.word 99)))).isSome = false := by
  decide +kernel

/-- **L1–L2 frame mutant**: `frameS` rejects writing a field of live memory struct `snap`. -/
theorem mutant_frameWriteMem_rejected :
    frameS tableM ["snap"] [] 4 (.assign (.index (.var "snap") (.word 0)) (.word 99)) = false := by
  decide +kernel

/-- **L3 frame mutant**: `frameS` rejects rebinding a live memory struct local `snap = _r`. -/
theorem mutant_frameRebind_rejected :
    frameS tableM ["snap"] [] 4 (.assign (.var "snap") (.var "_r")) = false := by decide +kernel

/-- **Field index mutant**: out-of-bounds field read `snap[2]` rejected. -/
theorem mutant_wrongFieldIndex_rejected :
    (chkStM stM assumeM [] { locals := [] } [⟨"snap", [⟨some "s0", 256⟩, ⟨some "s1", 64⟩], true⟩]
      128 [] (.entry []) .memFieldRead []
      (.varDecl .uint256 "t" (some (.index (.var "snap") (.word 2))))).isSome = false := by
  decide +kernel

/-- **Field width mutant**: cleaning a 64-bit field with narrower `uintCleanup 16` rejected. -/
theorem mutant_wrongFieldWidth_rejected :
    (chkStM stM assumeM [] { locals := [] } [⟨"snap", [⟨some "s0", 256⟩, ⟨some "s1", 64⟩], true⟩]
      128 [] (.entry []) .memFieldRead []
      (.varDecl .uint256 "t" (some (.castOp .uintCleanup 16 (.index (.var "snap") (.word 1)))))).isSome = false := by
  decide +kernel

end VscExt.ExamplesMemStruct
