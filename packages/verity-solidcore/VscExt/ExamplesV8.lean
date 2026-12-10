-- Generic library content. See README.md, section "v8 layer".
import VscExt.EntryFN
import VscExt.EntryNLogs
import VeritySolidCore.Examples.KeccakOracle
import VeritySolidCore.Direct.Examples.Managed

/-!
# v8 end-to-end examples & adversarial mutants (`VscExt.ExamplesV8`)

Exercises the full v8 extension stack (**R2** two-word internal returns, **R3** signed
`SafeCast.toIntN` / checked signed delta / void 2-`intN` external calls, **S7** wrapped inner body
framing, and headroom-aware `EntryFN` / `EntryN` / `EntryNLogs`):

1. **Unrestricted full v8 pipeline (`v8Pipeline_ok`, `v8Pipeline_direct`)**:
   * `_calc2(uint256 k) returns (uint256 r0, uint256 r1)`: 2-word internal helper reading `slotA`
     and returning `(slotA, k)`;
   * `_snap2(uint256 k) returns (Snap2 memory r)`: memory-struct producer calling `_calc2` via
     `StN.callRet2` inside `StN.memCallProd`;
   * `_toInt104`, `_delta104`, `_notify2`: signed `SafeCast.toInt104` (error `SignedOverflow(uint8,int256)`,
     selector `#guard`-checked against `KeccakOracle`), checked signed delta `_delta104(uint104, uint104) returns (int104)`,
     and void 2-`int104` external call helper `_notify2(address, int104, int104)`;
   * `_apply2(address target, Snap2 memory s)`: consumer calling `_calc2` (`callRet2`), computing
     two signed deltas (`signedDelta 104 104 "SignedOverflow"`), and issuing `_notify2` (`callVoidInt2`);
   * `runPipeline(address target, uint104 k)`: producer → alias → S7 `captureReturn [] (block [...])`
     storage write → consumer; kernel-decided via `chkFnEN` and proved end-to-end with logs via
     `directCertEN_sound_logs` + `errorAgrees_u8_i256`.
2. **Restricted `AccessManaged` memory-struct + v8 entry (`restrictedMemV8_ok`, `restrictedMemV8_direct_logs`)**:
   * Wraps the same memory-struct + `callRet2` + `signedDelta` + `callVoidInt2` + S7 body behind
     an OpenZeppelin 5 `AccessManaged` (`restricted`) modifier slice with `headroom := 256`;
   * Kernel-decided via `chkFnANW` and proved end-to-end with logs via `directCertANW_sound_logs`
     (exercising the restricted memory-struct entry surface directly alongside unrestricted entries).
3. **Storage-pointer 2-word return (`callRet2Ptr_accepted`) & multi-width signed `toIntN` (`signedToIntWidths_accepted`)**:
   * `StN.callRet2` with a `.ptr` storage-pointer argument and explicit `returnValues`;
   * `StN.signedToInt N "SignedOverflow"` across byte-aligned widths `N ∈ [8, 16, 64, 104, 128, 248]`.
4. **Negative mutants (all kernel-decided `= false`)**:
   * `mutant_v8_signextendByte_rejected` (wrong `signextend` byte index),
   * `mutant_v8_signedErrWidth_rejected` (wrong signed error param width `uint16` vs `uint8`),
   * `mutant_v8_signedNoReverts_rejected` (`A.reverts = false` on signed downcast),
   * `mutant_v8_uncheckedSignedSub_rejected` (missing `slt`/`sgt` overflow check in signed delta),
   * `mutant_v8_callRet2DupTarget_rejected` (duplicate 2-word return targets `[t0, t0]`),
   * `mutant_v8_callRet2WrongArity_rejected` (2-word call to 1-word callee),
   * `mutant_v8_extCallInt2CapOverflow_rejected` (`cap + 160 > yulMemoryCallRangeLimit`),
   * `mutant_v8_l4SignedClobber_rejected` (`StN.w` clobbering a live signed local in `I`).
-/

namespace VscExt.ExamplesV8

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open EvmCompiler.Simulation
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct VeritySolidCore.Direct.Bytes VeritySolidCore.Direct.Ext
open VeritySolidCore.Direct.Examples.Managed (amSlot nMS nMD nCheck nAM nAuth nCC)
open VscExt

set_option autoImplicit false

/-! ## Shared generic contract, selectors & internal helpers -/

/-- Flat 2-field value struct `Snap2 = { uint104 a; uint104 b; }`. -/
def Snap2 : Ty := .tuple [.uint256, .uint256]

/-- SolidCore selector of `SignedOverflow(uint8,int256)` (`0x8866e497`, `#guard`-checked). -/
def signedOvfSel : Nat := 2288444567

def signedOvfDecl : ErrorDecl := ⟨"SignedOverflow", signedOvfSel, [.uint256, .int256]⟩

#guard VeritySolidCore.Examples.KeccakOracle.selectorAgrees "SignedOverflow(uint8,int256)" signedOvfSel

/-- OpenZeppelin `AccessManagedUnauthorized(address)` error declaration (`0x068ca9f8`). -/
def unauthDecl : ErrorDecl := ⟨"AccessManagedUnauthorized", 109881816, [.address]⟩

/-- Selector for generic void 2-`int104` external call (`0x12345678`). -/
def notifySel : Nat := 0x12345678

def fieldsN : List Field :=
  [{ name := "slotA", ty := .uint256, slot := some 0 },
   { name := "_raw", ty := .uint256, slot := some 1 }]

def storageDeclsN : List StorageField :=
  [{ name := "slotA", slot := 0, ty? := some .uint256, layout? := some (.scalar .uint256) }]

def errsN : List ErrorDef :=
  [⟨"SignedOverflow", [.uintN 8, .int256]⟩,
   ⟨"AccessManagedUnauthorized", [.address]⟩]

def uninitPtrN : String := "__solidcore_uninitialized_storage_return"
def boxLayN : StorageLayout := .struct [.scalar .uint256]

/-- Storage-pointer getter `_boxA()` at slot 0. -/
def fnBoxA : InternalFunction :=
  { name := "_boxA", params := [], returns := [⟨"$", .uint256, true⟩],
    body := .block [.skip, .block [.storageAliasAssignSlot "$" 0 boxLayN]] }

/-- Storage-pointer getter `_boxB()` at slot 100. -/
def fnBoxB : InternalFunction :=
  { name := "_boxB", params := [], returns := [⟨"$", .uint256, true⟩],
    body := .block [.skip, .block [.storageAliasAssignSlot "$" 100 boxLayN]] }

/-- **R2** 2-word internal helper `_calc2(uint256 k) returns (uint256 r0, uint256 r1)` reading slot 0 via pointer getter. -/
def fnCalc2 : InternalFunction :=
  { name := "_calc2",
    params := [⟨"k", .uint256, false⟩],
    returns := [⟨"r0", .uint256, false⟩, ⟨"r1", .uint256, false⟩],
    body := .block [
      .storageAlias "_ret_a" uninitPtrN,
      .captureReturn ["_ret_a"] (.internalCall ["_ret_a"] "_boxA" []),
      .storageAliasFrom "pa" "_ret_a",
      .assign (.var "r0") (.castOp .uintCast 104 (.index (.var "pa") (.word 0))),
      .assign (.var "r1") (.castOp .uintCleanup 104 (.var "k"))
    ] }

/-- **R2 + MemStruct** producer `_snap2(uint256 k) returns (Snap2 memory r)` calling `_calc2`. -/
def fnSnap2 : InternalFunction :=
  { name := "_snap2",
    params := [⟨"k", .uint256, false⟩],
    returns := [⟨"r", Snap2, false⟩],
    body := .block [
      .memoryLocalize Snap2 "r",
      .varDecl .uint256 "a0" none,
      .varDecl .uint256 "a1" none,
      .captureReturn ["a0", "a1"] (.internalCall ["a0", "a1"] "_calc2" [.var "k"]),
      .assign (.index (.var "r") (.word 0)) (.var "a0"),
      .assign (.index (.var "r") (.word 1)) (.var "a1")
    ] }

/-- **R3a** signed downcast helper `_toInt104(int256 value) returns (int256 downcasted)`. -/
def fnToInt104 : InternalFunction :=
  { name := "_toInt104",
    params := [⟨"value", .int256, false⟩],
    returns := [⟨"downcasted", .int256, false⟩],
    body := signedToIntBody "value" "downcasted" "SignedOverflow" 104 }

/-- **R3b** signed delta helper `_delta104(uint256 n, uint256 o) returns (int256 res)`. -/
def fnDelta104 : InternalFunction :=
  { name := "_delta104",
    params := [⟨"newV", .uint256, false⟩, ⟨"oldV", .uint256, false⟩],
    returns := [⟨"res", .int256, false⟩],
    body := signedDeltaBody "newV" "oldV" "res" "_h" "_a" "_r" "_toInt104" 104 104 }

/-- **R3c** void 2-`int104` external call helper `_notify2(address t, int104 d0, int104 d1)`. -/
def fnNotify2 : InternalFunction :=
  { name := "_notify2",
    params := [⟨"t", .address, false⟩, ⟨"d0", .int256, false⟩, ⟨"d1", .int256, false⟩],
    returns := [],
    body := callVoidInt2Body "t" "d0" "d1" 104 notifySel }

/-- **Full consumer** `_apply2(address target, uint256 k, Snap2 memory s)`:
    hoists both struct fields, calls `_calc2(k)` (R2), computes two checked signed deltas via
    `_delta104` (R3b + R3a), and sends them via `_notify2` (R3c). -/
def fnApply2 : InternalFunction :=
  { name := "_apply2",
    params := [⟨"target", .address, false⟩, ⟨"k", .uint256, false⟩, ⟨"s", Snap2, false⟩],
    returns := [],
    body := .block [
      .memoryLocalize Snap2 "s",
      .varDecl .uint256 "old0" (some (.castOp .uintCleanup 104 (.index (.var "s") (.word 0)))),
      .varDecl .uint256 "old1" (some (.castOp .uintCleanup 104 (.index (.var "s") (.word 1)))),
      .varDecl .uint256 "cur0" none,
      .varDecl .uint256 "cur1" none,
      .captureReturn ["cur0", "cur1"] (.internalCall ["cur0", "cur1"] "_calc2" [.var "k"]),
      .varDecl .int256 "d0" none,
      .captureReturn ["d0"] (.internalCall ["d0"] "_delta104" [.var "cur0", .var "old0"]),
      .varDecl .int256 "d1" none,
      .captureReturn ["d1"] (.internalCall ["d1"] "_delta104" [.var "cur1", .var "old1"]),
      .captureReturn [] (.internalCall [] "_notify2" [.var "target", .var "d0", .var "d1"])
    ] }

/-- **R2 with `.ptr` arg + explicit `returnValues`**: `_readBox2(Box storage p, uint256 k) returns (uint256, uint256)`. -/
def fnReadBox2 : InternalFunction :=
  { name := "_readBox2",
    params := [⟨"p", .uint256, true⟩, ⟨"k", .uint256, false⟩],
    returns := [⟨"_r0", .uint256, false⟩, ⟨"_r1", .uint256, false⟩],
    body := .block [
      .varDecl .uint256 "v0" (some (.index (.var "p") (.word 0))),
      .varDecl .uint256 "v1" (some (.castOp .uintCleanup 104 (.var "k"))),
      .returnValues [.var "v0", .var "v1"]
    ] }

def subTableN : FunctionTable :=
  [fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2]

/-- Reuse the 6 OZ5 `AccessManaged` helper functions directly from `Examples.Managed.ozTable`. -/
def ozFnsN : FunctionTable :=
  let T := VeritySolidCore.Direct.Examples.Managed.ozTable
  [T.modT.fnMS, T.modT.fnMD, T.modT.fnCheck, T.amT.fnAM, T.amT.fnAuth, T.amT.fnCC]

def tableN : FunctionTable := subTableN ++ ozFnsN

def contractN : Contract :=
  { storageFields := storageDeclsN, errorDecls := [signedOvfDecl, unauthDecl] }

def stN : DStatic :=
  { fields := fieldsN, errs := errsN, P := contractN, table := tableN, checked := true,
    sub := some subTableN }

theorem stN_subOK : stN.SubOK := by
  intro sub hsub k fn hk
  cases hsub
  unfold FunctionTable.lookup? at hk
  change (subTableN ++ ozFnsN).find? (fun f => f.name == k) = some fn
  rw [List.find?_append, hk]; rfl

private theorem lookup_name_eq {t : FunctionTable} {k : String} {fn : InternalFunction}
    (h : t.lookup? k = some fn) : fn.name = k :=
  beq_iff_eq.mp (List.find?_some (p := fun (f : InternalFunction) => f.name == k) h)

def ozTableN : OzFullTable tableN amSlot nMS nMD nCheck nAM nAuth nCC :=
  have hMS : VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnMS.name = nMS :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hlMS
  have hMD : VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnMD.name = nMD :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hlMD
  have hCk : VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnCheck.name = nCheck :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hlCheck
  have hAM : VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnAM.name = nAM :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hlAM
  have hAu : VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnAuth.name = nAuth :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hlAuth
  have hCC : VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnCC.name = nCC :=
    lookup_name_eq VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hlCC
  { modT :=
      { fnMS := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnMS
        fnMD := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnMD
        fnCheck := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.fnCheck
        hlMS := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, nMS]
        hpMS := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hpMS
        hretMS := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hretMS
        hbodyMS := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hbodyMS
        hlMD := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, hMD, nMS, nMD]
        hpMD := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hpMD
        hretMD := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hretMD
        hbodyMD := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hbodyMD
        hlCheck := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, hMD, hCk, nMS, nMD, nCheck]
        hpCheck := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hpCheck
        hretCheck := VeritySolidCore.Direct.Examples.Managed.ozTable.modT.hretCheck }
    amT :=
      { fnAM := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnAM
        fnAuth := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnAuth
        fnCC := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.fnCC
        hlAM := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, hMD, hCk, hAM, nMS, nMD, nCheck, nAM]
        hpAM := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hpAM
        hretAM := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hretAM
        hbodyAM := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hbodyAM
        hlAuth := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, hMD, hCk, hAM, hAu, nMS, nMD, nCheck, nAM, nAuth]
        hpAuth := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hpAuth
        hretAuth := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hretAuth
        hbodyAuth := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hbodyAuth
        hlCC := by simp [tableN, subTableN, ozFnsN, FunctionTable.lookup?, fnBoxA, fnBoxB, fnCalc2, fnSnap2, fnToInt104, fnDelta104, fnNotify2, fnApply2, fnReadBox2, hMS, hMD, hCk, hAM, hAu, hCC, nMS, nMD, nCheck, nAM, nAuth, nCC]
        hpCC := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hpCC
        hretCC := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hretCC
        hbodyCC := VeritySolidCore.Direct.Examples.Managed.ozTable.amT.hbodyCC }
    hbodyCheck := VeritySolidCore.Direct.Examples.Managed.ozTable.hbodyCheck
    hamLt := VeritySolidCore.Direct.Examples.Managed.ozTable.hamLt }

def assumeN : DAssume :=
  { errors := [], reverts := true }

theorem rawFieldN : RawField fieldsN "_raw" :=
  ⟨{ name := "_raw", ty := .uint256, slot := some 1 }, 1, rfl, rfl, rfl⟩

theorem unauthCoreN :
    ABI.Contract.findErrorDecl? contractN "AccessManagedUnauthorized" = some unauthDecl := rfl

theorem unauthModelN :
    errsN.filter (·.name == "AccessManagedUnauthorized") = [⟨"AccessManagedUnauthorized", [.address]⟩] := rfl

theorem signedOvf_model :
    errsN.filter (·.name == "SignedOverflow") = [⟨"SignedOverflow", [.uintN 8, .int256]⟩] := rfl

theorem signedOvf_core :
    ABI.Contract.findErrorDecl? contractN "SignedOverflow" = some signedOvfDecl := rfl

theorem signedOvf_sig : "SignedOverflow(uint8,int256)" = "SignedOverflow" ++ "(uint8,int256)" := by
  decide +kernel

theorem signedOvf_agrees {X : DCtx} (hP : X.P = contractN) (herrs : X.errs = errsN)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees X.oracle "SignedOverflow(uint8,int256)" signedOvfSel) :
    ErrorAgreesInt X "SignedOverflow" :=
  errorAgrees_u8_i256 (herrs ▸ signedOvf_model) (hP ▸ signedOvf_core) rfl rfl (signedOvf_sig ▸ hSel)

/-! ## Shared pipeline body (producer + R2 + S7 wrapped write + consumer + R3) -/

/-- Model lowering of `_delta104(mNew, mOld) → mOut` (17 statements). -/
def deltaM (pfx mNew mOld mOut : String) : List Bytes.MStmt :=
  SignedDeltaM.stmts 104 104 "SignedOverflow"
    { resV := pfx ++ "_res", aU := pfx ++ "_a", bU := pfx ++ "_b",
      diffV := pfx ++ "_df", tmpV := pfx ++ "_tm", mNew := mNew, mOld := mOld, mOut := mOut,
      toInt := { dVar := pfx ++ "_d", t1 := pfx ++ "_t1", t2 := pfx ++ "_t2",
                 cVar := pfx ++ "_c", rVar := pfx ++ "_r", inM := pfx ++ "_in",
                 outM := pfx ++ "_io", thRest := [] } }

/-- Model lowering of `_notify2(target, m0, m1)` (21 statements). -/
def notifyM (mTarget m0 m1 : String) : List Bytes.MStmt :=
  ExtCallInt2M.stmts 104 notifySel
    { p1 := "n_p1", q1 := "n_q1", srcV := "n_src", p2 := "n_p2", q2 := "n_q2",
      iv := "n_i", ptrV := "n_ptr", lenV := "n_len", rCode := "n_rc", rOk := "n_ok",
      mTarget := mTarget, m0 := m0, m1 := m1 }

/-- Model statements for the full pipeline body (65 statements). -/
def msPipeline : List Bytes.MStmt :=
  -- _snap2 → _calc2 (3 stmts) + field writes (2 stmts)
  [ .letVar "pa0" (.literal 0),
    .letVar "c0" (.bitAnd (.storageArrayElement "_raw" (.localVar "pa0")) (.literal (2 ^ 104 - 1))),
    .letVar "c1" (.bitAnd (.localVar "k") (.literal (2 ^ 104 - 1))),
    .letVar "s0" (.localVar "c0"),
    .letVar "s1" (.localVar "c1"),
  -- S7 wrapped inner body: write slot 100 = k (2 stmts)
    .letVar "pb" (.literal 100),
    .setStorageArrayElement "_raw" (.localVar "pb") (.localVar "k"),
  -- _apply2 → _calc2 (3 stmts) + 2× signedDelta (17 + 17 stmts) + callVoidInt2 (21 stmts)
    .letVar "pa1" (.literal 0),
    .letVar "nc0" (.bitAnd (.storageArrayElement "_raw" (.localVar "pa1")) (.literal (2 ^ 104 - 1))),
    .letVar "nc1" (.bitAnd (.localVar "k") (.literal (2 ^ 104 - 1))) ] ++
  deltaM "d0" "nc0" "s0" "md0" ++
  deltaM "d1" "nc1" "s1" "md1" ++
  notifyM "target" "md0" "md1"

/-- SolidCore body wrapped in S7 `captureReturn [] (block [...])`. -/
def postPipeline : CStmt :=
  .captureReturn [] (.block [
    .memoryVarDecl Snap2 "_r" none,
    .captureReturn ["_r"] (.internalCall ["_r"] "_snap2" [.var "k"]),
    .memoryVarDecl Snap2 "snap" (some (.var "_r")),
    .captureReturn [] (.block [
      .storageAlias "_ret_b" uninitPtrN,
      .captureReturn ["_ret_b"] (.internalCall ["_ret_b"] "_boxB" []),
      .storageAliasFrom "pb" "_ret_b",
      .assign (.index (.var "pb") (.word 0)) (.castOp .uintCleanup 256 (.var "k"))
    ]),
    .captureReturn [] (.internalCall [] "_apply2" [.var "target", .var "k", .var "snap"])
  ])

/-- Certificate for `_calc2` body: getter `paM` + 2 named-return assignments (`r0`, `r1`). -/
def calc2Cert (paM : String) : StN :=
  .w0 (.z (.y (.x (.mutPureX (.block
    (.getter paM
    (.cons 1 (.assignBind (.castMask (.scalarRead "_raw" 32 (.member0 (.root 0)))))
    (.cons 1 (.assignBind (.mask 104 (.cleanup (.local 1)))) .nil))))))))

/-- Certificate for `_snap2` rest block: `a0`, `a1`, `callRet2` `_calc2`, write fields 0 & 1. -/
def snap2RestCert : LCN :=
  .item 0 (.w [] 4 (.z (.y (.x (.mutPureX .declNone))))) (
  .item 0 (.w [] 4 (.z (.y (.x (.mutPureX .declNone))))) (
  .item 3 (.callRet2 "c0" 104 "c1" 104 [.loc ⟨"k", "k", 104, false⟩] [] 8 (calc2Cert "pa0")) (
  .item 1 (.m0 (.memFieldWrite (.local 1))) (
  .last (.m0 (.memFieldWrite (.local 0)))))))

/-- Certificate for `_apply2` body: localize, 2× `memFieldRead`, `callRet2`, 2× `signedDelta`, `callVoidInt2`. -/
def apply2Cert : StN :=
  .block (
    .item 0 (.m0 .memLocalizeNoop) (
    .item 0 (.m0 .memFieldRead) (
    .item 0 (.m0 .memFieldRead) (
    .item 0 (.w [] 4 (.z (.y (.x (.mutPureX .declNone))))) (
    .item 0 (.w [] 4 (.z (.y (.x (.mutPureX .declNone))))) (
    .item 3 (.callRet2 "nc0" 104 "nc1" 104 [.loc ⟨"k", "k", 104, false⟩] [] 8 (calc2Cert "pa1")) (
    .item 0 .intDeclEmpty (
    .item 17 (.signedDelta 104 104 "SignedOverflow") (
    .item 0 .intDeclEmpty (
    .item 17 (.signedDelta 104 104 "SignedOverflow") (
    .last (.callVoidInt2 104 notifySel))))))))))))

/-- Certificate for `postPipeline`: S7 `captureVoid` over producer + alias + S7 write + consumer. -/
def pipelineBodyCert : StN :=
  let storeB : StW := .z (.y (.x (.mutPureX (.block
    (.getter "pb" (.cons 1 (.storePath 0 (.cleanup (.local 1)) (.member0 (.root 0))) .nil))))))
  .captureVoid (.block (
    .item 0 (.m0 (.memDeclEmpty [104, 104])) (
    .item 5 (.memCallProd [.scalar (.loc ⟨"k", "k", 104, false⟩)] [] 12 0 .nil snap2RestCert) (
    .item 0 (.m0 .memAliasShare) (
    .item 2 (.captureVoid (.w [] 8 storeB)) (
    .last (.memCallCons
      [.scalar (.loc ⟨"target", "target", 160, false⟩), .scalar (.loc ⟨"k", "k", 104, false⟩), .mem "snap"]
      [] 16 apply2Cert)))))))

/-! ## Example 1: Unrestricted full v8 pipeline (`chkFnEN` + `directCertEN_sound_logs`) -/

def cfnPipeline : FunctionDef :=
  { name := "runPipeline", selector? := none,
    params := [⟨"target", .address, false⟩, ⟨"k", .uint256, false⟩],
    returns := [],
    body := postPipeline }

def bodyPipeline : List Bytes.MStmt :=
  prologueOf (some [(0, 160), (1, 104)]) true ++ msPipeline ++ [.stop]

def certPipeline : DFnCertEN :=
  { guards := some [(0, 160), (1, 104)], fmp := true, void := true,
    params := [⟨"target", "target", 160, false⟩, ⟨"k", "k", 104, false⟩],
    assume := assumeN, body := pipelineBodyCert }

/-- **Accepted (kernel)**: unrestricted full v8 pipeline (`R2` + `R3` + `S7` + v7 memory structs). -/
theorem v8Pipeline_ok : chkFnEN stN certPipeline bodyPipeline cfnPipeline = true := by
  decide +kernel

/-- **End to end with logs (`directCertEN_sound_logs`, `hEI` discharged via `errorAgrees_u8_i256`)**. -/
theorem v8Pipeline_direct {gas : Nat} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stN.P.storageFields) (hImmL : ctx.immutableFields = stN.P.immutableFields)
    (hArgs : ArgsBound bindings (certPipeline.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hSeedCode : cs.envWorld? = none → ∀ a < 2 ^ 160,
      SolidCore.Solidity.Shared.Account.codeAt ctx.accountCodes a =
        (world.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val)
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A) (hns : ctx.selfDispatch? = none)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hErr : ctx.errorDecls = stN.P.errorDecls)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "SignedOverflow(uint8,int256)" signedOvfSel) :
    ∃ fr, executeBody oracle stN.fields world bindings bodyPipeline stN.errs ⟨some A, some gas⟩ imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m →
        ResultAgrees stN.P (cfnPipeline.returns.map (·.ty)) oracle stN.evs cs.events fr
          (callAns m ans stN.table ctx cfnPipeline cs (ws.map Value.word)) :=
  directCertEN_sound_logs v8Pipeline_ok hS hWF hEnv hV0 hL hImmL hArgs hCd hwr hSeedCode hCorr hEvA hTxA hns
    hCode256 hCodeA (fun h => absurd h (by decide)) (fun _ h => by cases h) (fun _ => hErr)
    (fun _ h => by cases h) (fun _ h => by cases h) (hSub := stN_subOK) (hEI := fun nm hnm => by
      have : nm = "SignedOverflow" := by simp [certPipeline, pipelineBodyCert, apply2Cert, snap2RestCert, calc2Cert, StN.signedErrors, LCN.signedErrors] at hnm; exact hnm
      subst this; exact signedOvf_agrees rfl rfl hSel)

/-! ## Example 2: Restricted `AccessManaged` memory-struct + v8 entry (`chkFnANW` + `directCertANW_sound_logs`) -/

def cfnRestricted : FunctionDef :=
  { name := "setGuardedPipeline", selector? := none,
    params := [⟨"target", .address, false⟩, ⟨"k", .uint256, false⟩],
    returns := [],
    body := ozModBody [] nMS nMD nCheck postPipeline }

def bodyRestricted : List Bytes.MStmt :=
  prologueOf (some [(0, 160), (1, 104)]) true ++ ozModSlice amSlot "_raw" ++ msPipeline ++ [.stop]

def certRestricted : DFnCertAN :=
  { guards := [(0, 160), (1, 104)],
    slLen := (ozModSlice amSlot "_raw").length,
    headroom := 256,
    nMS := nMS, nMD := nMD, nCheck := nCheck,
    params := [⟨"target", "target", 160, false⟩, ⟨"k", "k", 104, false⟩],
    assume := assumeN, body := pipelineBodyCert }

/-- **Accepted (kernel)**: `restricted` (`AccessManaged`) entry with flat memory struct +
    `R2` + `R3` + `S7` and `headroom := 256`. -/
theorem restrictedMemV8_ok : chkFnANW stN certRestricted bodyRestricted cfnRestricted = true := by
  decide +kernel

theorem restrictedMemV8_slice : certRestricted.toAE.slice bodyRestricted = ozModSlice amSlot "_raw" := rfl

/-- **End to end with logs (`directCertANW_sound_logs`)**: restricted memory-struct +
    R2/R3/S7 entry agrees on status, bytes, storage, and logs with `headroom := 256`. -/
theorem restrictedMemV8_direct_logs {gas : Nat} {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {imm : String → Verity.Core.Uint256}
    {cs : State} {ws : List Nat} {A : Adv} {ans : Answerer} {decl : ErrorDecl}
    (hS : StorageAgrees world cs) (hWF : StorageMap.WF cs.storage)
    (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = stN.P.storageFields) (hImmL : ctx.immutableFields = stN.P.immutableFields)
    (hArgs : ArgsBound bindings (certRestricted.params.map fun l => (l.m, l.bits)) ws)
    (hCd : CalldataWords world ws) (hCdA : CalldataAgrees world ctx)
    (hwr : WorldRel ctx.self world (snapshotWorld ctx cs))
    (hCorr : EnvCorr ctx.self A ans) (hEvA : AdversaryPreservesEvents A)
    (hTxA : AdversaryPreservesTxEnv A)
    (hCode256 : ∀ a, (world.accountWorld a).code.length < 2 ^ 256)
    (hCodeA : ∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256)
    (hedecl : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hefields : decl.fields = [Ty.address])
    (hErrSel : ErrorSelectorAgrees oracle "AccessManagedUnauthorized(address)" 109881816)
    (hmemLim : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hRange : 608 + 96 * ((ctx.calldata.length + 31) / 32) + 256 ≤ yulMemoryCallRangeLimit)
    (hErr : ctx.errorDecls = stN.P.errorDecls)
    (hSelOvf : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "SignedOverflow(uint8,int256)" signedOvfSel) :
    DirectAgreesL oracle stN.fields stN.errs stN.evs bodyRestricted stN.P stN.table cfnRestricted
      world bindings ⟨some A, some gas⟩ imm ctx cs (ws.map Value.word) ans :=
  directCertANW_sound_logs restrictedMemV8_ok ozTableN restrictedMemV8_slice rawFieldN hS hWF hEnv hV0 hL hImmL
    hArgs hCd hCdA hwr hCorr hEvA hTxA hCode256 hCodeA hedecl hefields unauthCoreN unauthModelN hErrSel hmemLim hns
    hRange (fun h => absurd h (by decide)) (fun _ h => by cases h) (fun _ => hErr) (fun _ h => by cases h)
    (hSub := stN_subOK) (hEI := fun nm hnm => by
      have : nm = "SignedOverflow" := by simp [certRestricted, pipelineBodyCert, apply2Cert, snap2RestCert, calc2Cert, StN.signedErrors, LCN.signedErrors] at hnm; exact hnm
      subst this; exact signedOvf_agrees rfl rfl hSelOvf)

/-! ## Example 3: R2 with `.ptr` storage-pointer arg & multi-width `SafeCast.toIntN` -/

/-- **Accepted (kernel)**: `StN.callRet2` with a `.ptr` storage-pointer arg and explicit `returnValues`. -/
theorem callRet2Ptr_accepted :
    let S0 : DScope :=
      { locals := [⟨"k", "k", 104, false⟩],
        envs := [("r0", .lit 0), ("r1", .lit 0)],
        ptrs := [⟨"pb", 0, boxLayN, some "pb"⟩] }
    let bodyCert : StN := .w0 (.z (.y (.x (.mutPure2X (.block
      (.cons 1 (.base (.declBind (.scalarRead "_raw" 32 (.member0 (.root 0)))))
      (.cons 1 (.base (.declBind (.mask 104 (.cleanup (.local 1)))))
      (.cons 0 (.retCalleeMany [.local 1, .local 0]) .nil))))))))
    let ms : List Bytes.MStmt :=
      [.letVar "m0" (.storageArrayElement "_raw" (.localVar "pb")),
       .letVar "m1" (.bitAnd (.localVar "k") (.literal (2 ^ 104 - 1)))]
    let cs : CStmt :=
      .captureReturn ["r0", "r1"] (.internalCall ["r0", "r1"] "_readBox2" [.var "pb", .var "k"])
    (chkStN stN assumeN [] S0 [] [] 128 [] (.entry [])
      (.callRet2 "m0" 256 "m1" 104 [.ptr ⟨"pb", 0, boxLayN, some "pb"⟩, .loc ⟨"k", "k", 104, false⟩] [] 8 bodyCert)
      ms cs).isSome = true := by decide +kernel

/-- Helper building a standalone `SafeCast.toIntN` test for arbitrary byte-aligned width `N`. -/
def toIntCheck (N : Nat) (bIdx : Nat) : Bool :=
  let fnN : InternalFunction :=
    { name := "_toIntN", params := [⟨"value", .int256, false⟩], returns := [⟨"downcasted", .int256, false⟩],
      body := signedToIntBody "value" "downcasted" "SignedOverflow" N }
  let st' : DStatic := { stN with table := [fnN], sub := none }
  let ms : List Bytes.MStmt :=
    [.letVar "d" (.literal 0),
     .letVar "t1" (.signextend (.literal bIdx) (.localVar "x")),
     .letVar "t2" (.localVar "t1"),
     .assignVar "d" (.localVar "t2"),
     .letVar "c" (.logicalNot (.eq (.signextend (.literal bIdx) (.localVar "d")) (.localVar "x"))),
     .letVar "r" (.literal 0),
     .ite (.localVar "c") [.requireError (.literal 0) "SignedOverflow" [.literal N, .localVar "x"]] [.assignVar "r" (.localVar "d")],
     .letVar "y" (.localVar "r")]
  let cs : CStmt := .captureReturn ["out"] (.internalCall ["out"] "_toIntN" [.var "vx"])
  (chkStN st' assumeN [] {} [] [⟨some "x", "vx", 256⟩, ⟨none, "out", 256⟩] 128 [] (.entry [])
    (.signedToInt N "SignedOverflow") ms cs).isSome

/-- **Accepted (kernel)**: standalone `SafeCast.toIntN` accepted across widths `[8, 16, 64, 104, 128, 248]`. -/
theorem signedToIntWidths_accepted :
    ([8, 16, 64, 104, 128, 248].all fun N => toIntCheck N (N / 8 - 1)) = true := by
  decide +kernel

/-! ## Gated Negative Mutants (all kernel-decided `= false`) -/

/-- **Mutant 1 (wrong `signextend` byte index)**: `int104` requires byte index `12`, not `11` or `13`. -/
theorem mutant_v8_signextendByte_rejected :
    (toIntCheck 104 11 || toIntCheck 104 13) = false := by decide +kernel

/-- **Mutant 2 (wrong signed error width)**: declaring `SignedOverflow(uint16, int256)` instead of
    `(uint8, int256)` is rejected by `chkStN`. -/
theorem mutant_v8_signedErrWidth_rejected :
    let stBad : DStatic := { stN with errs := [⟨"SignedOverflow", [.uint16, .int256]⟩] }
    let ms := SignedToIntM.stmts 104 "SignedOverflow"
      ⟨"d", "t1", "t2", "c", "r", "x", "y", []⟩
    let cs : CStmt := .captureReturn ["out"] (.internalCall ["out"] "_toInt104" [.var "vx"])
    (chkStN stBad assumeN [] {} [] [⟨some "x", "vx", 256⟩, ⟨none, "out", 256⟩] 128 [] (.entry [])
      (.signedToInt 104 "SignedOverflow") ms cs).isSome = false := by decide +kernel

/-- **Mutant 3 (`A.reverts = false`)**: signed downcast requires `A.reverts = true`. -/
theorem mutant_v8_signedNoReverts_rejected :
    let ms := SignedToIntM.stmts 104 "SignedOverflow"
      ⟨"d", "t1", "t2", "c", "r", "x", "y", []⟩
    let cs : CStmt := .captureReturn ["out"] (.internalCall ["out"] "_toInt104" [.var "vx"])
    (chkStN stN { assumeN with reverts := false } [] {} [] [⟨some "x", "vx", 256⟩, ⟨none, "out", 256⟩] 128 [] (.entry [])
      (.signedToInt 104 "SignedOverflow") ms cs).isSome = false := by decide +kernel

/-- **Mutant 4 (unchecked signed sub)**: dropping the `slt`/`sgt` overflow check in `_delta104` is rejected. -/
theorem mutant_v8_uncheckedSignedSub_rejected :
    let msBad : List Bytes.MStmt :=
      [.letVar "res" (.literal 0),
       .letVar "a" (.bitAnd (.localVar "mn") (.literal (2 ^ 104 - 1))),
       .letVar "b" (.bitAnd (.localVar "mo") (.literal (2 ^ 104 - 1))),
       .letVar "df" (.sub (.localVar "a") (.localVar "b")),
       .letVar "tm" (.localVar "df"),
       .letVar "in" (.localVar "tm")] ++
      SignedToIntM.stmts 104 "SignedOverflow" ⟨"d", "t1", "t2", "c", "r", "in", "io", []⟩ ++
      [.assignVar "res" (.localVar "io"), .letVar "out" (.localVar "res")]
    let cs : CStmt := .captureReturn ["out"] (.internalCall ["out"] "_delta104" [.var "cn", .var "co"])
    let S0 : DScope := { locals := [⟨"mn", "cn", 104, false⟩, ⟨"mo", "co", 104, false⟩] }
    (chkStN stN assumeN [] S0 [] [⟨none, "out", 256⟩] 128 [] (.entry [])
      (.signedDelta 104 104 "SignedOverflow") msBad cs).isSome = false := by decide +kernel

/-- **Mutant 5 (`callRet2` duplicate target)**: capturing 2 returns into `[t0, t0]` is rejected. -/
theorem mutant_v8_callRet2DupTarget_rejected :
    let S0 : DScope := { locals := [⟨"k", "k", 104, false⟩], envs := [("t0", .lit 0)] }
    let ms : List Bytes.MStmt :=
      [.letVar "pa0" (.literal 0),
       .letVar "c0" (.bitAnd (.storageArrayElement "_raw" (.localVar "pa0")) (.literal (2 ^ 104 - 1))),
       .letVar "c1" (.bitAnd (.localVar "k") (.literal (2 ^ 104 - 1)))]
    let cs : CStmt := .captureReturn ["t0", "t0"] (.internalCall ["t0", "t0"] "_calc2" [.var "k"])
    (chkStN stN assumeN [] S0 [] [] 128 [] (.entry [])
      (.callRet2 "c0" 104 "c1" 104 [.loc ⟨"k", "k", 104, false⟩] [] 8 (calc2Cert "pa0"))
      ms cs).isSome = false := by decide +kernel

/-- **Mutant 6 (`callRet2` wrong arity)**: targeting a 1-return callee with `callRet2` is rejected. -/
theorem mutant_v8_callRet2WrongArity_rejected :
    let fnOne : InternalFunction :=
      { name := "_one", params := [⟨"k", .uint256, false⟩], returns := [⟨"r0", .uint256, false⟩],
        body := .assign (.var "r0") (.var "k") }
    let st' : DStatic := { stN with table := [fnOne], sub := none }
    let S0 : DScope := { locals := [⟨"k", "k", 104, false⟩], envs := [("t0", .lit 0), ("t1", .lit 0)] }
    let cs : CStmt := .captureReturn ["t0", "t1"] (.internalCall ["t0", "t1"] "_one" [.var "k"])
    (chkStN st' assumeN [] S0 [] [] 128 [] (.entry [])
      (.callRet2 "c0" 104 "c1" 104 [.loc ⟨"k", "k", 104, false⟩] [] 8 (.w0 (.z (.y (.x (.base .skip))))))
      [] cs).isSome = false := by decide +kernel

/-- **Mutant 7 (`callVoidInt2` cap overflow)**: `cap + 160 > yulMemoryCallRangeLimit` is rejected. -/
theorem mutant_v8_extCallInt2CapOverflow_rejected :
    let S0 : DScope := { locals := [⟨"target", "target", 160, false⟩] }
    let I0 : List IntLink := [⟨some "md0", "d0", 104⟩, ⟨some "md1", "d1", 104⟩]
    let ms := notifyM "target" "md0" "md1"
    let cs : CStmt := .captureReturn [] (.internalCall [] "_notify2" [.var "target", .var "d0", .var "d1"])
    (chkStN stN assumeN [] S0 [] I0 (yulMemoryCallRangeLimit - 128) [] (.entry [])
      (.callVoidInt2 104 notifySel) ms cs).isSome = false := by decide +kernel

/-- **Mutant 8 (L4 signed local clobber)**: `StN.w` writing a model variable live in `I` is rejected. -/
theorem mutant_v8_l4SignedClobber_rejected :
    let I0 : List IntLink := [⟨some "md0", "d0", 104⟩]
    (chkStN stN assumeN [] {} [] I0 128 [] (.entry [])
      (.w [] 4 (.z (.y (.x (.mutPureX (.declBind (.lit 256)))))))
      [.letVar "md0" (.literal 42)]
      (.varDecl .uint256 "tmp" (some (.word 42)))).isSome = false := by decide +kernel

end VscExt.ExamplesV8
