import VeritySolidCore.Direct.Bytes.ExecuteBodyEntry
import VeritySolidCore.Direct.Bytes.PackedSlotSteps
import VeritySolidCore.Direct.Bytes.AccessManagedModel
import VeritySolidCore.Direct.Bytes.AccessManagedModelCalls
import VeritySolidCore.Direct.Bytes.AccessManagedDelayedModel
import VeritySolidCore.Direct.Bytes.AccessManagedDelayedPayload
import VeritySolidCore.Direct.Bytes.AccessManagedCoreBranches

/-!
# Generic model-side execution of OpenZeppelin 5 `restricted` (`ModSliceModel`)

Defines the canonical 60-statement model modifier slice `ozModSlice amSlot rawField` emitted by
Verity's Solidity importer for OpenZeppelin 5 `AccessManaged.restricted` (immediately after the
entry prologue `mstore(64, 128)` + scalar parameter guards), and proves its execution across all
6 branches, preserving every binding outside `ozModTempNames`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
  (execStmtList_append_continue execStmtList_cons execStmtList_nil)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
  (lookupValue_bindValue_other lookupValue_bindValue_same)

/-! ## Modifier temp names and preservation helpers -/

/-- All temporary local binding names written by `ozModSlice`. -/
def ozModTempNames : List String :=
  ["_verity_slice_tmp_0", "_verity_slice_tmp_1", "_verity_slice_tmp_2", "_verity_slice_tmp_3",
   "_verity_slice_tmp_4", "_verity_slice_tmp_5", "_verity_slice_tmp_6", "_verity_slice_tmp_7",
   "_verity_slice_tmp_8", "_verity_slice_tmp_9", "_verity_slice_tmp_10", "_verity_slice_tmp_11",
   "_verity_slice_tmp_12", "_verity_slice_tmp_13", "_verity_slice_tmp_14", "_verity_slice_tmp_15",
   "_verity_slice_tmp_16", "_verity_slice_tmp_17", "_verity_slice_tmp_18", "_verity_slice_tmp_19",
   "_verity_slice_tmp_20", "_verity_slice_tmp_21", "_verity_slice_tmp_22", "_verity_slice_tmp_23",
   "_verity_slice_tmp_24", "_verity_slice_tmp_25", "_verity_slice_tmp_26", "_verity_slice_tmp_27",
   "_verity_slice_tmp_28", "_verity_slice_tmp_29", "_verity_slice_tmp_30", "_verity_slice_tmp_31",
   "_verity_slice_tmp_32", "_verity_slice_tmp_33", "_verity_slice_tmp_34", "_verity_slice_tmp_35",
   "_verity_slice_tmp_36", "_verity_slice_tmp_37", "_verity_slice_tmp_38", "_verity_slice_tmp_39",
   "_verity_slice_tmp_40", "_verity_slice_tmp_41", "_verity_slice_tmp_42", "_verity_slice_tmp_43",
   "_verity_slice_tmp_44", "_verity_slice_tmp_45", "_verity_slice_tmp_46", "_verity_slice_tmp_47",
   "_verity_slice_tmp_48", "_verity_slice_tmp_49", "_verity_slice_tmp_50", "_verity_slice_tmp_51",
   "_verity_slice_tmp_52", "_verity_slice_tmp_53", "_verity_slice_tmp_54", "_verity_slice_tmp_55",
   "_verity_slice_tmp_56", "_verity_slice_tmp_57",
   "data", "data_1", "raw_slot", "raw_slot_1", "raw_slot_2",
   "immediate", "delay", "immediate_1", "delay_1"]

/-- Whether `s` is one of `ozModSlice`'s internal temporary bindings. -/
def isOzModTemp (s : String) : Bool := ozModTempNames.contains s

theorem ne_of_not_ozModTemp {x t : String} (hx : isOzModTemp x = false)
    (ht : isOzModTemp t = true := by decide) : x ≠ t := by
  intro h; rw [h, ht] at hx; cases hx

theorem not_mem_of_not_ozModTemp {x : String} {ts : List String}
    (hx : isOzModTemp x = false) (hts : ts.all isOzModTemp = true := by decide) :
    x ∉ ts := by
  intro hmem
  have ht := List.all_eq_true.mp hts x hmem
  rw [ht] at hx; cases hx

theorem wordToBytesBE_len (n w : Nat) : (wordToBytesBE n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ k ih => simp [wordToBytesBE, ih]

theorem w32_len (x : Nat) : (w32 x).length = 32 := wordToBytesBE_len 32 x

theorem getElem_congr {α : Type _} {l1 l2 : List α} {i1 i2 : Nat}
    {h1 : i1 < l1.length} {h2 : i2 < l2.length} (hl : l1 = l2) (hi : i1 = i2) :
    l1[i1] = l2[i2] := by
  subst hl; subst hi; rfl

/-! ## Canonical 60-statement `ozModSlice` AST -/

def ozModCdCopy : List MStmt :=
  allocBlock "_verity_slice_tmp_0" "_verity_slice_tmp_1"
    (.mul (.literal 32) (.div (.add .calldatasize (.literal 31)) (.literal 32))) ++
  [.forEach "_verity_slice_tmp_2" (.div (.add .calldatasize (.literal 31)) (.literal 32))
    (cdCopyBody "_verity_slice_tmp_2" "_verity_slice_tmp_0")]

def ozModAuthRead (amSlot : Nat) (rawField : String := "_verity_raw_storage") : List MStmt :=
  [ .letVar "data" (.localVar "_verity_slice_tmp_0"),
    .letVar "_verity_slice_tmp_3" .calldatasize,
    .letVar "raw_slot" (.literal amSlot),
    .letVar "raw_slot_1" (.literal amSlot),
    .letVar "_verity_slice_tmp_4"
      (.bitAnd (.storageArrayElement rawField (.localVar "raw_slot_1")) (.literal addrMask)),
    .letVar "_verity_slice_tmp_11" (.localVar "_verity_slice_tmp_4") ]

def ozModSelStmts : List MStmt :=
  amSelectorStmts "data" "_verity_slice_tmp_3"
    "_verity_slice_tmp_5" "_verity_slice_tmp_6" "_verity_slice_tmp_7"
    "_verity_slice_tmp_8" "_verity_slice_tmp_9" "_verity_slice_tmp_10" "_verity_slice_tmp_12"

def ozModCanCallPayload : List MStmt :=
  [ .letVar "immediate" (.literal 0), .letVar "delay" (.literal 0) ] ++
  amCanCallPayloadStmts "_verity_slice_tmp_12"
    "_verity_slice_tmp_13" "_verity_slice_tmp_14" "_verity_slice_tmp_15"
    "_verity_slice_tmp_16" "_verity_slice_tmp_17" "_verity_slice_tmp_18"
    "_verity_slice_tmp_19" "_verity_slice_tmp_20" "_verity_slice_tmp_21"
    "_verity_slice_tmp_22" "_verity_slice_tmp_23" "_verity_slice_tmp_24"
    "_verity_slice_tmp_25" "_verity_slice_tmp_26" "_verity_slice_tmp_27"
    "data_1" "_verity_slice_tmp_28"

def ozModCanCallStatic : List MStmt :=
  amCanCallStaticCallStmts "_verity_slice_tmp_11" "data_1" "_verity_slice_tmp_28"
    "_verity_slice_tmp_29" "immediate" "delay" "immediate_1" "delay_1"

def ozModDelSet1 (rawField : String := "_verity_raw_storage") : List MStmt :=
  [ .letVar "_verity_slice_tmp_32" (.literal 1),
    .letVar "_verity_slice_tmp_33" (.storageArrayElement rawField (.localVar "raw_slot")),
    .setStorageArrayElement rawField (.localVar "raw_slot")
      (.bitOr (.bitAnd (.localVar "_verity_slice_tmp_33")
          (.literal 115792089237316195423570984636004990333889740523700931696805413995650331181055))
        (.shl (.literal 160) (.logicalNot (.logicalNot (.localVar "_verity_slice_tmp_32"))))) ]

def ozModDelAuthRead (amSlot : Nat) (rawField : String := "_verity_raw_storage") : List MStmt :=
  [ .letVar "raw_slot_2" (.literal amSlot),
    .letVar "_verity_slice_tmp_34"
      (.bitAnd (.storageArrayElement rawField (.localVar "raw_slot_2")) (.literal addrMask)),
    .letVar "_verity_slice_tmp_35" (.localVar "_verity_slice_tmp_34") ]

def ozModDelPayload1 : List MStmt :=
  allocBlock "_verity_slice_tmp_36" "_verity_slice_tmp_37" (.literal 64) ++
  [.mstore (.add (.localVar "_verity_slice_tmp_36") (.literal 0)) (.bitAnd .caller (.literal addrMask))]

def ozModDelPayload2 : List MStmt :=
  allocBlock "_verity_slice_tmp_38" "_verity_slice_tmp_39" (.literal 32) ++
  [.mstore (.add (.localVar "_verity_slice_tmp_36") (.literal 32))
     (.sub (.localVar "_verity_slice_tmp_38") (.localVar "_verity_slice_tmp_36")),
   .mstore (.localVar "_verity_slice_tmp_38") (.localVar "_verity_slice_tmp_3")]

def ozModDelPayloadBody : List MStmt :=
  allocBlock "_verity_slice_tmp_40" "_verity_slice_tmp_41"
    (.mul (.div (.add (.localVar "_verity_slice_tmp_3") (.literal 31)) (.literal 32)) (.literal 32)) ++
  [.forEach "_verity_slice_tmp_42"
     (.div (.add (.localVar "_verity_slice_tmp_3") (.literal 31)) (.literal 32))
     (zeroFillBody "_verity_slice_tmp_42" "_verity_slice_tmp_40"),
   .forEach "_verity_slice_tmp_43" (.localVar "_verity_slice_tmp_3")
     (cpBody "_verity_slice_tmp_43" "_verity_slice_tmp_44" "_verity_slice_tmp_45"
       "data" "_verity_slice_tmp_40" (.literal 0))]

def ozModDelPayloadWrap : List MStmt :=
  [.letVar "_verity_slice_tmp_46"
     (.sub (.mload (.literal 64)) (.localVar "_verity_slice_tmp_36")),
   .letVar "_verity_slice_tmp_47" (.localVar "_verity_slice_tmp_36")] ++
  allocBlock "_verity_slice_tmp_48" "_verity_slice_tmp_49"
    (.add (.literal 32) (.mul (.div (.add (.localVar "_verity_slice_tmp_46") (.literal 31)) (.literal 32)) (.literal 32))) ++
  [.mstore (.localVar "_verity_slice_tmp_48") (.literal consumeSel),
   .forEach "_verity_slice_tmp_50"
     (.div (.add (.localVar "_verity_slice_tmp_46") (.literal 31)) (.literal 32))
     (wordCopyAdd32Body "_verity_slice_tmp_50" "_verity_slice_tmp_47" "_verity_slice_tmp_48"),
   .letVar "_verity_slice_tmp_51" (.add (.localVar "_verity_slice_tmp_48") (.literal 28)),
   .letVar "_verity_slice_tmp_52" (.add (.localVar "_verity_slice_tmp_46") (.literal 4))]

def ozModDelCallStmts : List MStmt :=
  [.ecm (Compiler.ECM.SolidityExtCodeSize.module "_verity_slice_tmp_53")
     [.localVar "_verity_slice_tmp_35"],
   .ite (.eq (.localVar "_verity_slice_tmp_53") (.literal 0)) [.revertEmpty] [],
   .ecm (Compiler.ECM.YulMemoryCall.module false "_verity_slice_tmp_54")
     [.localVar "_verity_slice_tmp_35", .localVar "_verity_slice_tmp_51",
      .localVar "_verity_slice_tmp_52", .literal 0, .literal 0],
   .ite (.eq (.localVar "_verity_slice_tmp_54") (.literal 0)) [.revertReturndata] []]

def ozModDelClear0 (rawField : String := "_verity_raw_storage") : List MStmt :=
  [ .letVar "_verity_slice_tmp_55" (.literal 0),
    .letVar "_verity_slice_tmp_56" (.storageArrayElement rawField (.localVar "raw_slot")),
    .setStorageArrayElement rawField (.localVar "raw_slot")
      (.bitOr (.bitAnd (.localVar "_verity_slice_tmp_56")
          (.literal 115792089237316195423570984636004990333889740523700931696805413995650331181055))
        (.shl (.literal 160) (.logicalNot (.logicalNot (.localVar "_verity_slice_tmp_55"))))) ]

def ozModDelayedStmts (amSlot : Nat) (rawField : String := "_verity_raw_storage") : List MStmt :=
  ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++
    ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap ++
    ozModDelCallStmts ++ ozModDelClear0 rawField

def ozModUnauthStmts : List MStmt :=
  [ .letVar "_verity_slice_tmp_57" (.bitAnd .caller (.literal addrMask)),
    .requireError (.literal 0) "AccessManagedUnauthorized" [.localVar "_verity_slice_tmp_57"] ]

def ozModBranchStmts (amSlot : Nat) (rawField : String := "_verity_raw_storage") : List MStmt :=
  [ .letVar "_verity_slice_tmp_30" (.logicalNot (.localVar "immediate_1")),
    .ite (.localVar "_verity_slice_tmp_30")
      [ .letVar "_verity_slice_tmp_31"
          (.gt (.bitAnd (.localVar "delay_1") (.literal 4294967295)) (.literal 0)),
        .ite (.localVar "_verity_slice_tmp_31") (ozModDelayedStmts amSlot rawField) ozModUnauthStmts ]
      [] ]

/-- The canonical 60-statement model modifier slice for OpenZeppelin 5 `AccessManaged.restricted`. -/
def ozModSlice (amSlot : Nat) (rawField : String := "_verity_raw_storage") : List MStmt :=
  ozModCdCopy ++ ozModAuthRead amSlot rawField ++ ozModSelStmts ++
    ozModCanCallPayload ++ ozModCanCallStatic ++ ozModBranchStmts amSlot rawField

/-! ## Step 1: `ozModCdCopy` (6 statements) -/

private theorem ozModel_cdCopy_cnt {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) (hsize : ctx.calldata.length = st.world.calldataSize.val)
    (hsmall : st.world.calldataSize.val < 2 ^ 32) :
    evalExpr oracle fields st (.div (.add .calldatasize (.literal 31)) (.literal 32)) =
      some ((ctx.calldata.length + 31) / 32) := by
  have hadd := eval_add (eval_calldatasize (oracle := oracle) (fields := fields) st) (lit_small (n := 31) (by norm_num))
  rw [u_add (by omega)] at hadd
  rw [eval_div hadd (lit_small (n := 32) (by norm_num)), u_div (by omega) (by decide) (by decide), ← hsize]

theorem ozModel_cdCopy {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory 128) (hcd : CalldataAgrees st.world ctx)
    (hsel : st.selector = st.world.selector) :
    let nw := (ctx.calldata.length + 31) / 32
    ∃ m' bs,
      let st' : DenoteState := { st with bindings := bs, world := st.world.installPhysicalMemory m' }
      execStmtList oracle fields st ozModCdCopy = .continue st' ∧
      Compiler.CompilationModel.PhysicalMemory.Coherent st'.world ∧
      BytesObs m' 128 ctx.calldata ∧ MemAllocInv m' (128 + 32 * nw) ∧
      lookupValue bs "_verity_slice_tmp_0" = 128 ∧
      (∀ x, isOzModTemp x = false → lookupValue bs x = lookupValue st.bindings x) := by
  intro nw; have hsmall := hcd.small; have hsize := hcd.size
  have hsz : evalExpr oracle fields { st with bindings := bindValue st.bindings "_verity_slice_tmp_0" 128 }
      (.mul (.literal 32) (.div (.add .calldatasize (.literal 31)) (.literal 32))) = some (32 * nw) := by
    rw [eval_mul (lit_small (n := 32) (by norm_num))
      (ozModel_cdCopy_cnt { st with bindings := bindValue st.bindings "_verity_slice_tmp_0" 128 } ctx hsize hsmall),
      u_mul (by omega) (by decide) (by omega)]
  obtain ⟨hal, hcoh3, hinv3, _⟩ := exec_allocBlock (p := "_verity_slice_tmp_0") (q := "_verity_slice_tmp_1")
    hcoh hinv (by decide) hsz (by omega)
  set m3 := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (128 + 32 * nw)))
  set bs3 := bindValue (bindValue st.bindings "_verity_slice_tmp_0" 128) "_verity_slice_tmp_1" (128 + 32 * nw)
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m3, bindings := bs3 }
  have hpv : lookupValue st3.bindings "_verity_slice_tmp_0" = 128 := by
    simp only [st3, bs3]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_same]
  have hcnt := ozModel_cdCopy_cnt (oracle := oracle) (fields := fields) st3 ctx
    (by simpa [st3, Verity.ContractState.installPhysicalMemory] using hsize) hsmall
  obtain ⟨bs, hl, hkeep⟩ := cdCopyLoop_exec (oracle := oracle) (fields := fields) (N := nw)
    st3.world st3.bindings hpv (by decide) (by omega) nw 0
    { st3 with bindings := bindValue st3.bindings "_verity_slice_tmp_2" (wordNormalize 0) }
    (by omega) hsel (by show st3.world = _; simp only [cdCopyMem]; exact (install_self _ hcoh3).symm)
    (fun y hy => lookupValue_bindValue_other _ _ hy)
  set m' := cdCopyMem m3 st.world.selector st.world.calldata 128 nw
  have hx : execStmt oracle fields st3 (.forEach "_verity_slice_tmp_2"
      (.div (.add .calldatasize (.literal 31)) (.literal 32)) (cdCopyBody "_verity_slice_tmp_2" "_verity_slice_tmp_0")) =
      .continue { st with bindings := bs, world := st.world.installPhysicalMemory m' } := by
    unfold execStmt; rw [hcnt]; simp only [Nat.zero_add] at hl; simpa [st3, m', Verity.ContractState.installPhysicalMemory] using hl
  refine ⟨m', bs, by unfold ozModCdCopy; rw [execStmtList_append_continue _ hal, execStmtList_cons, hx]; rfl, coherent_install _ _,
    fun k hk => by rw [cdCopyMem_readByte, if_pos (by omega), show 128 + k - 128 = k by omega, hcd.bytes k hk],
    memAllocInv_congr (fun x h1 h2 => Fin.ext (by change (m'.readByte x).val = (m3.readByte x).val; rw [cdCopyMem_readByte, if_neg (by omega)])) hinv3,
    by rw [hkeep "_verity_slice_tmp_0" (by decide), hpv], fun x hx => by
      rw [hkeep x (ne_of_not_ozModTemp hx)]; simp only [st3, bs3]
      rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx), lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx)]⟩

/-! ## Step 2: `ozModAuthRead` and Branch 1 (`ozModel_short`) -/

theorem ozModel_authRead {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {amSlot : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256)
    (hraw : RawField fields rawField) (hp0 : lookupValue st.bindings "_verity_slice_tmp_0" = 128) :
    let auth := laneOf (st.world.storageWords (.slot amSlot)).val 0 20
    ∃ bs, execStmtList oracle fields st (ozModAuthRead amSlot rawField) =
        .continue { st with bindings := bs } ∧
      lookupValue bs "data" = 128 ∧ lookupValue bs "_verity_slice_tmp_3" = st.world.calldataSize.val ∧
      lookupValue bs "raw_slot" = amSlot ∧ lookupValue bs "_verity_slice_tmp_11" = auth ∧
      (∀ x, isOzModTemp x = false → lookupValue bs x = lookupValue st.bindings x) := by
  intro auth
  set b1 := bindValue st.bindings "data" 128
  set b2 := bindValue b1 "_verity_slice_tmp_3" st.world.calldataSize.val
  set b3 := bindValue b2 "raw_slot" amSlot
  set b4 := bindValue b3 "raw_slot_1" amSlot
  set b5 := bindValue b4 "_verity_slice_tmp_4" auth
  set b6 := bindValue b5 "_verity_slice_tmp_11" auth
  have h1 : execStmt oracle fields st (.letVar "data" (.localVar "_verity_slice_tmp_0")) = .continue { st with bindings := b1 } :=
    exec_letVar (by rw [eval_localVar, hp0])
  have h2 : execStmt oracle fields { st with bindings := b1 } (.letVar "_verity_slice_tmp_3" .calldatasize) = .continue { st with bindings := b2 } :=
    exec_letVar (eval_calldatasize _)
  have h3 : execStmt oracle fields { st with bindings := b2 } (.letVar "raw_slot" (.literal amSlot)) = .continue { st with bindings := b3 } :=
    exec_letVar (lit_small hamLt)
  have h4 : execStmt oracle fields { st with bindings := b3 } (.letVar "raw_slot_1" (.literal amSlot)) = .continue { st with bindings := b4 } :=
    exec_letVar (lit_small hamLt)
  have h5 : execStmt oracle fields { st with bindings := b4 }
      (.letVar "_verity_slice_tmp_4" (.bitAnd (.storageArrayElement rawField (.localVar "raw_slot_1")) (.literal addrMask))) =
      .continue { st with bindings := b5 } := exec_amAuthorityRead hraw hamLt (lookupValue_bindValue_same _ _ _)
  have h6 : execStmt oracle fields { st with bindings := b5 } (.letVar "_verity_slice_tmp_11" (.localVar "_verity_slice_tmp_4")) = .continue { st with bindings := b6 } :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_same])
  refine ⟨b6, ?_, ?_, ?_, ?_, lookupValue_bindValue_same _ _ _, fun x hx => by
      simp only [b6, b5, b4, b3, b2, b1]; repeat rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx)]⟩
  · unfold ozModAuthRead
    rw [execStmtList_cons, h1]; dsimp only; rw [execStmtList_cons, h2]; dsimp only
    rw [execStmtList_cons, h3]; dsimp only; rw [execStmtList_cons, h4]; dsimp only
    rw [execStmtList_cons, h5]; dsimp only; rw [execStmtList_cons, h6]; rfl
  · simp only [b6, b5, b4, b3, b2, b1]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)])
    exact lookupValue_bindValue_same _ _ _
  · simp only [b6, b5, b4, b3, b2]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)])
    exact lookupValue_bindValue_same _ _ _
  · simp only [b6, b5, b4, b3]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)])
    exact lookupValue_bindValue_same _ _ _

/-- **Branch 1 (`ozModel_short`)**: when `ctx.calldata.length < 4`, `ozModSlice` reverts with `[]`. -/
theorem ozModel_short {oracle : DenoteOracle} {fields : List Field} (st : DenoteState) (ctx : Context)
    {amSlot : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory 128) (hcd : CalldataAgrees st.world ctx)
    (hsel : st.selector = st.world.selector) (hshort : ctx.calldata.length < 4) :
    execStmtList oracle fields st (ozModSlice amSlot rawField) = .revertWithData [] := by
  obtain ⟨m', bs0, hpre, _, _, _, hp0, _⟩ := ozModel_cdCopy (oracle := oracle) (fields := fields) st ctx hcoh hinv hcd hsel
  set st0 : DenoteState := { st with bindings := bs0, world := st.world.installPhysicalMemory m' }
  obtain ⟨bs1, hauth, _, hlen, _, _, _⟩ := ozModel_authRead (oracle := oracle) (fields := fields) st0 hamLt hraw hp0
  have hlen' : lookupValue bs1 "_verity_slice_tmp_3" = ctx.calldata.length := by
    rw [hlen]; simpa [st0, Verity.ContractState.installPhysicalMemory] using hcd.size.symm
  have hselRev := exec_amSelector_short (oracle := oracle) (fields := fields)
    (st := { st0 with bindings := bs1 }) (dataVar := "data") (lenVar := "_verity_slice_tmp_3")
    (v5 := "_verity_slice_tmp_5") (v6 := "_verity_slice_tmp_6") (v7 := "_verity_slice_tmp_7")
    (v8 := "_verity_slice_tmp_8") (v9 := "_verity_slice_tmp_9") (v10 := "_verity_slice_tmp_10")
    (outVar := "_verity_slice_tmp_12") hlen' hshort (by decide) (by decide) (by decide)
  unfold ozModSlice ozModSelStmts
  simp only [List.append_assoc]
  rw [execStmtList_append_continue _ hpre, execStmtList_append_continue _ hauth]
  exact execStmtList_append_revert hselRev

/-! ## Step 3: `ozModCanCallPayload` (split into 2 lemmas ≤ 50 lines each) -/

private def ozModCanCallPayload1 : List MStmt :=
  [Compiler.CompilationModel.Stmt.letVar "immediate" (.literal 0), .letVar "delay" (.literal 0)] ++
  ((allocBlock "_verity_slice_tmp_13" "_verity_slice_tmp_14" (.literal 32) ++
    [.mstore (.add (.localVar "_verity_slice_tmp_13") (.literal 0)) (.literal canCallSelWord)]) ++
  ((allocBlock "_verity_slice_tmp_15" "_verity_slice_tmp_16" (.literal 96) ++
    [.mstore (.add (.localVar "_verity_slice_tmp_15") (.literal 0)) (.bitAnd .caller (.literal addrMask)),
     .mstore (.add (.localVar "_verity_slice_tmp_15") (.literal 32)) (.bitAnd .contractAddress (.literal addrMask)),
     .mstore (.add (.localVar "_verity_slice_tmp_15") (.literal 64))
       (.bitAnd (.localVar "_verity_slice_tmp_12") (.literal bytes4Mask))]) ++
  ([.letVar "_verity_slice_tmp_17" (.literal 100)] ++
    allocBlock "_verity_slice_tmp_18" "_verity_slice_tmp_19"
      (.mul (.div (.add (.localVar "_verity_slice_tmp_17") (.literal 31)) (.literal 32)) (.literal 32)) ++
    [.forEach "_verity_slice_tmp_20"
       (.div (.add (.localVar "_verity_slice_tmp_17") (.literal 31)) (.literal 32))
       (zeroFillBody "_verity_slice_tmp_20" "_verity_slice_tmp_18")])))

private theorem ozModel_canCallPayload_stage1 {oracle : DenoteOracle} {fields : List Field}
    (st : DenoteState) {fp sel : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) (hfp : fp + 256 < 2 ^ 64)
    (hsel : sel < 2 ^ 32) (hfn : lookupValue st.bindings "_verity_slice_tmp_12" = sel * 2 ^ 224) :
    ∃ bs3 m1 m2 m3,
      execStmtList oracle fields st ozModCanCallPayload1 =
        .continue { st with world := st.world.installPhysicalMemory m3, bindings := bs3 } ∧
      MemAllocInv m3 (fp + 256) ∧ BytesObs m1 fp (wordToBytesBE 4 canCallSel) ∧
      BytesObs m2 (fp + 32) (w32 st.world.sender.val ++ w32 st.world.thisAddress.val ++ (wordToBytesBE 4 sel ++ List.replicate 28 0)) ∧
      (∀ x, 96 ≤ x → x < fp → m1.readByte x = st.world.byteMemory.readByte x) ∧
      (∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = m1.readByte x) ∧
      (∀ x, (m3.readByte x).val = if fp + 128 ≤ x ∧ x < fp + 256 then 0
        else if 64 ≤ x ∧ x < 96 then (m3.readByte x).val else (m2.readByte x).val) ∧
      lookupValue bs3 "_verity_slice_tmp_13" = fp ∧ lookupValue bs3 "_verity_slice_tmp_15" = fp + 32 ∧
      lookupValue bs3 "_verity_slice_tmp_17" = 100 ∧ lookupValue bs3 "_verity_slice_tmp_18" = fp + 128 ∧
      lookupValue bs3 "immediate" = 0 ∧ lookupValue bs3 "delay" = 0 ∧
      (∀ y, y ∉ ["immediate", "delay", "_verity_slice_tmp_13", "_verity_slice_tmp_14", "_verity_slice_tmp_15",
        "_verity_slice_tmp_16", "_verity_slice_tmp_17", "_verity_slice_tmp_18", "_verity_slice_tmp_19", "_verity_slice_tmp_20"] →
        lookupValue bs3 y = lookupValue st.bindings y) := by
  set b0 := bindValue (bindValue st.bindings "immediate" 0) "delay" 0
  set st0 : DenoteState := { st with bindings := b0 }
  have hinit : execStmtList oracle fields st [.letVar "immediate" (.literal 0), .letVar "delay" (.literal 0)] = .continue st0 := by
    rw [execStmtList_cons, exec_letVar (lit_small (by decide))]; dsimp only; rw [execStmtList_cons, exec_letVar (lit_small (by decide))]; rfl
  obtain ⟨m1, hsel1, hinv1, hobs1, hfr1⟩ := exec_amCanCallPayload_sel (oracle := oracle) (fields := fields) (st := st0)
    (v13 := "_verity_slice_tmp_13") (v14 := "_verity_slice_tmp_14") hcoh hinv (by omega) (by decide)
  set st1 : DenoteState := { st0 with world := st0.world.installPhysicalMemory m1, bindings := bindValue (bindValue b0 "_verity_slice_tmp_13" fp) "_verity_slice_tmp_14" (fp + 32) }
  have hfn1 : lookupValue st1.bindings "_verity_slice_tmp_12" = sel * 2 ^ 224 := by
    simp only [st1, b0]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact hfn
  obtain ⟨m2, hargs, hinv2, hobs2, hfr2⟩ := exec_amCanCallPayload_args (oracle := oracle) (fields := fields) (st := st1)
    (fnSelVar := "_verity_slice_tmp_12") (v15 := "_verity_slice_tmp_15") (v16 := "_verity_slice_tmp_16")
    (coherent_install _ _) hinv1 (by omega) hsel hfn1 (by decide) (by decide) (by decide)
  set st2 : DenoteState := { st1 with world := st1.world.installPhysicalMemory m2, bindings := bindValue (bindValue st1.bindings "_verity_slice_tmp_15" (fp + 32)) "_verity_slice_tmp_16" (fp + 128) }
  obtain ⟨bs3, m3, halloc, hinv3, h17, h18, hm3, hkeep3⟩ := exec_amCanCallPayload_allocZero (oracle := oracle) (fields := fields)
    (st := st2) (v17 := "_verity_slice_tmp_17") (v18 := "_verity_slice_tmp_18") (v19 := "_verity_slice_tmp_19")
    (v20 := "_verity_slice_tmp_20") (coherent_install _ _) hinv2 hfp (by decide)
  refine ⟨bs3, m1, m2, m3, by unfold ozModCanCallPayload1; rw [execStmtList_append_continue _ hinit, execStmtList_append_continue _ hsel1, execStmtList_append_continue _ hargs]; simpa [st2, st1, st0, Verity.ContractState.installPhysicalMemory] using halloc,
    hinv3, hobs1, hobs2, hfr1, hfr2, hm3,
    by rw [hkeep3 _ (by decide)]; simp only [st2, st1]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact lookupValue_bindValue_same _ _ _,
    by rw [hkeep3 _ (by decide)]; simp only [st2]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_same],
    h17, h18,
    by rw [hkeep3 _ (by decide)]; simp only [st2, st1, b0]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact lookupValue_bindValue_same _ _ _,
    by rw [hkeep3 _ (by decide)]; simp only [st2, st1, b0]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact lookupValue_bindValue_same _ _ _,
    fun y hy => by
      have hy' : ∀ t ∈ ["immediate", "delay", "_verity_slice_tmp_13", "_verity_slice_tmp_14", "_verity_slice_tmp_15",
          "_verity_slice_tmp_16", "_verity_slice_tmp_17", "_verity_slice_tmp_18", "_verity_slice_tmp_19", "_verity_slice_tmp_20"], y ≠ t := fun t ht h => hy (h ▸ ht)
      rw [hkeep3 y (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl <;> exact hy' _ (by simp) rfl)]
      simp only [st2, st1, b0]; repeat rw [lookupValue_bindValue_other _ _ (hy' _ (by simp))]⟩

private theorem ozModel_canCallPayload_obs {m1 m2 m3 m4 m5 : Memory} {fp sender self sel : Nat}
    (hobs1 : BytesObs m1 fp (wordToBytesBE 4 canCallSel))
    (hobs2 : BytesObs m2 (fp + 32) (w32 sender ++ w32 self ++ (wordToBytesBE 4 sel ++ List.replicate 28 0)))
    (hfr2 : ∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = m1.readByte x)
    (hm3 : ∀ x, (m3.readByte x).val = if fp + 128 ≤ x ∧ x < fp + 256 then 0 else if 64 ≤ x ∧ x < 96 then (m3.readByte x).val else (m2.readByte x).val)
    (hm4 : ∀ x, (m4.readByte x).val = if fp + 128 ≤ x ∧ x < fp + 132 then (m3.readByte (fp + (x - (fp + 128)))).val else (m3.readByte x).val)
    (hm5 : ∀ x, (m5.readByte x).val = if fp + 132 ≤ x ∧ x < fp + 228 then (m4.readByte (fp + 32 + (x - (fp + 132)))).val else (m4.readByte x).val)
    (hge96 : 96 ≤ fp) :
    BytesObs m5 (fp + 128) (canCallPayloadBytes sender self sel) := by
  intro k hk
  have hk100 : k < 100 := by rw [length_canCallPayloadBytes] at hk; exact hk
  have h5 := hm5 (fp + 128 + k); have h4 := hm4 (fp + 128 + k)
  have hsplit : canCallPayloadBytes sender self sel =
      wordToBytesBE 4 canCallSel ++ (w32 sender ++ w32 self ++ (wordToBytesBE 4 sel ++ List.replicate 28 0)) := by
    unfold canCallPayloadBytes; simp only [List.append_assoc]
  by_cases hk4 : k < 4
  · rw [if_neg (by omega)] at h5; rw [if_pos (by omega)] at h4
    have h3 := hm3 (fp + (fp + 128 + k - (fp + 128)))
    rw [if_neg (by omega), if_neg (by omega)] at h3
    rw [h5, h4, h3, show fp + (fp + 128 + k - (fp + 128)) = fp + k by omega, hfr2 (fp + k) (by omega) (by omega),
      hobs1 k (by rw [wordToBytesBE_len]; exact hk4)]
    rw [List.getElem_of_eq hsplit hk, List.getElem_append_left (by rw [wordToBytesBE_len]; exact hk4)]
  · rw [if_pos (by omega)] at h5
    have h4' := hm4 (fp + 32 + (fp + 128 + k - (fp + 132)))
    rw [if_neg (by omega)] at h4'
    have h3' := hm3 (fp + 32 + (fp + 128 + k - (fp + 132)))
    rw [if_neg (by omega), if_neg (by omega)] at h3'
    rw [h5, h4', h3', show fp + 32 + (fp + 128 + k - (fp + 132)) = fp + 32 + (k - 4) by omega]
    rw [hobs2 (k - 4) (by simp [List.length_append, w32_len, wordToBytesBE_len, SolidCore.Solidity.Source.wordBytes]; omega)]
    rw [List.getElem_of_eq hsplit hk, List.getElem_append_right (as := wordToBytesBE 4 canCallSel) (by rw [wordToBytesBE_len]; omega)]
    exact getElem_congr rfl (by simp [wordToBytesBE_len])

theorem ozModel_canCallPayload {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {fp sel : Nat} (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) (hfp : fp + 256 < 2 ^ 64)
    (hsel : sel < 2 ^ 32) (hfn : lookupValue st.bindings "_verity_slice_tmp_12" = sel * 2 ^ 224) :
    ∃ bs m,
      execStmtList oracle fields st ozModCanCallPayload =
        .continue { st with world := st.world.installPhysicalMemory m, bindings := bs } ∧
      MemAllocInv m (fp + 256) ∧ BytesObs m (fp + 128) (canCallPayloadBytes st.world.sender.val st.world.thisAddress.val sel) ∧
      lookupValue bs "data_1" = fp + 128 ∧ lookupValue bs "_verity_slice_tmp_28" = 100 ∧
      lookupValue bs "immediate" = 0 ∧ lookupValue bs "delay" = 0 ∧
      (∀ x, 96 ≤ x → x < fp → m.readByte x = st.world.byteMemory.readByte x) ∧
      (∀ y, y ∈ ["data", "_verity_slice_tmp_3", "raw_slot", "_verity_slice_tmp_11"] ∨ isOzModTemp y = false →
        lookupValue bs y = lookupValue st.bindings y) := by
  obtain ⟨bs3, m1, m2, m3, hst1, hinv3, hobs1, hobs2, hfr1, hfr2, hm3, h13, h15, h17, h18, himm3, hdel3, hkeep3⟩ :=
    ozModel_canCallPayload_stage1 (oracle := oracle) (fields := fields) st hcoh hinv hfp hsel hfn
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m3, bindings := bs3 }
  obtain ⟨bs4, m4, hcp4, h21_4, hm4, hkeep4⟩ := exec_amCanCallPayload_copy4 (oracle := oracle) (fields := fields) (st := st3)
    (v13 := "_verity_slice_tmp_13") (v18 := "_verity_slice_tmp_18") (v21 := "_verity_slice_tmp_21") (v22 := "_verity_slice_tmp_22")
    (v23 := "_verity_slice_tmp_23") (v24 := "_verity_slice_tmp_24") (coherent_install _ _) hfp h13 h18
    (fun t ht => by simpa [st3, Verity.ContractState.installPhysicalMemory, hm3, show fp + 128 ≤ fp + 128 + t ∧ fp + 128 + t < fp + 256 by omega]) (by decide)
  set st4 : DenoteState := { st3 with world := st3.world.installPhysicalMemory m4, bindings := bs4 }
  obtain ⟨bs5, m5, hcp96, hd1, hl1, hm5, hkeep5⟩ := exec_amCanCallPayload_copy96 (oracle := oracle) (fields := fields) (st := st4)
    (v15 := "_verity_slice_tmp_15") (v17 := "_verity_slice_tmp_17") (v18 := "_verity_slice_tmp_18") (v21 := "_verity_slice_tmp_21")
    (v25 := "_verity_slice_tmp_25") (v26 := "_verity_slice_tmp_26") (v27 := "_verity_slice_tmp_27") (data1Var := "data_1") (len1Var := "_verity_slice_tmp_28")
    (coherent_install _ _) hfp (by rw [hkeep4 _ (by decide), h15]) (by rw [hkeep4 _ (by decide), h17]) (by rw [hkeep4 _ (by decide), h18]) h21_4
    (fun t ht => by have h4 := hm4 (fp + 132 + t); have h3 := hm3 (fp + 132 + t); simp only [st4, st3, Verity.ContractState.installPhysicalMemory] at h4 ⊢; rw [h4, if_neg (by omega), h3, if_pos (by omega)]) (by decide)
  have hge96 : 96 ≤ fp := by have := hinv.ge_init; omega
  have hm5_eq : ∀ x, (x < fp + 128 ∨ fp + 228 ≤ x) → (m5.readByte x).val = (m3.readByte x).val := fun x hx => by
    have h5 := hm5 x; have h4 := hm4 x; simp only [st4, st3, Verity.ContractState.installPhysicalMemory] at h5 h4; rw [h5, if_neg (by omega), h4, if_neg (by omega)]
  refine ⟨bs5, m5, ?_, memAllocInv_congr (fun x hx1 hx2 => Fin.ext (hm5_eq x (Or.inl (by omega)))) hinv3,
    ozModel_canCallPayload_obs hobs1 hobs2 hfr2 hm3 hm4 hm5 hge96, hd1, hl1,
    by rw [hkeep5 _ (by decide), hkeep4 _ (by decide), himm3], by rw [hkeep5 _ (by decide), hkeep4 _ (by decide), hdel3],
    fun x hx1 hx2 => Fin.ext (by rw [hm5_eq x (Or.inl (by omega)), hm3 x, if_neg (by omega), if_neg (by omega), hfr2 x hx1 (by omega), hfr1 x hx1 hx2]),
    fun y hy => by
      rcases hy with hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> rw [hkeep5 _ (by decide), hkeep4 _ (by decide), hkeep3 _ (by decide)]
      · rw [hkeep5 y (not_mem_of_not_ozModTemp hy), hkeep4 y (not_mem_of_not_ozModTemp hy), hkeep3 y (not_mem_of_not_ozModTemp hy)]⟩
  have hsplit : ozModCanCallPayload = ozModCanCallPayload1 ++
      ([.letVar "_verity_slice_tmp_21" (.literal 0), .forEach "_verity_slice_tmp_22" (.literal 4) (cpBody "_verity_slice_tmp_22" "_verity_slice_tmp_23" "_verity_slice_tmp_24" "_verity_slice_tmp_13" "_verity_slice_tmp_18" (.localVar "_verity_slice_tmp_21")), .assignVar "_verity_slice_tmp_21" (.add (.localVar "_verity_slice_tmp_21") (.literal 4))] ++
       [.forEach "_verity_slice_tmp_25" (.literal 96) (cpBody "_verity_slice_tmp_25" "_verity_slice_tmp_26" "_verity_slice_tmp_27" "_verity_slice_tmp_15" "_verity_slice_tmp_18" (.localVar "_verity_slice_tmp_21")), .assignVar "_verity_slice_tmp_21" (.add (.localVar "_verity_slice_tmp_21") (.literal 96)), .letVar "data_1" (.localVar "_verity_slice_tmp_18"), .letVar "_verity_slice_tmp_28" (.localVar "_verity_slice_tmp_17")]) := by
    simp [ozModCanCallPayload, ozModCanCallPayload1, amCanCallPayloadStmts, List.append_assoc]
  rw [hsplit, execStmtList_append_continue _ hst1, execStmtList_append_continue _ hcp4]; simpa [st4, st3, Verity.ContractState.installPhysicalMemory] using hcp96

/-! ## Step 4: `ozModel_to_staticcall` (prefix up to the `staticcall` decode) -/

private theorem ozModel_canCallDecode {oracle : DenoteOracle} {fields : List Field}
    (st4 : DenoteState) (ok : Bool)
    (hok : lookupValue st4.bindings "_verity_slice_tmp_29" = if ok then 1 else 0)
    (himm4 : lookupValue st4.bindings "immediate" = 0)
    (hdel4 : lookupValue st4.bindings "delay" = 0) :
    ∃ bs5,
      execStmtList oracle fields st4
        [.ite (.logicalNot (.eq (.bitAnd (.localVar "_verity_slice_tmp_29") (.literal 1)) (.literal 0)))
           [.assignVar "immediate" (.mload (.literal 0)),
            .assignVar "delay" (.mload (.literal 32)),
            .assignVar "delay" (.mul (.localVar "delay") (.logicalNot (.shr (.literal 32) (.localVar "delay"))))]
           [],
         .letVar "immediate_1" (.localVar "immediate"),
         .letVar "delay_1" (.localVar "delay")] =
        .continue { st4 with bindings := bs5 } ∧
      lookupValue bs5 "immediate_1" = (if ok then (st4.world.memory 0).val else 0) ∧
      lookupValue bs5 "delay_1" =
        (if ok then ((st4.world.memory 32).val * Denote.boolWord (decide ((st4.world.memory 32).val >>> 32 = 0))) % 2 ^ 256 else 0) ∧
      (∀ y, y ∉ ["immediate", "delay", "immediate_1", "delay_1"] →
        lookupValue bs5 y = lookupValue st4.bindings y) := by
  cases ok
  · obtain ⟨bs5, hx, hi, hd, hk⟩ := exec_amCanCallDecode_fail (oracle := oracle) (fields := fields)
      (st := st4) (imm1Var := "immediate_1") (delay1Var := "delay_1") hok himm4 hdel4 (by decide)
    exact ⟨bs5, hx, hi, hd, fun y hy => hk y (fun h => hy (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp))⟩
  · obtain ⟨bs5, hx, hi, hd, hk⟩ := exec_amCanCallDecode_ok (oracle := oracle) (fields := fields)
      (st := st4) (immVar := "immediate") (delayVar := "delay")
      (imm1Var := "immediate_1") (delay1Var := "delay_1") hok (by decide)
    exact ⟨bs5, hx, hi, hd, hk⟩

private theorem ozModel_to_payload {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) {amSlot : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world) (hinv : MemAllocInv st.world.byteMemory 128)
    (hcd : CalldataAgrees st.world ctx) (hsel : st.selector = st.world.selector) (hlen4 : 4 ≤ ctx.calldata.length)
    (hlim64 : 608 + 96 * ((ctx.calldata.length + 31) / 32) < 2 ^ 64) :
    let nw := (ctx.calldata.length + 31) / 32
    ∃ m2 bs3,
      let st3 : DenoteState := { st with world := st.world.installPhysicalMemory m2, bindings := bs3 }
      execStmtList oracle fields st (ozModCdCopy ++ ozModAuthRead amSlot rawField ++ ozModSelStmts ++ ozModCanCallPayload) = .continue st3 ∧
      MemAllocInv m2 (384 + 32 * nw) ∧ BytesObs m2 128 ctx.calldata ∧
      BytesObs m2 (128 + 32 * nw + 128) (canCallPayloadBytes st.world.sender.val st.world.thisAddress.val (bytesToWordBE (ctx.calldata.take 4))) ∧
      lookupValue bs3 "data" = 128 ∧ lookupValue bs3 "_verity_slice_tmp_3" = ctx.calldata.length ∧ lookupValue bs3 "raw_slot" = amSlot ∧
      lookupValue bs3 "_verity_slice_tmp_11" = laneOf (st.world.storageWords (.slot amSlot)).val 0 20 ∧
      lookupValue bs3 "data_1" = 128 + 32 * nw + 128 ∧ lookupValue bs3 "_verity_slice_tmp_28" = 100 ∧
      lookupValue bs3 "immediate" = 0 ∧ lookupValue bs3 "delay" = 0 ∧
      (∀ x, isOzModTemp x = false → lookupValue bs3 x = lookupValue st.bindings x) := by
  intro nw
  obtain ⟨m0, bs0, hpre, hcoh0, hobs0, hinv0, hp0, hkp0⟩ := ozModel_cdCopy (oracle := oracle) (fields := fields) st ctx hcoh hinv hcd hsel
  set st0 : DenoteState := { st with bindings := bs0, world := st.world.installPhysicalMemory m0 }
  obtain ⟨bs1, hauth, hdata1, hlen1, hraw1, hauth1, hkp1⟩ := ozModel_authRead (oracle := oracle) (fields := fields) st0 hamLt hraw hp0
  set st1 : DenoteState := { st0 with bindings := bs1 }
  have hlen1' : lookupValue bs1 "_verity_slice_tmp_3" = ctx.calldata.length := by rw [hlen1]; simpa [st0, Verity.ContractState.installPhysicalMemory] using hcd.size.symm
  obtain ⟨bs2, hselOk, hfn2, hkeep2⟩ := exec_amSelector_ok (oracle := oracle) (fields := fields) (st := st1)
    (dataVar := "data") (lenVar := "_verity_slice_tmp_3") (v5 := "_verity_slice_tmp_5") (v6 := "_verity_slice_tmp_6")
    (v7 := "_verity_slice_tmp_7") (v8 := "_verity_slice_tmp_8") (v9 := "_verity_slice_tmp_9") (v10 := "_verity_slice_tmp_10")
    (outVar := "_verity_slice_tmp_12") hcoh0 hobs0 hlen4 hdata1 hlen1' (by decide) (by decide) (by decide)
  set st2 : DenoteState := { st1 with bindings := bs2 }
  obtain ⟨bs3, m2, hpay, hinv2, hobsPay, hd1, hl1, himm3, hdel3, hfr2, hkeep3⟩ := ozModel_canCallPayload (oracle := oracle) (fields := fields)
    st2 (fp := 128 + 32 * nw) hcoh0 hinv0 (by omega) (bytesToWordBE_lt_32 _ (by simp [List.length_take])) hfn2
  refine ⟨m2, bs3, ?_, by simpa [show 128 + 32 * nw + 256 = 384 + 32 * nw by omega] using hinv2,
    fun k hk => by rw [hfr2 (128 + k) (by omega) (by omega)]; exact hobs0 k hk, hobsPay,
    by rw [hkeep3 _ (Or.inl (by decide)), hkeep2 _ (by decide), hdata1],
    by rw [hkeep3 _ (Or.inl (by decide)), hkeep2 _ (by decide), hlen1'],
    by rw [hkeep3 _ (Or.inl (by decide)), hkeep2 _ (by decide), hraw1],
    by rw [hkeep3 _ (Or.inl (by decide)), hkeep2 _ (by decide), hauth1]; rfl, hd1, hl1, himm3, hdel3,
    fun x hx => by rw [hkeep3 x (Or.inr hx), hkeep2 x (not_mem_of_not_ozModTemp hx), hkp1 x hx, hkp0 x hx]⟩
  simp only [List.append_assoc]; rw [execStmtList_append_continue _ hpre, execStmtList_append_continue _ hauth]
  unfold ozModSelStmts; rw [execStmtList_append_continue _ hselOk]; simpa [st2, st1, st0, Verity.ContractState.installPhysicalMemory] using hpay

theorem ozModel_to_staticcall {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) {amSlot gas : Nat} {rawField : String} {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world) (hinv : MemAllocInv st.world.byteMemory 128)
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hcd : CalldataAgrees st.world ctx) (hsel : st.selector = st.world.selector) (hlen4 : 4 ≤ ctx.calldata.length)
    (hlim : 608 + 96 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit)
    (hacc : ∀ w0, w0.storageWords = st.world.storageWords → w0.accountWorld = st.world.accountWorld →
      A.accepts { kind := .staticcall, caller := st.world.thisAddress.val, target := laneOf (st.world.storageWords (.slot amSlot)).val 0 20, value := 0, gas := gas, calldata := (canCallPayloadBytes st.world.sender.val st.world.thisAddress.val (bytesToWordBE (ctx.calldata.take 4))).map UInt8.ofNat } w0 = true) :
    let nw := (ctx.calldata.length + 31) / 32
    let req : ByteExternalCall.Request := { kind := .staticcall, caller := st.world.thisAddress.val, target := laneOf (st.world.storageWords (.slot amSlot)).val 0 20, value := 0, gas := gas, calldata := (canCallPayloadBytes st.world.sender.val st.world.thisAddress.val (bytesToWordBE (ctx.calldata.take 4))).map UInt8.ofNat }
    let wSc0 := fun (m : Memory) => ((st.world.installPhysicalMemory m).writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0
    ∃ m2 bs5 obs, obs = ByteExternalCall.execute A req (wSc0 m2) ∧
      let wPost := { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata }
      let stPost : DenoteState := { st with world := wPost, bindings := bs5, byteCallAccesses := st.byteCallAccesses ++ obs.touched }
      execStmtList oracle fields st (ozModCdCopy ++ ozModAuthRead amSlot rawField ++ ozModSelStmts ++ ozModCanCallPayload ++ ozModCanCallStatic) = .continue stPost ∧
      MemAllocInv m2 (384 + 32 * nw) ∧ BytesObs m2 128 ctx.calldata ∧
      lookupValue bs5 "data" = 128 ∧ lookupValue bs5 "_verity_slice_tmp_3" = ctx.calldata.length ∧ lookupValue bs5 "raw_slot" = amSlot ∧
      (∀ x, isOzModTemp x = false → lookupValue bs5 x = lookupValue st.bindings x) ∧
      lookupValue bs5 "immediate_1" = (if obs.success then (wPost.memory 0).val else 0) ∧
      lookupValue bs5 "delay_1" = (if obs.success then ((wPost.memory 32).val * Denote.boolWord (decide ((wPost.memory 32).val >>> 32 = 0))) % 2 ^ 256 else 0) := by
  intro nw req wSc0
  have hlim64 : 608 + 96 * nw < 2 ^ 64 := by have : yulMemoryCallRangeLimit = 2 ^ 32 := rfl; omega
  obtain ⟨m2, bs3, hpayAll, hinv2, hobs0, hobsPay, hdata3, hlen3, hraw3, hauth3, hd1, hl1, himm3, hdel3, hkp3⟩ :=
    ozModel_to_payload (oracle := oracle) (fields := fields) st ctx hamLt hraw hcoh hinv hcd hsel hlen4 hlim64
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m2, bindings := bs3 }
  have hreqEq : req = { kind := .staticcall, caller := st3.world.thisAddress.val, target := laneOf (st.world.storageWords (.slot amSlot)).val 0 20 % 2 ^ 160, value := 0, gas := gas, calldata := (List.range 100).map fun i => UInt8.ofNat (st3.world.physicalByte ((128 + 32 * nw + 128) + i)).val } := by
    simp only [req, st3, Verity.ContractState.installPhysicalMemory, Nat.mod_eq_of_lt (laneOf_lt _ 0 20)]; congr 1
    exact List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, length_canCallPayloadBytes])
      (fun i hi1 _ => by simp only [List.getElem_map, List.getElem_range]; congr 1; exact (hobsPay i (by rw [List.length_map] at hi1; exact hi1)).symm)
  have hacc3 : A.accepts req ((st3.world.writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0) = true :=
    hacc _ (by simp only [Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, st3])
      (by simp only [Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory, st3])
  have hscPre := exec_amCanCallStaticCall_prefix (oracle := oracle) (fields := fields) (st := st3) (authVar := "_verity_slice_tmp_11")
    (data1Var := "data_1") (len1Var := "_verity_slice_tmp_28") (okVar := "_verity_slice_tmp_29") (A := A) (gas := gas)
    (auth := laneOf (st.world.storageWords (.slot amSlot)).val 0 20) (p := 128 + 32 * nw + 128) (req := req) hA hG hauth3 hd1 hl1 (by omega)
    (Nat.le_trans (by omega : 128 + 32 * nw + 128 + 100 ≤ 608 + 96 * nw) hlim) hreqEq hacc3
  set obs := ByteExternalCall.execute A req (wSc0 m2)
  set wPost : Verity.ContractState := { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (min 64 obs.returndata.length) with rawReturndata := some obs.returndata }
  set st4 : DenoteState := { st3 with world := wPost, bindings := bindValue bs3 "_verity_slice_tmp_29" (if obs.success then 1 else 0), byteCallAccesses := st.byteCallAccesses ++ obs.touched }
  obtain ⟨bs5, hdec, himm5, hdel5, hkeep5⟩ := ozModel_canCallDecode (oracle := oracle) (fields := fields) st4 obs.success
    (by simp [st4]) (by simp only [st4]; rw [lookupValue_bindValue_other _ _ (by decide), himm3]) (by simp only [st4]; rw [lookupValue_bindValue_other _ _ (by decide), hdel3])
  exact ⟨m2, bs5, obs, rfl, by rw [execStmtList_append_continue _ hpayAll]; exact (execStmtList_append_continue _ hscPre).trans hdec, hinv2, hobs0,
    by rw [hkeep5 _ (by decide)]; simp only [st4]; rw [lookupValue_bindValue_other _ _ (by decide), hdata3],
    by rw [hkeep5 _ (by decide)]; simp only [st4]; rw [lookupValue_bindValue_other _ _ (by decide), hlen3],
    by rw [hkeep5 _ (by decide)]; simp only [st4]; rw [lookupValue_bindValue_other _ _ (by decide), hraw3],
    fun x hx => by rw [hkeep5 x (not_mem_of_not_ozModTemp hx)]; simp only [st4]; rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx), hkp3 x hx], himm5, hdel5⟩

/-! ## Step 5: Branches 2, 3, and Delayed Prefix / Clear -/

/-- Branch 2 (`immediate_1 ≠ 0`): `ozModBranchStmts` is a no-op and continues. -/
theorem ozModel_branch_immediate {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {amSlot : Nat} {rawField : String} (himm : lookupValue st.bindings "immediate_1" ≠ 0) :
    execStmtList oracle fields st (ozModBranchStmts amSlot rawField) =
      .continue { st with bindings := bindValue st.bindings "_verity_slice_tmp_30" 0 } := by
  unfold ozModBranchStmts
  have hnot : evalExpr oracle fields st (.logicalNot (.localVar "immediate_1")) = some 0 := by
    simp [evalExpr, himm, Denote.boolWord]
  rw [execStmtList_cons, exec_letVar hnot]; dsimp only
  have hv30 : evalExpr oracle fields { st with bindings := bindValue st.bindings "_verity_slice_tmp_30" 0 }
      (.localVar "_verity_slice_tmp_30") = some 0 := by
    rw [eval_localVar, lookupValue_bindValue_same]
  rw [execStmtList_cons, exec_ite hv30, if_neg (by decide)]; rfl

/-- Branch 3 (`immediate_1 = 0 ∧ delay_1 &&& 0xffffffff = 0`): reverts with `AccessManagedUnauthorized`. -/
theorem ozModel_branch_unauth {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {amSlot : Nat} {rawField : String}
    (himm : lookupValue st.bindings "immediate_1" = 0)
    (hdel : lookupValue st.bindings "delay_1" &&& 4294967295 = 0)
    (herr : st.errors.filter (·.name == "AccessManagedUnauthorized") =
      [⟨"AccessManagedUnauthorized", [.address]⟩]) :
    execStmtList oracle fields st (ozModBranchStmts amSlot rawField) =
      .revertWithData
        ((wordBytes (oracleBytesHash oracle "AccessManagedUnauthorized(address)".toUTF8.data.toList)).take 4 ++
          wordBytes st.world.sender.val) := by
  unfold ozModBranchStmts
  have hnot : evalExpr oracle fields st (.logicalNot (.localVar "immediate_1")) = some 1 := by
    simp [evalExpr, himm, Denote.boolWord]
  rw [execStmtList_cons, exec_letVar hnot]; dsimp only
  set st1 : DenoteState := { st with bindings := bindValue st.bindings "_verity_slice_tmp_30" 1 }
  have hv30 : evalExpr oracle fields st1 (.localVar "_verity_slice_tmp_30") = some 1 := by
    rw [eval_localVar, lookupValue_bindValue_same]
  have hgt0 : evalExpr oracle fields st1 (.gt (.bitAnd (.localVar "delay_1") (.literal 4294967295)) (.literal 0)) = some 0 := by
    have hdl : evalExpr oracle fields st1 (.localVar "delay_1") = some (lookupValue st.bindings "delay_1") := by
      rw [eval_localVar]; simp only [st1]; rw [lookupValue_bindValue_other _ _ (by decide)]
    have hand : evalExpr oracle fields st1 (.bitAnd (.localVar "delay_1") (.literal 4294967295)) = some 0 := by
      rw [eval_bitAnd hdl (lit_small (by decide))]; congr 1
      simp only [Verity.Core.Uint256.and, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
      have hdvd : 2 ^ 32 ∣ 2 ^ 256 := ⟨2 ^ 224, by norm_num⟩
      change ((lookupValue st.bindings "delay_1" % 2 ^ 256) &&& (4294967295 % 2 ^ 256)) % 2 ^ 256 = 0
      rw [show 4294967295 % 2 ^ 256 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ hdvd,
        Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
        ← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 32 - 1 = 4294967295 by decide, hdel]
    rw [eval_gt hand (lit_small (by decide))]; rfl
  rw [execStmtList_cons, exec_ite hv30, if_pos (by decide), execStmtList_cons, exec_letVar hgt0]; dsimp only
  set st2 : DenoteState := { st1 with bindings := bindValue st1.bindings "_verity_slice_tmp_31" 0 }
  rw [execStmtList_cons, exec_ite (by rw [eval_localVar, lookupValue_bindValue_same]), if_neg (by decide)]
  unfold ozModUnauthStmts
  rw [exec_amUnauthorizedRevert (oracle := oracle) (fields := fields) (st := st2)
    (v := "_verity_slice_tmp_57") (errName := "AccessManagedUnauthorized") herr]; rfl

private theorem ozModel_delSet1_auth {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {amSlot : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hslot : lookupValue st.bindings "raw_slot" = amSlot) :
    let w1 := st.world.writePhysicalSlots [amSlot]
      (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (st.world.storageWords (.slot amSlot)).val 1))
    let auth := laneOf (w1.storageWords (.slot amSlot)).val 0 20
    ∃ bs2, execStmtList oracle fields st (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField) =
        .continue { st with bindings := bs2, world := w1 } ∧
      lookupValue bs2 "_verity_slice_tmp_35" = auth ∧ lookupValue bs2 "raw_slot" = amSlot ∧
      (∀ y, y ∉ ["_verity_slice_tmp_32", "_verity_slice_tmp_33", "raw_slot_2", "_verity_slice_tmp_34", "_verity_slice_tmp_35"] →
        lookupValue bs2 y = lookupValue st.bindings y) := by
  intro w1 auth
  set st1a : DenoteState := { st with bindings := bindValue st.bindings "_verity_slice_tmp_32" 1 }
  have hslot1a : lookupValue st1a.bindings "raw_slot" = amSlot := by simp only [st1a]; rw [lookupValue_bindValue_other _ _ (by decide), hslot]
  have hrmw1 := exec_packedLaneRMW (oracle := oracle) (fields := fields) (st := st1a) (raw := rawField) (old := "_verity_slice_tmp_33")
    (slotExpr := .localVar "raw_slot") (valExpr := .logicalNot (.logicalNot (.localVar "_verity_slice_tmp_32"))) (o := 20) (b := 1)
    (s := amSlot) (v := 1) hraw (by decide) (by decide) (by rw [eval_localVar, hslot1a])
    (by rw [eval_localVar, lookupValue_bindValue_other _ _ (by decide), hslot1a])
    (by have hlk : lookupValue (bindValue st1a.bindings "_verity_slice_tmp_33" (st1a.world.storageWords (.slot amSlot)).val) "_verity_slice_tmp_32" = 1 := by
          rw [lookupValue_bindValue_other _ _ (by decide)]; exact lookupValue_bindValue_same _ _ _
        simp [evalExpr, hlk, Denote.boolWord]) hamLt (by decide)
  have hmask160 : laneClear (8 * 20) (8 * 1) = 115792089237316195423570984636004990333889740523700931696805413995650331181055 := by decide
  set st1 : DenoteState := { st1a with bindings := bindValue st1a.bindings "_verity_slice_tmp_33" (st.world.storageWords (.slot amSlot)).val, world := w1 }
  have hdelSet1 : execStmtList oracle fields st (ozModDelSet1 rawField) = .continue st1 := by
    unfold ozModDelSet1; rw [execStmtList_cons, exec_letVar (lit_small (by decide))]; dsimp only; simpa [hmask160, st1, st1a, w1] using hrmw1
  set b2a := bindValue st1.bindings "raw_slot_2" amSlot; set b2b := bindValue b2a "_verity_slice_tmp_34" auth; set b2 := bindValue b2b "_verity_slice_tmp_35" auth
  have hdelAuth : execStmtList oracle fields st1 (ozModDelAuthRead amSlot rawField) = .continue { st1 with bindings := b2 } := by
    unfold ozModDelAuthRead; rw [execStmtList_cons, exec_letVar (lit_small hamLt)]; dsimp only
    rw [execStmtList_cons, exec_amAuthorityRead hraw hamLt (lookupValue_bindValue_same _ _ _)]; dsimp only
    rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_same])]; rfl
  refine ⟨b2, by rw [execStmtList_append_continue _ hdelSet1, hdelAuth], lookupValue_bindValue_same _ _ _,
    by simp only [b2, b2b, b2a, st1, st1a]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact hslot, fun y hy => by
      have hy' : ∀ t ∈ ["_verity_slice_tmp_32", "_verity_slice_tmp_33", "raw_slot_2", "_verity_slice_tmp_34", "_verity_slice_tmp_35"], y ≠ t := fun t ht h => hy (h ▸ ht)
      simp only [b2, b2b, b2a, st1, st1a]; repeat rw [lookupValue_bindValue_other _ _ (hy' _ (by simp))]⟩

private theorem ozModel_delPayload_obs {m1 m2 m3 : Memory} {fp sender : Nat} {cd : List Nat}
    (hobsP1 : BytesObs m1 fp (w32 sender))
    (hobsP2 : BytesObs m2 (fp + 32) (w32 64 ++ w32 cd.length))
    (hobsP3 : BytesObs m3 (fp + 96) (abiPadRightWord cd))
    (hfrP2 : ∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = m1.readByte x)
    (hfrP3 : ∀ x, 96 ≤ x → x < fp + 96 → m3.readByte x = m2.readByte x)
    (hge96 : 96 ≤ fp) :
    BytesObs m3 fp (w32 sender ++ w32 64 ++ w32 cd.length ++ abiPadRightWord cd) := by
  intro k hk
  set nw := (cd.length + 31) / 32
  have hpadLen : (abiPadRightWord cd).length = nw * 32 := by
    simp [abiPadRightWord, abiPaddingLength, SolidCore.Solidity.Source.wordBytes, nw]; omega
  have hbodyLen : (w32 sender ++ w32 64 ++ w32 cd.length ++ abiPadRightWord cd).length = (3 + nw) * 32 := by
    simp [List.length_append, w32_len, hpadLen]; omega
  rw [hbodyLen] at hk
  have hsplit : w32 sender ++ w32 64 ++ w32 cd.length ++ abiPadRightWord cd =
      w32 sender ++ ((w32 64 ++ w32 cd.length) ++ abiPadRightWord cd) := by simp [List.append_assoc]
  rw [List.getElem_of_eq hsplit (by rw [hbodyLen]; exact hk)]
  by_cases hk32 : k < 32
  · rw [hfrP3 (fp + k) (by omega) (by omega), hfrP2 (fp + k) (by omega) (by omega),
      List.getElem_append_left (by rw [w32_len]; omega)]
    exact hobsP1 k (by rw [w32_len]; omega)
  · rw [List.getElem_append_right (by rw [w32_len]; omega)]
    by_cases hk96 : k < 96
    · rw [hfrP3 (fp + k) (by omega) (by omega), List.getElem_append_left (by simp [List.length_append, w32_len]; omega)]
      rw [show fp + k = fp + 32 + (k - 32) by omega]
      exact (hobsP2 (k - 32) (by simp [List.length_append, w32_len]; omega)).trans (getElem_congr rfl (by rw [w32_len]))
    · rw [List.getElem_append_right (by simp [List.length_append, w32_len]; omega),
        show fp + k = fp + 96 + (k - 96) by omega]
      exact (hobsP3 (k - 96) (by rw [hpadLen]; omega)).trans (getElem_congr rfl (by simp [List.length_append, w32_len]; omega))

private theorem ozModel_delHead {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) {amSlot fp : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world) (hinv : MemAllocInv st.world.byteMemory fp)
    (hobs : BytesObs st.world.byteMemory 128 ctx.calldata) (hdata : lookupValue st.bindings "data" = 128)
    (hlen : lookupValue st.bindings "_verity_slice_tmp_3" = ctx.calldata.length)
    (hslot : lookupValue st.bindings "raw_slot" = amSlot)
    (hfp96 : 128 + 32 * ((ctx.calldata.length + 31) / 32) ≤ fp) (hlim : fp + 224 + 64 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    let w1 := st.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (st.world.storageWords (.slot amSlot)).val 1))
    ∃ bs m1 m2,
      execStmtList oracle fields st (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2) =
        .continue { st with world := w1.installPhysicalMemory m2, bindings := bs } ∧
      MemAllocInv m2 (fp + 96) ∧ BytesObs m1 fp (w32 st.world.sender.val) ∧ BytesObs m2 (fp + 32) (w32 64 ++ w32 ctx.calldata.length) ∧
      BytesObs m2 128 ctx.calldata ∧ (∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = m1.readByte x) ∧
      lookupValue bs "_verity_slice_tmp_35" = laneOf (w1.storageWords (.slot amSlot)).val 0 20 ∧ lookupValue bs "raw_slot" = amSlot ∧
      lookupValue bs "_verity_slice_tmp_36" = fp ∧ lookupValue bs "data" = 128 ∧ lookupValue bs "_verity_slice_tmp_3" = ctx.calldata.length ∧
      (∀ x, isOzModTemp x = false → lookupValue bs x = lookupValue st.bindings x) := by
  intro w1; have hlimNat : yulMemoryCallRangeLimit = 2 ^ 32 := rfl
  obtain ⟨b2, hsetAuth, h35_2, hslot2, hkp2⟩ := ozModel_delSet1_auth (oracle := oracle) (fields := fields) st hamLt hraw hslot
  set st2 : DenoteState := { st with bindings := b2, world := w1 }
  have hinv1 : MemAllocInv st2.world.byteMemory fp := by simpa [st2, w1, Verity.ContractState.writePhysicalSlots] using hinv
  obtain ⟨m1, hp1, hinvP1, hobsP1, hfrP1⟩ := exec_amConsumePayload_head1 (oracle := oracle) (fields := fields) (st := st2)
    (v36 := "_verity_slice_tmp_36") (v37 := "_verity_slice_tmp_37") hcoh hinv1 (by omega) (by decide)
  set st3 : DenoteState := { st2 with world := st2.world.installPhysicalMemory m1, bindings := bindValue (bindValue b2 "_verity_slice_tmp_36" fp) "_verity_slice_tmp_37" (fp + 64) }
  have h36_3 : lookupValue st3.bindings "_verity_slice_tmp_36" = fp := by simp only [st3]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_same]
  have hlen3 : lookupValue st3.bindings "_verity_slice_tmp_3" = ctx.calldata.length := by simp only [st3]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); rw [hkp2 _ (by decide), hlen]
  obtain ⟨m2, hp2, hinvP2, hobsP2, hfrP2⟩ := exec_amConsumePayload_head2 (oracle := oracle) (fields := fields) (st := st3)
    (v36 := "_verity_slice_tmp_36") (lenVar := "_verity_slice_tmp_3") (v38 := "_verity_slice_tmp_38") (v39 := "_verity_slice_tmp_39")
    (coherent_install _ _) hinvP1 (by omega) h36_3 hlen3 (by omega) (by omega) (by decide)
  set bs4 := bindValue (bindValue st3.bindings "_verity_slice_tmp_38" (fp + 64)) "_verity_slice_tmp_39" (fp + 96)
  refine ⟨bs4, m1, m2, ?_, hinvP2, hobsP1, hobsP2, fun k hk => by
      have h2 := hfrP2 (128 + k) (by omega) (by omega); have h1 := hfrP1 (128 + k) (by omega) (by omega)
      simp only [st3, st2, w1, Verity.ContractState.installPhysicalMemory, Verity.ContractState.writePhysicalSlots] at h2 h1 ⊢; rw [h2, h1]; exact hobs k hk,
    hfrP2, by simp only [bs4, st3]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact h35_2,
    by simp only [bs4, st3]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); exact hslot2,
    by simp only [bs4]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide)]; exact h36_3,
    by simp only [bs4, st3]; (repeat rw [lookupValue_bindValue_other _ _ (by decide)]); rw [hkp2 _ (by decide), hdata],
    by simp only [bs4]; rw [lookupValue_bindValue_other _ _ (by decide), lookupValue_bindValue_other _ _ (by decide)]; exact hlen3,
    fun x hx => by simp only [bs4, st3]; (repeat rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx)]); exact hkp2 x (not_mem_of_not_ozModTemp hx)⟩
  have ha : ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2 =
      (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField) ++ (ozModDelPayload1 ++ ozModDelPayload2) := by simp only [List.append_assoc]
  rw [ha, execStmtList_append_continue _ hsetAuth]; unfold ozModDelPayload1 ozModDelPayload2
  rw [execStmtList_append_continue _ hp1]; simpa [st3, st2, bs4, Verity.ContractState.installPhysicalMemory] using hp2

theorem ozModel_delayedPrefix {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    (ctx : Context) {amSlot fp : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world) (hinv : MemAllocInv st.world.byteMemory fp)
    (hobs : BytesObs st.world.byteMemory 128 ctx.calldata) (hdata : lookupValue st.bindings "data" = 128)
    (hlen : lookupValue st.bindings "_verity_slice_tmp_3" = ctx.calldata.length) (hslot : lookupValue st.bindings "raw_slot" = amSlot)
    (hfp96 : 128 + 32 * ((ctx.calldata.length + 31) / 32) ≤ fp)
    (hlim : fp + 224 + 64 * ((ctx.calldata.length + 31) / 32) ≤ yulMemoryCallRangeLimit) :
    let nw := (ctx.calldata.length + 31) / 32
    let w1 := st.world.writePhysicalSlots [amSlot] (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (st.world.storageWords (.slot amSlot)).val 1))
    let auth := laneOf (w1.storageWords (.slot amSlot)).val 0 20
    let ptr := fp + 96 + nw * 32 + 28; let len := (3 + nw) * 32 + 4
    ∃ bs m,
      execStmtList oracle fields st (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap) =
        .continue { st with world := w1.installPhysicalMemory m, bindings := bs } ∧
      lookupValue bs "_verity_slice_tmp_35" = auth ∧ lookupValue bs "_verity_slice_tmp_51" = ptr ∧
      lookupValue bs "_verity_slice_tmp_52" = len ∧ lookupValue bs "raw_slot" = amSlot ∧
      (∀ x, isOzModTemp x = false → lookupValue bs x = lookupValue st.bindings x) ∧
      BytesObs m ptr (consumePayloadBytes st.world.sender.val ctx.calldata) ∧ ptr + len ≤ yulMemoryCallRangeLimit ∧
      MemAllocInv m (fp + 224 + 64 * nw) := by
  intro nw w1 auth ptr len
  have hlimNat : yulMemoryCallRangeLimit = 2 ^ 32 := rfl
  obtain ⟨bs4, m1, m2, hhead, hinvP2, hobsP1, hobsP2, hobsCd2, hfrP2, h35_4, hslot4, h36_4, hdata4, hlen4, hkp4⟩ :=
    ozModel_delHead (oracle := oracle) (fields := fields) st ctx hamLt hraw hcoh hinv hobs hdata hlen hslot hfp96 hlim
  set st4 : DenoteState := { st with world := w1.installPhysicalMemory m2, bindings := bs4 }
  obtain ⟨m3, bs5, hpBody, hinvP3, hobsP3, hfrP3, hkeep5⟩ := exec_amConsumePayload_body (oracle := oracle) (fields := fields) (st := st4)
    (dataVar := "data") (lenVar := "_verity_slice_tmp_3") (v40 := "_verity_slice_tmp_40") (v41 := "_verity_slice_tmp_41")
    (v42 := "_verity_slice_tmp_42") (v43 := "_verity_slice_tmp_43") (v44 := "_verity_slice_tmp_44") (v45 := "_verity_slice_tmp_45")
    (fp := fp + 96) (dataPtr := 128) (cd := ctx.calldata) (coherent_install _ _) hinvP2 (by omega) hdata4 hlen4 hobsCd2 (by omega) (by omega) (by decide)
  set st5 : DenoteState := { st4 with world := st4.world.installPhysicalMemory m3, bindings := bs5 }
  set bodyBytes := w32 st.world.sender.val ++ w32 64 ++ w32 ctx.calldata.length ++ abiPadRightWord ctx.calldata
  have hbodyLen : bodyBytes.length = (3 + nw) * 32 := by simp [bodyBytes, List.length_append, w32_len, abiPadRightWord, abiPaddingLength, SolidCore.Solidity.Source.wordBytes, nw]; omega
  obtain ⟨m4, bs6, hpWrap, hinvWrap, h51, h52, hobsWrap, hkeep6⟩ := exec_amConsumePayload_wrap (oracle := oracle) (fields := fields) (st := st5)
    (v36 := "_verity_slice_tmp_36") (v46 := "_verity_slice_tmp_46") (v47 := "_verity_slice_tmp_47") (v48 := "_verity_slice_tmp_48")
    (v49 := "_verity_slice_tmp_49") (v50 := "_verity_slice_tmp_50") (v51 := "_verity_slice_tmp_51") (v52 := "_verity_slice_tmp_52")
    (fp0 := fp) (k := 3 + nw) (bodyBytes := bodyBytes) (coherent_install _ _)
    (by simpa [st5, Verity.ContractState.installPhysicalMemory, show fp + (3 + nw) * 32 = fp + 96 + nw * 32 by omega] using hinvP3)
    (by omega) (by omega) (by rw [hkeep5 _ (by decide), h36_4]) hbodyLen (ozModel_delPayload_obs hobsP1 hobsP2 hobsP3 hfrP2 hfrP3 (by omega)) (by decide)
  refine ⟨bs6, m4, ?_, by rw [hkeep6 _ (by decide), hkeep5 _ (by decide), h35_4],
    by simpa [ptr, show fp + (3 + nw) * 32 + 28 = fp + 96 + nw * 32 + 28 by omega] using h51, h52,
    by rw [hkeep6 _ (by decide), hkeep5 _ (by decide), hslot4],
    fun x hx => by rw [hkeep6 x (not_mem_of_not_ozModTemp hx), hkeep5 x (not_mem_of_not_ozModTemp hx), hkp4 x hx],
    by simpa [ptr, consumePayloadBytes, bodyBytes, List.append_assoc, show fp + (3 + nw) * 32 + 28 = fp + 96 + nw * 32 + 28 by omega] using hobsWrap, by omega,
    by simpa [show fp + 224 + 64 * nw = fp + (3 + nw) * 32 + 32 + (3 + nw) * 32 by omega] using hinvWrap⟩
  have ha : ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2 ++ ozModDelPayloadBody ++ ozModDelPayloadWrap =
      (ozModDelSet1 rawField ++ ozModDelAuthRead amSlot rawField ++ ozModDelPayload1 ++ ozModDelPayload2) ++ (ozModDelPayloadBody ++ ozModDelPayloadWrap) := by simp only [List.append_assoc]
  rw [ha, execStmtList_append_continue _ hhead]; unfold ozModDelPayloadBody ozModDelPayloadWrap
  rw [execStmtList_append_continue _ hpBody]; simpa [st5, st4, Verity.ContractState.installPhysicalMemory] using hpWrap

/-- Clears `_consumingSchedule` (bit 160 of `amSlot`) back to `0`. -/
theorem ozModel_delClear0 {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {amSlot : Nat} {rawField : String} (hamLt : amSlot < 2 ^ 256) (hraw : RawField fields rawField)
    (hslot : lookupValue st.bindings "raw_slot" = amSlot) :
    let w2 := st.world.writePhysicalSlots [amSlot]
      (Verity.Core.Uint256.ofNat (wordReplaceBitRange 160 8 (st.world.storageWords (.slot amSlot)).val 0))
    ∃ bs, execStmtList oracle fields st (ozModDelClear0 rawField) = .continue { st with bindings := bs, world := w2 } ∧
      (∀ x, isOzModTemp x = false → lookupValue bs x = lookupValue st.bindings x) := by
  intro w2
  set st1 : DenoteState := { st with bindings := bindValue st.bindings "_verity_slice_tmp_55" 0 }
  have hslot1 : lookupValue st1.bindings "raw_slot" = amSlot := by
    simp only [st1]; rw [lookupValue_bindValue_other _ _ (by decide), hslot]
  have hrmw := exec_packedLaneRMW (oracle := oracle) (fields := fields) (st := st1)
    (raw := rawField) (old := "_verity_slice_tmp_56") (slotExpr := .localVar "raw_slot")
    (valExpr := .logicalNot (.logicalNot (.localVar "_verity_slice_tmp_55"))) (o := 20) (b := 1)
    (s := amSlot) (v := 0) hraw (by decide) (by decide) (by rw [eval_localVar, hslot1])
    (by rw [eval_localVar, lookupValue_bindValue_other _ _ (by decide), hslot1])
    (by have hlk : lookupValue (bindValue st1.bindings "_verity_slice_tmp_56" (st1.world.storageWords (.slot amSlot)).val)
            "_verity_slice_tmp_55" = 0 := by rw [lookupValue_bindValue_other _ _ (by decide)]; exact lookupValue_bindValue_same _ _ _
        simp [evalExpr, hlk, Denote.boolWord]) hamLt (by decide)
  have hmask160 : laneClear (8 * 20) (8 * 1) =
      115792089237316195423570984636004990333889740523700931696805413995650331181055 := by decide
  refine ⟨bindValue st1.bindings "_verity_slice_tmp_56" (st.world.storageWords (.slot amSlot)).val, ?_, fun x hx => ?_⟩
  · unfold ozModDelClear0; rw [execStmtList_cons, exec_letVar (lit_small (by decide))]; dsimp only
    simpa [hmask160, st1, w2] using hrmw
  · simp only [st1]
    rw [lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx),
      lookupValue_bindValue_other _ _ (ne_of_not_ozModTemp hx)]

end VeritySolidCore.Direct.Bytes
