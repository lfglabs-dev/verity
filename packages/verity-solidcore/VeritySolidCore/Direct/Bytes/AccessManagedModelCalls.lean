import VeritySolidCore.Direct.Bytes.AccessManagedModel

/-!
# OpenZeppelin 5 `AccessManaged` modifier — `canCall` payload & staticcall (`AccessManagedModelCalls`)

Modular, ≤ 45-line model-side execution lemmas for OpenZeppelin 5 `AuthorityUtils.canCallWithDelay`:
- `exec_amCanCallPayload_sel`: alloc 32 + mstore `canCallSelWord`;
- `exec_amCanCallPayload_args`: alloc 96 + mstore `caller`, `self`, `fnSel`;
- `exec_amCanCallPayload_allocZero`: `letVar 100` + alloc 128 + `forEach_zeroFill`;
- `exec_amCanCallPayload_copy4` & `exec_amCanCallPayload_copy96`: the two `forEach_copy` loops
  assembling the 100-byte `canCallPayloadBytes` at `fp + 128`;
- `exec_amCanCallStaticCall_prefix`, `exec_amCanCallStaticCall_fail`, `exec_amCanCallStaticCall_ok`:
  scratch zeroing + `yulMemoryStaticCall` + 2-word decode (`immediate`, `delay`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DenoteMemory
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow (execStmtList_cons execStmtList_nil
  execStmtList_append_continue)
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls (lookupValue_bindValue_other
  lookupValue_bindValue_same)
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-- Helper: `mstore (pVar + off) valE`. -/
theorem exec_mstore_off {oracle : DenoteOracle} {fields : List Field} (st : DenoteState)
    {pVar : String} {off val : Nat} {valE : MExpr} {p : Nat}
    (hp : lookupValue st.bindings pVar = p) (hv : evalExpr oracle fields st valE = some val)
    (hsum : p + off < 2 ^ 256) :
    execStmt oracle fields st (.mstore (.add (.localVar pVar) (.literal off)) valE) =
      .continue { st with
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord (p + off) (valueWord (Verity.Core.Uint256.ofNat val))) } := by
  have ha : evalExpr oracle fields st (.add (.localVar pVar) (.literal off)) = some (p + off) := by
    rw [eval_add (eval_localVar _) (lit_small (by omega)), hp, u_add hsum]
  exact exec_mstore ha hv

/-- Writing a word at `a ≥ 96` preserves `MemAllocInv` at `fp`. -/
theorem memAllocInv_writeWord_ge96 {m : Memory} {fp a v : Nat}
    (hinv : MemAllocInv m fp) (ha : 96 ≤ a) :
    MemAllocInv (m.writeWord a (valueWord (Verity.Core.Uint256.ofNat v))) fp :=
  memAllocInv_congr (fun x h1 h2 => Memory.readByte_writeWord_outside m a _ x (Or.inl (by omega))) hinv

/-- Evaluating `caller & addrMask` yields `st.world.sender.val`. -/
theorem eval_caller_masked (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    evalExpr oracle fields st (.bitAnd .caller (.literal addrMask)) = some st.world.sender.val := by
  have h160 : st.world.sender.val < 2 ^ 160 := st.world.sender.isLt
  have hmask : addrMask = 2 ^ 160 - 1 := by decide
  rw [eval_bitAnd (by rfl) (lit_small (by unfold addrMask; norm_num)),
    uint256_and_val (by omega) (by unfold addrMask; norm_num),
    hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]

/-- Evaluating `contractAddress & addrMask` yields `st.world.thisAddress.val`. -/
theorem eval_self_masked (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    evalExpr oracle fields st (.bitAnd .contractAddress (.literal addrMask)) =
      some st.world.thisAddress.val := by
  have h160 : st.world.thisAddress.val < 2 ^ 160 := st.world.thisAddress.isLt
  have hmask : addrMask = 2 ^ 160 - 1 := by decide
  rw [eval_bitAnd (by rfl) (lit_small (by unfold addrMask; norm_num)),
    uint256_and_val (by omega) (by unfold addrMask; norm_num),
    hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]

/-! ## Phase (c): 100-byte `canCall` payload construction (modular sub-steps) -/

/-- Step (c1): allocate 32 bytes at `fp` and store `canCallSelWord`. -/
theorem exec_amCanCallPayload_sel {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v13 v14 : String} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) (hfp : fp + 32 < 2 ^ 64) (hne : v13 ≠ v14) :
    ∃ m1, execStmtList oracle fields st
        (allocBlock v13 v14 (.literal 32) ++
         [.mstore (.add (.localVar v13) (.literal 0)) (.literal canCallSelWord)]) =
        .continue { st with
          world := st.world.installPhysicalMemory m1
          bindings := bindValue (bindValue st.bindings v13 fp) v14 (fp + 32) } ∧
      MemAllocInv m1 (fp + 32) ∧
      BytesObs m1 fp (wordToBytesBE 4 canCallSel) ∧
      (∀ x, 96 ≤ x → x < fp → m1.readByte x = st.world.byteMemory.readByte x) := by
  obtain ⟨ha1, _, hinv1, hfr1⟩ := exec_allocBlock (oracle := oracle) (fields := fields)
    (p := v13) (q := v14) hcoh hinv hne (lit_small (n := 32) (by norm_num)) hfp
  set st1 : DenoteState := { st with
    world := st.world.installPhysicalMemory
      (st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + 32))))
    bindings := bindValue (bindValue st.bindings v13 fp) v14 (fp + 32) }
  have h13 : lookupValue st1.bindings v13 = fp := by
    rw [lookupValue_bindValue_other _ _ hne, lookupValue_bindValue_same]
  have hm0 := exec_mstore_off (oracle := oracle) (fields := fields) st1 (pVar := v13) (off := 0)
    (val := canCallSelWord) h13 (lit_small (by unfold canCallSelWord; norm_num)) (by omega)
  refine ⟨st1.world.byteMemory.writeWord (fp + 0) (valueWord (Verity.Core.Uint256.ofNat canCallSelWord)),
    ?_, memAllocInv_writeWord_ge96 hinv1 (by have := hinv.ge_init; omega), ?_, ?_⟩
  · rw [execStmtList_append_continue _ ha1, execStmtList_cons, hm0]; rfl
  · have hsel4 : w32 canCallSelWord = wordToBytesBE 4 canCallSel ++ List.replicate 28 0 := by
      have : canCallSelWord = canCallSel * 2 ^ 224 := by unfold canCallSelWord canCallSel; norm_num
      rw [this, w32_shift224]
    have hw := bytesObs_writeWord st1.world.byteMemory (fp + 0) canCallSelWord
      (by unfold canCallSelWord; norm_num)
    rw [hsel4, Nat.add_zero] at hw
    have ht4 : (wordToBytesBE 4 canCallSel ++ List.replicate 28 0).take 4 = wordToBytesBE 4 canCallSel := by
      rw [List.take_append_of_le_length (by rw [length_wordToBytesBE]),
        List.take_of_length_le (by rw [length_wordToBytesBE])]
    have h4 := bytesObs_take 4 hw; rwa [ht4] at h4
  · intro x hx96 hxfp
    rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega)), hfr1 x (Or.inr hx96)]

/-- `installPhysicalMemory` helper equations to prevent nested-install blowup. -/
private theorem install_idem (w : Verity.ContractState) (m1 m2 : Memory) :
    (w.installPhysicalMemory m1).installPhysicalMemory m2 = w.installPhysicalMemory m2 := rfl
private theorem install_bm (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).byteMemory = m := rfl
private theorem install_sender (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).sender = w.sender := rfl
private theorem install_thisAddr (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).thisAddress = w.thisAddress := rfl

/-- Three consecutive 32-byte word writes at `p`, `p + 32`, `p + 64` observe `w32 a ++ w32 b ++ w32 c`. -/
theorem bytesObs_write3Words (m0 : Memory) (p a b c : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hc : c < 2 ^ 256) :
    let m1 := m0.writeWord p (valueWord (Verity.Core.Uint256.ofNat a))
    let m2 := m1.writeWord (p + 32) (valueWord (Verity.Core.Uint256.ofNat b))
    let m3 := m2.writeWord (p + 64) (valueWord (Verity.Core.Uint256.ofNat c))
    BytesObs m3 p (w32 a ++ w32 b ++ w32 c) := by
  intro m1 m2 m3
  have ho1 : BytesObs m3 p (w32 a) := bytesObs_congr
    (fun k hk => by
      rw [length_w32] at hk
      have h1 := Memory.readByte_writeWord_outside m2 (p + 64) (valueWord (Verity.Core.Uint256.ofNat c)) (p + k) (Or.inl (by omega))
      have h2 := Memory.readByte_writeWord_outside m1 (p + 32) (valueWord (Verity.Core.Uint256.ofNat b)) (p + k) (Or.inl (by omega))
      exact congrArg Fin.val (h1.trans h2))
    (bytesObs_writeWord m0 p a ha)
  have ho2 : BytesObs m3 (p + 32) (w32 b) := bytesObs_congr
    (fun k hk => by
      rw [length_w32] at hk
      exact congrArg Fin.val (Memory.readByte_writeWord_outside m2 (p + 64)
        (valueWord (Verity.Core.Uint256.ofNat c)) (p + 32 + k) (Or.inl (by omega))))
    (bytesObs_writeWord m1 (p + 32) b hb)
  have ho3 : BytesObs m3 (p + 64) (w32 c) := bytesObs_writeWord m2 (p + 64) c hc
  have h12 : BytesObs m3 p (w32 a ++ w32 b) :=
    bytesObs_append ho1 (by rw [length_w32]; exact ho2)
  have hlen12 : (w32 a ++ w32 b).length = 64 := by rw [List.length_append, length_w32, length_w32]
  exact bytesObs_append h12 (by rw [hlen12]; exact ho3)

/-- Step (c2): allocate 96 bytes at `fp + 32` and store `caller`, `self`, `fnSel & bytes4Mask`. -/
theorem exec_amCanCallPayload_args {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {fnSelVar v15 v16 : String} {fp sel : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory (fp + 32)) (hfp : fp + 128 < 2 ^ 64)
    (hsel : sel < 2 ^ 32) (hfn : lookupValue st.bindings fnSelVar = sel * 2 ^ 224)
    (hne : v15 ≠ v16) (hfn15 : fnSelVar ≠ v15) (hfn16 : fnSelVar ≠ v16) :
    ∃ m2, execStmtList oracle fields st
        (allocBlock v15 v16 (.literal 96) ++
         [.mstore (.add (.localVar v15) (.literal 0)) (.bitAnd .caller (.literal addrMask)),
          .mstore (.add (.localVar v15) (.literal 32)) (.bitAnd .contractAddress (.literal addrMask)),
          .mstore (.add (.localVar v15) (.literal 64)) (.bitAnd (.localVar fnSelVar) (.literal bytes4Mask))]) =
        .continue { st with world := st.world.installPhysicalMemory m2,
                            bindings := bindValue (bindValue st.bindings v15 (fp + 32)) v16 (fp + 128) } ∧
      MemAllocInv m2 (fp + 128) ∧
      BytesObs m2 (fp + 32) (w32 st.world.sender.val ++ w32 st.world.thisAddress.val ++ (wordToBytesBE 4 sel ++ List.replicate 28 0)) ∧
      (∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = st.world.byteMemory.readByte x) := by
  obtain ⟨ha2, _, hinv2, hfr2⟩ := exec_allocBlock (oracle := oracle) (fields := fields)
    (p := v15) (q := v16) hcoh hinv hne (lit_small (n := 96) (by norm_num)) (by omega)
  set m20 := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + 32 + 96)))
  set b2 := bindValue (bindValue st.bindings v15 (fp + 32)) v16 (fp + 32 + 96)
  set st1 : DenoteState := { st with world := st.world.installPhysicalMemory m20, bindings := b2 }
  have h15 : lookupValue b2 v15 = fp + 32 := by rw [lookupValue_bindValue_other _ _ hne, lookupValue_bindValue_same]
  set m2a := m20.writeWord (fp + 32) (valueWord (Verity.Core.Uint256.ofNat st.world.sender.val))
  set st2 : DenoteState := { st with world := st.world.installPhysicalMemory m2a, bindings := b2 }
  have hm1 : execStmt oracle fields st1 (.mstore (.add (.localVar v15) (.literal 0)) (.bitAnd .caller (.literal addrMask))) = .continue st2 := by
    simpa only [st1, st2, m2a, install_idem, install_bm, install_sender, Nat.add_zero] using
      exec_mstore_off (oracle := oracle) (fields := fields) st1 (pVar := v15) (off := 0) h15 (eval_caller_masked _ _ st1) (by omega)
  set m2b := m2a.writeWord (fp + 32 + 32) (valueWord (Verity.Core.Uint256.ofNat st.world.thisAddress.val))
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m2b, bindings := b2 }
  have hm2 : execStmt oracle fields st2 (.mstore (.add (.localVar v15) (.literal 32)) (.bitAnd .contractAddress (.literal addrMask))) = .continue st3 := by
    simpa only [st2, st3, m2b, install_idem, install_bm, install_thisAddr] using
      exec_mstore_off (oracle := oracle) (fields := fields) st2 (pVar := v15) (off := 32) h15 (eval_self_masked _ _ st2) (by omega)
  have hselE : evalExpr oracle fields st3 (.bitAnd (.localVar fnSelVar) (.literal bytes4Mask)) = some (sel * 2 ^ 224) := by
    rw [eval_bitAnd (eval_localVar _) (lit_small (by unfold bytes4Mask; norm_num)),
      lookupValue_bindValue_other _ _ hfn16, lookupValue_bindValue_other _ _ hfn15, hfn,
      uint256_and_val (by omega) (by unfold bytes4Mask; norm_num)]
    simpa [bytes4Mask] using selector_mask sel 0 hsel (by decide)
  set m2c := m2b.writeWord (fp + 32 + 64) (valueWord (Verity.Core.Uint256.ofNat (sel * 2 ^ 224)))
  have hm3 : execStmt oracle fields st3 (.mstore (.add (.localVar v15) (.literal 64)) (.bitAnd (.localVar fnSelVar) (.literal bytes4Mask))) =
      .continue { st with world := st.world.installPhysicalMemory m2c, bindings := b2 } := by
    simpa only [st3, m2c, install_idem, install_bm] using exec_mstore_off (oracle := oracle) (fields := fields) st3 (pVar := v15) (off := 64) h15 hselE (by omega)
  have h96 : 96 ≤ fp + 32 := by have := hinv.ge_init; omega
  have h160s : st.world.sender.val < 2 ^ 160 := st.world.sender.isLt
  have h160t : st.world.thisAddress.val < 2 ^ 160 := st.world.thisAddress.isLt
  refine ⟨m2c, by rw [execStmtList_append_continue _ ha2, execStmtList_cons, hm1]; dsimp only; rw [execStmtList_cons, hm2]; dsimp only; rw [execStmtList_cons, hm3]; rfl,
    memAllocInv_writeWord_ge96 (memAllocInv_writeWord_ge96 (memAllocInv_writeWord_ge96 (by rw [show fp + 128 = fp + 32 + 96 by omega]; exact hinv2) h96) (by omega)) (by omega),
    by have h3 := bytesObs_write3Words m20 (fp + 32) st.world.sender.val st.world.thisAddress.val (sel * 2 ^ 224) (by omega) (by omega) (by omega); rwa [w32_shift224 sel] at h3,
    fun x hx96 hxlt => by rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega)), Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega)), Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega))]; exact hfr2 x (Or.inr hx96)⟩

/-- Step (c3): `letVar v17 100`, alloc 128 at `fp + 128`, and zero-fill 4 words. -/
theorem exec_amCanCallPayload_allocZero {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v17 v18 v19 v20 : String} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory (fp + 128)) (hfp : fp + 256 < 2 ^ 64)
    (hnd : [v17, v18, v19, v20].Nodup) :
    ∃ bs3 m3, execStmtList oracle fields st
        ([.letVar v17 (.literal 100)] ++
         allocBlock v18 v19 (.mul (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) (.literal 32)) ++
         [.forEach v20 (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) (zeroFillBody v20 v18)]) =
        .continue { st with world := st.world.installPhysicalMemory m3, bindings := bs3 } ∧
      MemAllocInv m3 (fp + 256) ∧ lookupValue bs3 v17 = 100 ∧ lookupValue bs3 v18 = fp + 128 ∧
      (∀ x, (m3.readByte x).val = if fp + 128 ≤ x ∧ x < fp + 256 then 0
        else if 64 ≤ x ∧ x < 96 then (m3.readByte x).val else (st.world.byteMemory.readByte x).val) ∧
      (∀ y, y ∉ [v17, v18, v19, v20] → lookupValue bs3 y = lookupValue st.bindings y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have h17l : execStmt oracle fields st (.letVar v17 (.literal 100)) = .continue { st with bindings := bindValue st.bindings v17 100 } :=
    exec_letVar (lit_small (n := 100) (by norm_num))
  set st1 : DenoteState := { st with bindings := bindValue st.bindings v17 100 }
  have hsz : evalExpr oracle fields { st1 with bindings := bindValue st1.bindings v18 (fp + 128) }
      (.mul (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) (.literal 32)) = some 128 := by
    have h1 : evalExpr oracle fields { st1 with bindings := bindValue st1.bindings v18 (fp + 128) } (.localVar v17) = some 100 := by
      rw [eval_localVar, lookupValue_bindValue_other _ _ hnd.1.1, lookupValue_bindValue_same]
    rw [eval_mul (eval_div (eval_add h1 (lit_small (by norm_num))) (lit_small (by norm_num))) (lit_small (by norm_num))]; rfl
  obtain ⟨hal, hcoh2, hinv2, hfr2⟩ := exec_allocBlock (oracle := oracle) (fields := fields) (st := st1) (p := v18) (q := v19) hcoh hinv hnd.2.1.1 hsz (by omega)
  set st2 : DenoteState :=
    { st1 with
      world := st1.world.installPhysicalMemory (st1.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + 128 + 128))))
      bindings := bindValue (bindValue st1.bindings v18 (fp + 128)) v19 (fp + 128 + 128) }
  have h17_2 : lookupValue st2.bindings v17 = 100 := by
    rw [lookupValue_bindValue_other _ _ hnd.1.2.1, lookupValue_bindValue_other _ _ hnd.1.1, lookupValue_bindValue_same]
  have h18_2 : lookupValue st2.bindings v18 = fp + 128 := by rw [lookupValue_bindValue_other _ _ hnd.2.1.1, lookupValue_bindValue_same]
  have hzfCnt : evalExpr oracle fields st2 (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) = some 4 := by
    rw [eval_div (eval_add (by rw [eval_localVar, h17_2]) (lit_small (by norm_num))) (lit_small (by norm_num))]; rfl
  obtain ⟨bs3, hzf, hbs3, hzfMem⟩ := forEach_zeroFill (oracle := oracle) (fields := fields) st2 hcoh2 hzfCnt h18_2 (by omega) hnd.2.1.2
  refine ⟨bs3, zeroFillMem st2.world.byteMemory (fp + 128) 4, ?_, ?_, by rw [hbs3 _ hnd.1.2.2, h17_2], by rw [hbs3 _ hnd.2.1.2, h18_2], ?_, ?_⟩
  · simp only [List.cons_append]; rw [execStmtList_cons, h17l]; dsimp only; rw [List.nil_append, execStmtList_append_continue _ hal, execStmtList_cons, hzf]; rfl
  · have h96 := hinv.ge_init; simpa [Nat.add_assoc] using memAllocInv_congr (fun x h1 h2 => Fin.ext (by rw [hzfMem, if_neg (by omega)])) hinv2
  · intro x; rw [hzfMem]; split; · rfl
    · split; · rfl
      · rename_i h1 h2; rw [hfr2 x (by omega)]
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [hbs3 _ hy.2.2.2, lookupValue_bindValue_other _ _ hy.2.2.1, lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

/-- Step (c4): `letVar v21 0`, copy 4 bytes from `v13` (`fp`) to `v18 + 0`, `assignVar v21 (v21 + 4)`. -/
theorem exec_amCanCallPayload_copy4 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v13 v18 v21 v22 v23 v24 : String} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hfp : fp + 256 < 2 ^ 64)
    (h13 : lookupValue st.bindings v13 = fp) (h18 : lookupValue st.bindings v18 = fp + 128)
    (hz : ∀ t, t < 4 → (st.world.byteMemory.readByte (fp + 128 + t)).val = 0)
    (hnd : [v13, v18, v21, v22, v23, v24].Nodup) :
    ∃ bs m, execStmtList oracle fields st
        [.letVar v21 (.literal 0),
         .forEach v22 (.literal 4) (cpBody v22 v23 v24 v13 v18 (.localVar v21)),
         .assignVar v21 (.add (.localVar v21) (.literal 4))] =
        .continue { st with world := st.world.installPhysicalMemory m, bindings := bs } ∧
      lookupValue bs v21 = 4 ∧
      (∀ x, (m.readByte x).val = if fp + 128 ≤ x ∧ x < fp + 132
        then (st.world.byteMemory.readByte (fp + (x - (fp + 128)))).val
        else (st.world.byteMemory.readByte x).val) ∧
      (∀ y, y ∉ [v21, v22, v23, v24] → lookupValue bs y = lookupValue st.bindings y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have h3l : execStmt oracle fields st (.letVar v21 (.literal 0)) =
      .continue { st with bindings := bindValue st.bindings v21 0 } :=
    exec_letVar (lit_small (n := 0) (by norm_num))
  set st4 : DenoteState := { st with bindings := bindValue st.bindings v21 0 }
  obtain ⟨bs5, hcp1, hbs5, hcp1Mem⟩ := forEach_copy (oracle := oracle) (fields := fields)
    st4 hcoh (lit_small (n := 4) (by norm_num))
    (by rw [lookupValue_bindValue_other _ _ hnd.1.2.1, h13])
    (by rw [lookupValue_bindValue_other _ _ hnd.2.1.1, h18])
    (o := 0) (fun s' hs' => by rw [eval_localVar, hs' _ hnd.2.2.1.1 hnd.2.2.1.2.1 hnd.2.2.1.2.2,
      lookupValue_bindValue_same])
    (Ne.symm hnd.2.2.2.2.1) hnd.2.2.2.1.1 hnd.2.2.2.1.2 hnd.2.1.2.2.1
    ⟨hnd.1.2.2.1, hnd.1.2.2.2.1, hnd.1.2.2.2.2⟩ ⟨hnd.2.1.2.1, hnd.2.1.2.2.2⟩
    (by omega) (by simpa using hz) (fun t u ht hu => by omega)
  set st5 : DenoteState := { st4 with
    bindings := bs5
    world := st4.world.installPhysicalMemory (cpMem st4.world.byteMemory fp (fp + 128) 0 4) }
  have h21_5 : lookupValue st5.bindings v21 = 0 := by
    rw [hbs5 _ hnd.2.2.1.1 hnd.2.2.1.2.1 hnd.2.2.1.2.2, lookupValue_bindValue_same]
  have ha21 : execStmt oracle fields st5 (.assignVar v21 (.add (.localVar v21) (.literal 4))) =
      .continue { st5 with bindings := bindValue bs5 v21 4 } :=
    exec_assignVar (by rw [eval_add (eval_localVar _) (lit_small (by norm_num)), h21_5]; rfl)
  refine ⟨bindValue bs5 v21 4, _, ?_, lookupValue_bindValue_same _ _ _, by simpa using hcp1Mem, ?_⟩
  · rw [execStmtList_cons, h3l]; dsimp only; rw [execStmtList_cons, hcp1]; dsimp only
    rw [execStmtList_cons, ha21]; rfl
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [lookupValue_bindValue_other _ _ hy.1, hbs5 _ hy.2.1 hy.2.2.1 hy.2.2.2,
      lookupValue_bindValue_other _ _ hy.1]

/-- Step (c5): copy 96 bytes from `v15` (`fp + 32`) to `v18 + 4`, `assignVar v21 (v21 + 96)`,
    and bind `data1Var := v18`, `len1Var := v17`. -/
theorem exec_amCanCallPayload_copy96 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v15 v17 v18 v21 v25 v26 v27 data1Var len1Var : String} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world) (hfp : fp + 256 < 2 ^ 64)
    (h15 : lookupValue st.bindings v15 = fp + 32) (h17 : lookupValue st.bindings v17 = 100)
    (h18 : lookupValue st.bindings v18 = fp + 128) (h21 : lookupValue st.bindings v21 = 4)
    (hz : ∀ t, t < 96 → (st.world.byteMemory.readByte (fp + 132 + t)).val = 0)
    (hnd : [v15, v17, v18, v21, v25, v26, v27, data1Var, len1Var].Nodup) :
    ∃ bs m, execStmtList oracle fields st
        [.forEach v25 (.literal 96) (cpBody v25 v26 v27 v15 v18 (.localVar v21)),
         .assignVar v21 (.add (.localVar v21) (.literal 96)),
         .letVar data1Var (.localVar v18), .letVar len1Var (.localVar v17)] =
        .continue { st with world := st.world.installPhysicalMemory m, bindings := bs } ∧
      lookupValue bs data1Var = fp + 128 ∧ lookupValue bs len1Var = 100 ∧
      (∀ x, (m.readByte x).val = if fp + 132 ≤ x ∧ x < fp + 228
        then (st.world.byteMemory.readByte (fp + 32 + (x - (fp + 132)))).val
        else (st.world.byteMemory.readByte x).val) ∧
      (∀ y, y ∉ [v21, v25, v26, v27, data1Var, len1Var] → lookupValue bs y = lookupValue st.bindings y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨bs7, hcp2, hbs7, hcp2Mem⟩ := forEach_copy (oracle := oracle) (fields := fields)
    st hcoh (lit_small (n := 96) (by norm_num)) h15 h18
    (o := 4) (fun s' hs' => by rw [eval_localVar, hs' _ hnd.2.2.2.1.1 hnd.2.2.2.1.2.1 hnd.2.2.2.1.2.2.1, h21])
    (Ne.symm hnd.2.2.2.2.2.1.1) hnd.2.2.2.2.1.1 hnd.2.2.2.2.1.2.1 hnd.2.2.1.2.2.1
    ⟨hnd.1.2.2.2.1, hnd.1.2.2.2.2.1, hnd.1.2.2.2.2.2.1⟩ ⟨hnd.2.2.1.2.1, hnd.2.2.1.2.2.2.1⟩
    (by omega) (by simpa [Nat.add_assoc] using hz) (fun t u ht hu => by omega)
  set st7 : DenoteState := { st with bindings := bs7, world := st.world.installPhysicalMemory (cpMem st.world.byteMemory (fp + 32) (fp + 128) 4 96) }
  have h21_7 : lookupValue st7.bindings v21 = 4 := by rw [hbs7 _ hnd.2.2.2.1.1 hnd.2.2.2.1.2.1 hnd.2.2.2.1.2.2.1, h21]
  have ha21' : execStmt oracle fields st7 (.assignVar v21 (.add (.localVar v21) (.literal 96))) = .continue { st7 with bindings := bindValue bs7 v21 100 } :=
    exec_assignVar (by rw [eval_add (eval_localVar _) (lit_small (by norm_num)), h21_7]; rfl)
  set st8 : DenoteState := { st7 with bindings := bindValue bs7 v21 100 }
  have h18_8 : lookupValue st8.bindings v18 = fp + 128 := by rw [lookupValue_bindValue_other _ _ hnd.2.2.1.1, hbs7 _ hnd.2.2.1.2.1 hnd.2.2.1.2.2.1 hnd.2.2.1.2.2.2.1, h18]
  have h17_8 : lookupValue st8.bindings v17 = 100 := by rw [lookupValue_bindValue_other _ _ hnd.2.1.2.1, hbs7 _ hnd.2.1.2.2.1 hnd.2.1.2.2.2.1 hnd.2.1.2.2.2.2.1, h17]
  have hd1 : execStmt oracle fields st8 (.letVar data1Var (.localVar v18)) = .continue { st8 with bindings := bindValue st8.bindings data1Var (fp + 128) } :=
    exec_letVar (by rw [eval_localVar, h18_8])
  set st9 : DenoteState := { st8 with bindings := bindValue st8.bindings data1Var (fp + 128) }
  have hl1 : execStmt oracle fields st9 (.letVar len1Var (.localVar v17)) = .continue { st9 with bindings := bindValue st9.bindings len1Var 100 } :=
    exec_letVar (by rw [eval_localVar, lookupValue_bindValue_other _ _ hnd.2.1.2.2.2.2.2.1, h17_8])
  refine ⟨bindValue st9.bindings len1Var 100, _, ?_,
    by rw [lookupValue_bindValue_other _ _ hnd.2.2.2.2.2.2.2.1, lookupValue_bindValue_same],
    lookupValue_bindValue_same _ _ _, by simpa [Nat.add_assoc] using hcp2Mem, ?_⟩
  · rw [execStmtList_cons, hcp2]; dsimp only; rw [execStmtList_cons, ha21']; dsimp only; rw [execStmtList_cons, hd1]; dsimp only; rw [execStmtList_cons, hl1]; rfl
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [lookupValue_bindValue_other _ _ hy.2.2.2.2.2, lookupValue_bindValue_other _ _ hy.2.2.2.2.1, lookupValue_bindValue_other _ _ hy.1, hbs7 _ hy.2.1 hy.2.2.1 hy.2.2.2.1]

/-! ## Phase (d): `canCall` staticcall + 2-word decode -/

/-- Step (d1): zero scratch `[0, 64)` and execute `yulMemoryStaticCall`. -/
theorem exec_amCanCallStaticCall_prefix {oracle : DenoteOracle} {fields : List Field}
    {st : DenoteState} {authVar data1Var len1Var okVar : String}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas auth p : Nat} {req : ByteExternalCall.Request}
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hauth : lookupValue st.bindings authVar = auth)
    (hdata1 : lookupValue st.bindings data1Var = p) (hlen1 : lookupValue st.bindings len1Var = 100)
    (hp96 : 96 ≤ p) (hlim : p + 100 ≤ yulMemoryCallRangeLimit)
    (hreq : req =
      { kind := .staticcall, caller := st.world.thisAddress.val, target := auth % 2 ^ 160, value := 0, gas := gas,
        calldata := (List.range 100).map fun i => UInt8.ofNat (st.world.physicalByte (p + i)).val })
    (hacc : A.accepts req ((st.world.writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0) = true) :
    let w0 := (st.world.writePhysicalMemoryValue 0 0).writePhysicalMemoryValue 32 0
    let obs := ByteExternalCall.execute A req w0
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (Nat.min 64 obs.returndata.length)
    let w' : Verity.ContractState := { w1 with rawReturndata := some obs.returndata }
    execStmtList oracle fields st
      [.mstore (.literal 0) (.literal 0), .mstore (.literal 32) (.literal 0),
       .ecm (Compiler.ECM.YulMemoryCall.module true okVar) [.localVar authVar, .localVar data1Var, .localVar len1Var, .literal 0, .literal 64]] =
      .continue { st with world := w', bindings := bindValue st.bindings okVar (if obs.success then 1 else 0),
                          byteCallAccesses := st.byteCallAccesses ++ obs.touched } := by
  have hm0 := exec_mstore (oracle := oracle) (fields := fields) (d := st) (lit_small (n := 0) (by norm_num)) (lit_small (n := 0) (by norm_num))
  set st1 : DenoteState := { st with world := st.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat 0) }
  have hm32 := exec_mstore (oracle := oracle) (fields := fields) (d := st1) (lit_small (n := 32) (by norm_num)) (lit_small (n := 0) (by norm_num))
  set st2 : DenoteState := { st with world := (st.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat 0)).writePhysicalMemoryValue 32 (Verity.Core.Uint256.ofNat 0) }
  have hargs : evalExprList oracle fields st2 [.localVar authVar, .localVar data1Var, .localVar len1Var, .literal 0, .literal 64] = some [auth, p, 100, 0, 64] := by
    simp [evalExprList, eval_localVar, st2, hauth, hdata1, hlen1, lit_small (n := 0) (by norm_num), lit_small (n := 64) (by norm_num)]
  have hreq' : req =
      { kind := .staticcall, caller := st2.world.thisAddress.val, target := auth % 2 ^ 160, value := 0, gas := gas,
        calldata := (List.range 100).map fun i => UInt8.ofNat (st2.world.physicalByte (p + i)).val } := by
    rw [hreq]; congr 1; apply List.map_congr_left; intro i _
    simp only [st2, Verity.ContractState.physicalByte, Verity.ContractState.writePhysicalMemoryValue,
      Verity.ContractState.writePhysicalMemoryWord, Verity.ContractState.installPhysicalMemory]
    rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inr (by omega)), Memory.readByte_writeWord_outside _ _ _ _ (Or.inr (by omega))]
  have hecm := executeByteYulMemoryCall_ok (oracle := oracle) (fields := fields) (st := st2)
    (isStatic := true) (resultVar := okVar) hA hG hargs (Or.inr hlim) (Or.inr (by decide)) req hreq' hacc
  rw [execStmtList_cons, hm0]; dsimp only; rw [execStmtList_cons, hm32]; dsimp only; rw [execStmtList_cons]
  have hecmS : execStmt oracle fields st2 (.ecm (Compiler.ECM.YulMemoryCall.module true okVar)
        [.localVar authVar, .localVar data1Var, .localVar len1Var, .literal 0, .literal 64]) =
      .continue { st2 with
        world := let obs := ByteExternalCall.execute A req st2.world; { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 (Nat.min 64 obs.returndata.length) with rawReturndata := some obs.returndata }
        bindings := bindValue st2.bindings okVar (if (ByteExternalCall.execute A req st2.world).success then 1 else 0)
        byteCallAccesses := st2.byteCallAccesses ++ (ByteExternalCall.execute A req st2.world).touched } := by
    unfold execStmt
    change (match executeByteYulMemoryCall oracle fields st2 (Compiler.ECM.YulMemoryCall.module true okVar) true okVar _ with | .ok (o, _) => o | .error _ => .revert) = _
    rw [hecm]
  rw [hecmS]; rfl

/-- Step (d2a): after `staticcall` returns `ok = 0`, `immediate_1 = 0` and `delay_1 = 0`. -/
theorem exec_amCanCallDecode_fail {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {okVar immVar delayVar imm1Var delay1Var : String}
    (hok : lookupValue st.bindings okVar = 0)
    (himm : lookupValue st.bindings immVar = 0) (hdel : lookupValue st.bindings delayVar = 0)
    (hnd : [okVar, immVar, delayVar, imm1Var, delay1Var].Nodup) :
    ∃ bs, execStmtList oracle fields st
        [.ite (.logicalNot (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0)))
           [.assignVar immVar (.mload (.literal 0)),
            .assignVar delayVar (.mload (.literal 32)),
            .assignVar delayVar (.mul (.localVar delayVar) (.logicalNot (.shr (.literal 32) (.localVar delayVar))))]
           [],
         .letVar imm1Var (.localVar immVar),
         .letVar delay1Var (.localVar delayVar)] = .continue { st with bindings := bs } ∧
      lookupValue bs imm1Var = 0 ∧ lookupValue bs delay1Var = 0 ∧
      (∀ y, y ∉ [imm1Var, delay1Var] → lookupValue bs y = lookupValue st.bindings y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hcond : evalExpr oracle fields st
      (.logicalNot (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0))) = some 0 := by
    have h1 : evalExpr oracle fields st (.bitAnd (.localVar okVar) (.literal 1)) = some 0 := by
      rw [eval_bitAnd (eval_localVar _) (lit_small (by norm_num)), hok]; rfl
    have h2 : evalExpr oracle fields st (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0)) =
        some 1 := by unfold evalExpr; rw [h1, eval_literal]; rfl
    rw [eval_logicalNot h2]; rfl
  rw [execStmtList_cons, exec_ite hcond]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, himm])]; dsimp only
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar,
    lookupValue_bindValue_other _ _ hnd.2.2.1.1, hdel])]; dsimp only; rw [execStmtList_nil]
  refine ⟨_, rfl, by rw [lookupValue_bindValue_other _ _ hnd.2.2.2.1, lookupValue_bindValue_same],
    lookupValue_bindValue_same _ _ _, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  rw [lookupValue_bindValue_other _ _ hy.2, lookupValue_bindValue_other _ _ hy.1]

private theorem eval_delay_mask {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {delayVar : String} {w : Verity.Core.Uint256} (hd : lookupValue st.bindings delayVar = w.val) :
    evalExpr oracle fields st (.mul (.localVar delayVar) (.logicalNot (.shr (.literal 32) (.localVar delayVar)))) =
      some ((w.val * Denote.boolWord (decide (w.val >>> 32 = 0))) % 2 ^ 256) := by
  have hlt : w.val < 2 ^ 256 := w.isLt
  have hshr : evalExpr oracle fields st (.shr (.literal 32) (.localVar delayVar)) = some (w.val >>> 32) := by
    rw [eval_shr (lit_small (by norm_num)) (by rw [eval_localVar, hd])]
    have hq : w.val >>> 32 < 2 ^ 256 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    simp only [Verity.Core.Uint256.shr, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by norm_num : 32 < 2 ^ 256), Nat.mod_eq_of_lt hq]
  rw [eval_mul (by rw [eval_localVar, hd]) (eval_logicalNot hshr)]
  have hbw : Denote.boolWord (decide (w.val >>> 32 = 0)) < 2 ^ 256 := by cases decide (w.val >>> 32 = 0) <;> decide
  simp only [HMul.hMul, Mul.mul, Verity.Core.Uint256.mul, Verity.Core.Uint256.ofNat,
    Verity.Core.Uint256.modulus, Verity.Core.UINT256_MODULUS, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hbw]

/-- Step (d2b): after `staticcall` returns `ok = 1`, `immediate_1 = mload(0)` and
    `delay_1 = (mload(32) * !(mload(32) >>> 32)) % 2 ^ 256`. -/
theorem exec_amCanCallDecode_ok {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {okVar immVar delayVar imm1Var delay1Var : String}
    (hok : lookupValue st.bindings okVar = 1)
    (hnd : [okVar, immVar, delayVar, imm1Var, delay1Var].Nodup) :
    ∃ bs, execStmtList oracle fields st
        [.ite (.logicalNot (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0)))
           [.assignVar immVar (.mload (.literal 0)), .assignVar delayVar (.mload (.literal 32)),
            .assignVar delayVar (.mul (.localVar delayVar) (.logicalNot (.shr (.literal 32) (.localVar delayVar))))] [],
         .letVar imm1Var (.localVar immVar), .letVar delay1Var (.localVar delayVar)] = .continue { st with bindings := bs } ∧
      lookupValue bs imm1Var = (st.world.memory 0).val ∧
      lookupValue bs delay1Var = ((st.world.memory 32).val * Denote.boolWord (decide ((st.world.memory 32).val >>> 32 = 0))) % 2 ^ 256 ∧
      (∀ y, y ∉ [immVar, delayVar, imm1Var, delay1Var] → lookupValue bs y = lookupValue st.bindings y) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hcond : evalExpr oracle fields st (.logicalNot (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0))) = some 1 := by
    have h1 : evalExpr oracle fields st (.bitAnd (.localVar okVar) (.literal 1)) = some 1 := by
      rw [eval_bitAnd (eval_localVar _) (lit_small (by norm_num)), hok]; rfl
    have h2 : evalExpr oracle fields st (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0)) = some 0 := by
      unfold evalExpr; rw [h1, eval_literal]; rfl
    rw [eval_logicalNot h2]; rfl
  rw [execStmtList_cons, exec_ite hcond]; simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte]
  rw [execStmtList_cons, exec_assignVar (eval_mload (lit_small (n := 0) (by norm_num)))]; dsimp only
  rw [execStmtList_cons, exec_assignVar (eval_mload (lit_small (n := 32) (by norm_num)))]; dsimp only
  have hdelCalc := eval_delay_mask (oracle := oracle) (fields := fields)
    (st := { st with bindings := bindValue (bindValue st.bindings immVar (st.world.memory 0).val) delayVar (st.world.memory 32).val })
    (delayVar := delayVar) (w := st.world.memory 32) (lookupValue_bindValue_same _ _ _)
  rw [execStmtList_cons, exec_assignVar hdelCalc]; dsimp only; rw [execStmtList_nil]; dsimp only
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_other _ _ hnd.2.1.1, lookupValue_bindValue_other _ _ hnd.2.1.1, lookupValue_bindValue_same])]; dsimp only
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_other _ _ hnd.2.2.1.1, lookupValue_bindValue_same])]; dsimp only; rw [execStmtList_nil]
  refine ⟨_, rfl, by rw [lookupValue_bindValue_other _ _ hnd.2.2.2.1, lookupValue_bindValue_same], lookupValue_bindValue_same _ _ _, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  rw [lookupValue_bindValue_other _ _ hy.2.2.2, lookupValue_bindValue_other _ _ hy.2.2.1, lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

end VeritySolidCore.Direct.Bytes
