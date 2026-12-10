import VeritySolidCore.Direct.Bytes.AccessManagedDelayedModel

/-!
# OpenZeppelin 5 `AccessManaged` modifier — `consumeScheduledOp` payload assembly

Modular, ≤ 50-line model-side execution lemmas completing the `consumeScheduledOp(caller, data)`
payload construction:
- `bytesObs_zeroFill_copy_pad`: `zeroFillMem` followed by `cpMem` observes `abiPadRightWord cd`.
- `memAllocInv_zeroFill_cpMem`: `zeroFillMem` + `cpMem` at `d ≥ 96` preserves `MemAllocInv`.
- `exec_amConsumePayload_body`: allocates padded `cd` words, zero-fills, and byte-copies `cd`.
- `bytesObs_consumeWrap`: word-copying after `mstore fp2 consumeSel` observes selector ++ body.
- `exec_amConsumePayload_wrap`: wraps the ABI payload with the 4-byte `consumeScheduledOp`
  selector and computes `(inOffset, inSize)`.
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

private theorem install_idem'' (w : Verity.ContractState) (m1 m2 : Memory) :
    (w.installPhysicalMemory m1).installPhysicalMemory m2 = w.installPhysicalMemory m2 := rfl
private theorem install_bm'' (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).byteMemory = m := rfl

private theorem map_normByte_of_bytesObs {m : Memory} {p : Nat} {bs : List Nat}
    (hobs : BytesObs m p bs) : bs.map normByte = bs := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.getElem_map, normByte]
  have hlt : bs[i] < 256 := by rw [← hobs i (by simpa using hi)]; exact (m.readByte (p + i)).isLt
  exact Nat.mod_eq_of_lt hlt

/-- Zero-filling `(cd.length + 31) / 32` words at `d` and byte-copying `cd` produces
    `BytesObs _ d (abiPadRightWord cd)`. -/
theorem bytesObs_zeroFill_copy_pad {m0 : Memory} {s d : Nat} {cd : List Nat}
    (hdisj : s + cd.length ≤ d ∨ d + 32 * ((cd.length + 31) / 32) ≤ s)
    (hobs : BytesObs m0 s cd) :
    BytesObs (cpMem (zeroFillMem m0 d ((cd.length + 31) / 32)) s d 0 cd.length)
      d (abiPadRightWord cd) := by
  set nw := (cd.length + 31) / 32
  set mz := zeroFillMem m0 d nw
  have hobs1 : BytesObs mz s cd := bytesObs_zeroFillMem_frame (by omega) hobs
  have h1 : BytesObs (cpMem mz s d 0 cd.length) d (cd.map normByte) := by
    rw [map_normByte_of_bytesObs hobs]
    have h := bytesObs_cpMem (s := s) (d := d) (o := 0)
      (fun t ht => by show (mz.readByte (d + 0 + t)).val = 0
                      rw [zeroFillMem_readByte, if_pos (by omega)])
      (fun t u ht hu => by omega) hobs1
    simpa [Nat.add_zero] using h
  have hpad : BytesObs (cpMem mz s d 0 cd.length) (d + (cd.map normByte).length)
      (List.replicate ((32 - cd.length % 32) % 32) 0) := by
    intro k hk
    rw [List.length_replicate] at hk
    rw [List.length_map, List.getElem_replicate, cpMem_readByte mz s d 0 cd.length
      (fun t ht => by show (mz.readByte (d + 0 + t)).val = 0
                      rw [zeroFillMem_readByte, if_pos (by omega)])
      (fun t u ht hu => by omega) cd.length (Nat.le_refl _) (d + cd.length + k),
      if_neg (by omega), zeroFillMem_readByte, if_pos (by omega)]
  exact bytesObs_append h1 hpad

/-- Helper: `MemAllocInv` is preserved by `zeroFillMem` and `cpMem` at `d ≥ 96`. -/
theorem memAllocInv_zeroFill_cpMem {m0 : Memory} {fp s d nw n : Nat}
    (hinv : MemAllocInv m0 fp) (hd96 : 96 ≤ d) :
    MemAllocInv (cpMem (zeroFillMem m0 d nw) s d 0 n) fp := by
  set mz := zeroFillMem m0 d nw
  have hnd : ∀ k x, x < 96 → (cpMem mz s d 0 k).readByte x = mz.readByte x := by
    intro k x hx; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [cpMem, setByteW]
      rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega)), ih]
  refine memAllocInv_congr (fun x h1 h2 => ?_) hinv
  rw [hnd n x h2]; apply Fin.ext; rw [zeroFillMem_readByte, if_neg (by omega)]

/-- Step (f2): allocate padded `cd` words at `fp`, zero-fill, and byte-copy `cd`. -/
theorem exec_amConsumePayload_body {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {dataVar lenVar v40 v41 v42 v43 v44 v45 : String} {fp dataPtr : Nat} {cd : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) (hfp : fp + (cd.length + 31) / 32 * 32 < 2 ^ 64)
    (hdata : lookupValue st.bindings dataVar = dataPtr) (hlen : lookupValue st.bindings lenVar = cd.length)
    (hobs : BytesObs st.world.byteMemory dataPtr cd) (hdata96 : 96 ≤ dataPtr) (hdisj : dataPtr + cd.length ≤ fp)
    (hnd : [dataVar, lenVar, v40, v41, v42, v43, v44, v45].Nodup) :
    let nw := (cd.length + 31) / 32
    ∃ m3 bs3, execStmtList oracle fields st
        (allocBlock v40 v41 (.mul (.div (.add (.localVar lenVar) (.literal 31)) (.literal 32)) (.literal 32)) ++
         [.forEach v42 (.div (.add (.localVar lenVar) (.literal 31)) (.literal 32)) (zeroFillBody v42 v40),
          .forEach v43 (.localVar lenVar) (cpBody v43 v44 v45 dataVar v40 (.literal 0))]) =
        .continue { st with world := st.world.installPhysicalMemory m3, bindings := bs3 } ∧
      MemAllocInv m3 (fp + nw * 32) ∧ BytesObs m3 fp (abiPadRightWord cd) ∧
      (∀ x, 96 ≤ x → x < fp → m3.readByte x = st.world.byteMemory.readByte x) ∧
      (∀ y, y ∉ [v40, v41, v42, v43, v44, v45] → lookupValue bs3 y = lookupValue st.bindings y) := by
  intro nw; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hsz : evalExpr oracle fields { st with bindings := bindValue st.bindings v40 fp }
      (.mul (.div (.add (.localVar lenVar) (.literal 31)) (.literal 32)) (.literal 32)) = some (nw * 32) := by
    rw [eval_mul (eval_div (eval_add (eval_localVar _) (lit_small (by norm_num))) (lit_small (by norm_num))) (lit_small (by norm_num)),
      lookupValue_bindValue_other _ _ hnd.2.1.1, hlen, u_add (by omega), u_div (by omega) (by norm_num) (by norm_num), u_mul (by omega) (by omega) (by norm_num)]
  obtain ⟨ha, _, hinv1, hfr1⟩ := exec_allocBlock (oracle := oracle) (fields := fields) (p := v40) (q := v41) hcoh hinv hnd.2.2.1.1 hsz hfp
  set m1 := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + nw * 32)))
  set b1 := bindValue (bindValue st.bindings v40 fp) v41 (fp + nw * 32)
  set st1 : DenoteState := { st with world := st.world.installPhysicalMemory m1, bindings := b1 }
  have h96 : 96 ≤ fp := by have := hinv.ge_init; omega
  have hlen1 : lookupValue b1 lenVar = cd.length := by rw [lookupValue_bindValue_other _ _ hnd.2.1.2.1, lookupValue_bindValue_other _ _ hnd.2.1.1, hlen]
  have hdata1 : lookupValue b1 dataVar = dataPtr := by rw [lookupValue_bindValue_other _ _ hnd.1.2.2.1, lookupValue_bindValue_other _ _ hnd.1.2.1, hdata]
  have h40_1 : lookupValue b1 v40 = fp := by rw [lookupValue_bindValue_other _ _ hnd.2.2.1.1, lookupValue_bindValue_same]
  have hnw1 : evalExpr oracle fields st1 (.div (.add (.localVar lenVar) (.literal 31)) (.literal 32)) = some nw := by
    rw [eval_div (eval_add (eval_localVar _) (lit_small (by norm_num))) (lit_small (by norm_num)), hlen1, u_add (by omega), u_div (by omega) (by norm_num) (by norm_num)]
  obtain ⟨bs2, hzExec, hbs2, hzMem⟩ := forEach_zeroFill (oracle := oracle) (fields := fields) st1 (coherent_install _ _) hnw1 h40_1 (by omega) hnd.2.2.1.2.1
  set mz := zeroFillMem m1 fp nw; set st2 : DenoteState := { st1 with bindings := bs2, world := st.world.installPhysicalMemory mz }
  have hobs1 : BytesObs m1 dataPtr cd := bytesObs_congr (fun k hk => congrArg Fin.val (hfr1 (dataPtr + k) (Or.inr (by omega)))) hobs
  obtain ⟨bs3, hcExec, hbs3, hcMem⟩ := forEach_copy (oracle := oracle) (fields := fields) st2 (coherent_install _ _)
    (hN := by show evalExpr oracle fields st2 (.localVar lenVar) = some cd.length; rw [eval_localVar]; show some (lookupValue bs2 lenVar) = some cd.length; rw [hbs2 _ hnd.2.1.2.2.1]; exact congrArg some hlen1)
    (by show lookupValue bs2 dataVar = dataPtr; rw [hbs2 _ hnd.1.2.2.2.1]; exact hdata1)
    (by show lookupValue bs2 v40 = fp; rw [hbs2 _ hnd.2.2.1.2.1]; exact h40_1)
    (fun _ _ => lit_small (n := 0) (by norm_num)) (Ne.symm hnd.2.2.2.2.2.2.1) hnd.2.2.2.2.2.1.1 hnd.2.2.2.2.2.1.2 hnd.2.2.1.2.2.2.1
    ⟨hnd.1.2.2.2.2.1, hnd.1.2.2.2.2.2.1, hnd.1.2.2.2.2.2.2⟩ ⟨hnd.2.2.1.2.2.1, hnd.2.2.1.2.2.2.2⟩ (by omega)
    (fun t ht => by show (mz.readByte (fp + 0 + t)).val = 0; rw [zeroFillMem_readByte, if_pos (by omega)]) (fun t u ht hu => by omega)
  refine ⟨cpMem mz dataPtr fp 0 cd.length, bs3, ?_, memAllocInv_zeroFill_cpMem hinv1 h96, bytesObs_zeroFill_copy_pad (Or.inl hdisj) hobs1, ?_, ?_⟩
  · rw [execStmtList_append_continue _ ha, execStmtList_cons, hzExec]; dsimp only; rw [install_idem'', install_bm'', execStmtList_cons, hcExec]; dsimp only [st2, st1]; rw [install_idem'', install_bm'', execStmtList_nil]
  · intro x hx96 hxfp; apply Fin.ext; change ((cpMem st2.world.byteMemory dataPtr fp 0 cd.length).readByte x).val = _
    rw [hcMem x, if_neg (by omega)]; change (mz.readByte x).val = _; rw [zeroFillMem_readByte, if_neg (by omega)]; exact congrArg Fin.val (hfr1 x (Or.inr hx96))
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [hbs3 y hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2, hbs2 y hy.2.2.1, lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

/-- Helper: word-copying `k` words from `fp0` to `fp2 + 32` after `mstore fp2 consumeSel`
    yields `BytesObs _ (fp2 + 28) (wordToBytesBE 4 consumeSel ++ bodyBytes)`. -/
theorem bytesObs_consumeWrap {m0 : Memory} {fp0 fp2 k : Nat} {bodyBytes : List Nat}
    (hlen : bodyBytes.length = k * 32) (hdisj : fp0 + k * 32 ≤ fp2)
    (hobs : BytesObs m0 fp0 bodyBytes) :
    let m1 := m0.writeWord fp2 (valueWord (Verity.Core.Uint256.ofNat consumeSel))
    let m2 := wordCopyMem m1 fp0 (fp2 + 32) k
    BytesObs m2 (fp2 + 28) (wordToBytesBE 4 consumeSel ++ bodyBytes) := by
  intro m1 m2
  have hsel4 : BytesObs m2 (fp2 + 28) (wordToBytesBE 4 consumeSel) := by
    have h1 := bytesObs_writeWord m0 fp2 consumeSel (by decide : consumeSel < 2 ^ 256)
    have h2 : BytesObs m1 (fp2 + 28) (wordToBytesBE 4 consumeSel) := by
      have hdrop : (w32 consumeSel).drop 28 = wordToBytesBE 4 consumeSel := rfl
      intro j hj
      have hj4 : j < 4 := by rw [length_wordToBytesBE] at hj; exact hj
      have h := h1 (28 + j) (by rw [length_w32]; omega)
      rw [show fp2 + (28 + j) = fp2 + 28 + j by omega] at h
      have hget : (wordToBytesBE 4 consumeSel)[j] = (w32 consumeSel)[28 + j]'(by rw [length_w32]; omega) := by
        simp only [← hdrop, List.getElem_drop]
      rw [h, ← hget]
      rfl
    exact bytesObs_congr (fun j hj => by
      rw [length_wordToBytesBE] at hj
      rw [wordCopyMem_readByte m1 fp0 (fp2 + 32) k (Or.inl (by omega)) k (Nat.le_refl _) (fp2 + 28 + j),
        if_neg (by omega)]) h2
  have hbody1 : BytesObs m1 fp0 bodyBytes := bytesObs_congr (fun j hj =>
    congrArg Fin.val (Memory.readByte_writeWord_outside m0 fp2 _ _ (Or.inl (by omega)))) hobs
  have hbody2 : BytesObs m2 (fp2 + 32) bodyBytes :=
    bytesObs_wordCopyMem (by omega) (Or.inl (by omega)) hbody1
  exact bytesObs_append hsel4 (by rw [length_wordToBytesBE, show fp2 + 28 + 4 = fp2 + 32 by omega]; exact hbody2)

/-- Step (f3a): allocate and write selector + word-copy body for `consumeScheduledOp`. -/
theorem exec_amConsumePayload_wrapCore {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v46 v47 v48 v49 v50 : String} {fp0 k : Nat} {bodyBytes : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory (fp0 + k * 32))
    (hfp : fp0 + k * 32 + 32 + k * 32 < 2 ^ 64) (h96 : 96 ≤ fp0)
    (h46 : lookupValue st.bindings v46 = k * 32) (h47 : lookupValue st.bindings v47 = fp0)
    (hlen : bodyBytes.length = k * 32) (hobs : BytesObs st.world.byteMemory fp0 bodyBytes)
    (hnd : [v46, v47, v48, v49, v50].Nodup) :
    let fp2 := fp0 + k * 32
    ∃ m4 bs3, execStmtList oracle fields st
        (allocBlock v48 v49 (.add (.literal 32) (.mul (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (.literal 32))) ++
         [.mstore (.localVar v48) (.literal consumeSel),
          .forEach v50 (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (wordCopyAdd32Body v50 v47 v48)]) =
        .continue { st with world := st.world.installPhysicalMemory m4, bindings := bs3 } ∧
      MemAllocInv m4 (fp2 + 32 + k * 32) ∧ lookupValue bs3 v48 = fp2 ∧ lookupValue bs3 v46 = k * 32 ∧
      BytesObs m4 (fp2 + 28) (wordToBytesBE 4 consumeSel ++ bodyBytes) ∧
      (∀ y, y ∉ [v48, v49, v50] → lookupValue bs3 y = lookupValue st.bindings y) := by
  intro fp2; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hdiv : (k * 32 + 31) / 32 = k := by omega
  have hcnt0 : evalExpr oracle fields { st with bindings := bindValue st.bindings v48 fp2 } (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) = some k := by
    rw [eval_div (eval_add (eval_localVar _) (lit_small (by norm_num))) (lit_small (by norm_num)),
      lookupValue_bindValue_other _ _ hnd.1.2.1, h46, u_add (by omega), u_div (by omega) (by norm_num) (by norm_num), hdiv]
  have hsz : evalExpr oracle fields { st with bindings := bindValue st.bindings v48 fp2 }
      (.add (.literal 32) (.mul (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (.literal 32))) = some (32 + k * 32) := by
    rw [eval_add (lit_small (by norm_num)) (eval_mul hcnt0 (lit_small (by norm_num))), u_mul (by omega) (by omega) (by norm_num), u_add (by omega)]
  obtain ⟨ha, _, hinv2, hfr2⟩ := exec_allocBlock (oracle := oracle) (fields := fields) (p := v48) (q := v49) hcoh hinv hnd.2.2.1.1 hsz (by omega)
  set m2 := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp2 + (32 + k * 32))))
  set b2 := bindValue (bindValue st.bindings v48 fp2) v49 (fp2 + (32 + k * 32))
  set st2 : DenoteState := { st with world := st.world.installPhysicalMemory m2, bindings := b2 }
  have h48_2 : lookupValue b2 v48 = fp2 := by rw [lookupValue_bindValue_other _ _ hnd.2.2.1.1, lookupValue_bindValue_same]
  have h47_2 : lookupValue b2 v47 = fp0 := by rw [lookupValue_bindValue_other _ _ hnd.2.1.2.1, lookupValue_bindValue_other _ _ hnd.2.1.1, h47]
  have h46_2 : lookupValue b2 v46 = k * 32 := by rw [lookupValue_bindValue_other _ _ hnd.1.2.2.1, lookupValue_bindValue_other _ _ hnd.1.2.1, h46]
  set m3 := m2.writeWord fp2 (valueWord (Verity.Core.Uint256.ofNat consumeSel))
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m3, bindings := b2 }
  have hms : execStmt oracle fields st2 (.mstore (.localVar v48) (.literal consumeSel)) = .continue st3 := by
    simpa only [st2, st3, m3, install_idem'', install_bm'', Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord] using
      exec_mstore (oracle := oracle) (fields := fields) (d := st2) (by rw [eval_localVar, h48_2]) (lit_small (by decide : consumeSel < 2 ^ 256))
  have hcnt : evalExpr oracle fields st3 (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) = some k := by
    rw [eval_div (eval_add (eval_localVar _) (lit_small (by norm_num))) (lit_small (by norm_num)), h46_2, u_add (by omega), u_div (by omega) (by norm_num) (by norm_num), hdiv]
  obtain ⟨bs3, hwc, hbs3, _⟩ := forEach_wordCopy_add32 (oracle := oracle) (fields := fields) st3 (n := k) (coherent_install _ _) hcnt h47_2 h48_2 hnd.2.1.2.2 hnd.2.2.1.2 (by omega) (Or.inl (by omega))
  set m4 := wordCopyMem m3 fp0 (fp2 + 32) k
  have hinv3 : MemAllocInv m3 (fp2 + 32 + k * 32) := memAllocInv_writeWord_ge96 (by rw [show fp2 + 32 + k * 32 = fp2 + (32 + k * 32) by omega]; exact hinv2) (by omega)
  refine ⟨m4, bs3, ?_, memAllocInv_congr (fun x _ h2 => by rw [wordCopyMem_readByte m3 fp0 (fp2 + 32) k (Or.inl (by omega)) k (Nat.le_refl _) x, if_neg (by omega)]) hinv3,
    by rw [hbs3 _ hnd.2.2.1.2, h48_2], by rw [hbs3 _ hnd.1.2.2.2, h46_2],
    bytesObs_consumeWrap hlen (by omega) (bytesObs_congr (fun j hj => congrArg Fin.val (hfr2 (fp0 + j) (Or.inr (by omega)))) hobs), ?_⟩
  · rw [execStmtList_append_continue _ ha, execStmtList_cons, hms]; dsimp only; rw [execStmtList_cons, hwc]; dsimp only [st3]; rw [install_idem'', install_bm'', execStmtList_nil]
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [hbs3 y hy.2.2, lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

/-- Step (f3): full selector wrapper for `consumeScheduledOp(caller, data)`. -/
theorem exec_amConsumePayload_wrap {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v36 v46 v47 v48 v49 v50 v51 v52 : String} {fp0 k : Nat} {bodyBytes : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory (fp0 + k * 32))
    (hfp : fp0 + k * 32 + 32 + k * 32 < 2 ^ 64) (h96 : 96 ≤ fp0) (h36 : lookupValue st.bindings v36 = fp0)
    (hlen : bodyBytes.length = k * 32) (hobs : BytesObs st.world.byteMemory fp0 bodyBytes)
    (hnd : [v36, v46, v47, v48, v49, v50, v51, v52].Nodup) :
    let fp2 := fp0 + k * 32
    ∃ m4 bs4, execStmtList oracle fields st
        ([.letVar v46 (.sub (.mload (.literal 64)) (.localVar v36)), .letVar v47 (.localVar v36)] ++
         allocBlock v48 v49 (.add (.literal 32) (.mul (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (.literal 32))) ++
         [.mstore (.localVar v48) (.literal consumeSel),
          .forEach v50 (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (wordCopyAdd32Body v50 v47 v48),
          .letVar v51 (.add (.localVar v48) (.literal 28)), .letVar v52 (.add (.localVar v46) (.literal 4))]) =
        .continue { st with world := st.world.installPhysicalMemory m4, bindings := bs4 } ∧
      MemAllocInv m4 (fp2 + 32 + k * 32) ∧ lookupValue bs4 v51 = fp2 + 28 ∧ lookupValue bs4 v52 = k * 32 + 4 ∧
      BytesObs m4 (fp2 + 28) (wordToBytesBE 4 consumeSel ++ bodyBytes) ∧
      (∀ y, y ∉ [v46, v47, v48, v49, v50, v51, v52] → lookupValue bs4 y = lookupValue st.bindings y) := by
  intro fp2; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have hml64 : evalExpr oracle fields st (.mload (.literal 64)) = some fp2 := by rw [eval_mload (lit_small (by norm_num)), hcoh 64, hinv.fp_word]
  have hs46 : evalExpr oracle fields st (.sub (.mload (.literal 64)) (.localVar v36)) = some (k * 32) := by
    rw [eval_sub hml64 (eval_localVar _), h36, u_sub (by omega) (by omega)]; simp [fp2]
  set b1 := bindValue (bindValue st.bindings v46 (k * 32)) v47 fp0; set st1 : DenoteState := { st with bindings := b1 }
  have hndC : [v46, v47, v48, v49, v50].Nodup := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto
  obtain ⟨m4, bs3, hcore, hinv4, h48, h46, hobs4, hbs3⟩ := exec_amConsumePayload_wrapCore (oracle := oracle) (fields := fields) (st := st1)
    hcoh hinv hfp h96 (by rw [lookupValue_bindValue_other _ _ hnd.2.1.1, lookupValue_bindValue_same]) (lookupValue_bindValue_same _ _ _) hlen hobs hndC
  set b4 := bindValue (bindValue bs3 v51 (fp2 + 28)) v52 (k * 32 + 4)
  refine ⟨m4, b4, ?_, hinv4, by rw [lookupValue_bindValue_other _ _ hnd.2.2.2.2.2.2.1, lookupValue_bindValue_same], lookupValue_bindValue_same _ _ _, hobs4, ?_⟩
  · have hlet1 : execStmt oracle fields st (.letVar v46 (.sub (.mload (.literal 64)) (.localVar v36))) = .continue { st with bindings := bindValue st.bindings v46 (k * 32) } := by simp [execStmt, hs46]
    have hlet2 : execStmt oracle fields { st with bindings := bindValue st.bindings v46 (k * 32) } (.letVar v47 (.localVar v36)) = .continue st1 := by
      simp [execStmt, eval_localVar, lookupValue_bindValue_other _ _ hnd.1.1, h36, st1, b1]
    have he51 : evalExpr oracle fields { st with world := st.world.installPhysicalMemory m4, bindings := bs3 } (.add (.localVar v48) (.literal 28)) = some (fp2 + 28) := by
      rw [eval_add (eval_localVar _) (lit_small (by norm_num)), h48, u_add (by omega)]
    have he52 : evalExpr oracle fields { st with world := st.world.installPhysicalMemory m4, bindings := bindValue bs3 v51 (fp2 + 28) } (.add (.localVar v46) (.literal 4)) = some (k * 32 + 4) := by
      rw [eval_add (eval_localVar _) (lit_small (by norm_num)), lookupValue_bindValue_other _ _ hnd.2.1.2.2.2.2.1, h46, u_add (by omega)]
    simp only [List.cons_append, List.nil_append]; rw [execStmtList_cons, hlet1]; dsimp only; rw [execStmtList_cons, hlet2]; dsimp only
    rw [show [Stmt.mstore (.localVar v48) (.literal consumeSel),
      Stmt.forEach v50 (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (wordCopyAdd32Body v50 v47 v48),
      Stmt.letVar v51 (.add (.localVar v48) (.literal 28)), Stmt.letVar v52 (.add (.localVar v46) (.literal 4))] =
      [Stmt.mstore (.localVar v48) (.literal consumeSel),
      Stmt.forEach v50 (.div (.add (.localVar v46) (.literal 31)) (.literal 32)) (wordCopyAdd32Body v50 v47 v48)] ++
      [Stmt.letVar v51 (.add (.localVar v48) (.literal 28)), Stmt.letVar v52 (.add (.localVar v46) (.literal 4))] from rfl, ← List.append_assoc]
    rw [execStmtList_append_continue _ hcore]; dsimp only [st1]
    rw [execStmtList_cons, show execStmt oracle fields _ (.letVar v51 _) = .continue { st with world := st.world.installPhysicalMemory m4, bindings := bindValue bs3 v51 (fp2 + 28) } by simp [execStmt, he51]]
    dsimp only; rw [execStmtList_cons, show execStmt oracle fields _ (.letVar v52 _) = .continue { st with world := st.world.installPhysicalMemory m4, bindings := b4 } by simp [execStmt, he52, b4]]
    dsimp only; rw [execStmtList_nil]
  · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    rw [lookupValue_bindValue_other _ _ hy.2.2.2.2.2.2, lookupValue_bindValue_other _ _ hy.2.2.2.2.2.1,
      hbs3 y (by simp [hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2.1]), lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

end VeritySolidCore.Direct.Bytes
