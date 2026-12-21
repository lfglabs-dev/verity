import VeritySolidCore.Direct.Bytes.AccessManagedModelCalls

/-!
# OpenZeppelin 5 `AccessManaged` modifier — delayed `consumeScheduledOp` model (`AccessManagedDelayedModel`)

Modular, ≤ 45-line model-side execution lemmas for the delayed branch of OpenZeppelin 5
`AccessManaged._checkCanCall`:
- `exec_amConsumePayload_head1` & `exec_amConsumePayload_head2`: `allocBlock` 64 + `mstore caller`
  + `allocBlock` 32 + `mstore offset 64` + `mstore len cds`;
- `forEach_wordCopy_add32`: word-copy loop into `dst + 32`;
- `exec_amConsumeCall_emptyCode`, `exec_amConsumeCall_revert`, `exec_amConsumeCall_ok`:
  `solidityExtCodeSize` empty-code revert vs `yulMemoryCall` revert-bubbling vs success.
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

/-- `consumeScheduledOp(address,bytes)` selector (`0x94c8712e`). -/
def consumeSel : Nat := 2496124910

/-- Full ABI-encoded calldata for `consumeScheduledOp(caller, cd)`. -/
def consumePayloadBytes (caller : Nat) (cd : List Nat) : List Nat :=
  wordToBytesBE 4 consumeSel ++ w32 caller ++ w32 64 ++ w32 cd.length ++ abiPadRightWord cd

private theorem install_idem' (w : Verity.ContractState) (m1 m2 : Memory) :
    (w.installPhysicalMemory m1).installPhysicalMemory m2 = w.installPhysicalMemory m2 := rfl
private theorem install_bm' (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).byteMemory = m := rfl
private theorem install_sender' (w : Verity.ContractState) (m : Memory) :
    (w.installPhysicalMemory m).sender = w.sender := rfl

/-! ## Step (f1): `consumeScheduledOp` head (`caller`, offset `64`, length `cds`) -/

/-- Step (f1a): allocate 64 bytes at `fp` and store `caller & addrMask` at `fp + 0`. -/
theorem exec_amConsumePayload_head1 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v36 v37 : String} {fp : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory fp) (hfp : fp + 64 < 2 ^ 64) (hne : v36 ≠ v37) :
    ∃ m1, execStmtList oracle fields st
        (allocBlock v36 v37 (.literal 64) ++
         [.mstore (.add (.localVar v36) (.literal 0)) (.bitAnd .caller (.literal addrMask))]) =
        .continue { st with
          world := st.world.installPhysicalMemory m1
          bindings := bindValue (bindValue st.bindings v36 fp) v37 (fp + 64) } ∧
      MemAllocInv m1 (fp + 64) ∧
      BytesObs m1 fp (w32 st.world.sender.val) ∧
      (∀ x, 96 ≤ x → x < fp → m1.readByte x = st.world.byteMemory.readByte x) := by
  obtain ⟨ha1, _, hinv1, hfr1⟩ := exec_allocBlock (oracle := oracle) (fields := fields)
    (p := v36) (q := v37) hcoh hinv hne (lit_small (n := 64) (by norm_num)) hfp
  set m0a := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + 64)))
  set b1 := bindValue (bindValue st.bindings v36 fp) v37 (fp + 64)
  set st1 : DenoteState := { st with world := st.world.installPhysicalMemory m0a, bindings := b1 }
  have h36 : lookupValue b1 v36 = fp := by rw [lookupValue_bindValue_other _ _ hne, lookupValue_bindValue_same]
  set m0b := m0a.writeWord fp (valueWord (Verity.Core.Uint256.ofNat st.world.sender.val))
  have hm1 : execStmt oracle fields st1 (.mstore (.add (.localVar v36) (.literal 0))
      (.bitAnd .caller (.literal addrMask))) =
      .continue { st with world := st.world.installPhysicalMemory m0b, bindings := b1 } := by
    have h := exec_mstore_off (oracle := oracle) (fields := fields) st1 (pVar := v36) (off := 0)
      h36 (eval_caller_masked _ _ st1) (by omega)
    simpa only [st1, m0b, install_idem', install_bm', install_sender', Nat.add_zero] using h
  have h96 : 96 ≤ fp := by have := hinv.ge_init; omega
  have h160 : st.world.sender.val < 2 ^ 160 := st.world.sender.isLt
  refine ⟨m0b, ?_, memAllocInv_writeWord_ge96 hinv1 h96, bytesObs_writeWord m0a fp _ (by omega), ?_⟩
  · rw [execStmtList_append_continue _ ha1, execStmtList_cons, hm1]; rfl
  · intro x hx96 hxfp
    rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega))]
    exact hfr1 x (Or.inr hx96)

/-- Step (f1b): allocate 32 bytes at `fp + 64`, store `64` at `fp + 32` and `cds` at `fp + 64`. -/
theorem exec_amConsumePayload_head2 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v36 lenVar v38 v39 : String} {fp cds : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hinv : MemAllocInv st.world.byteMemory (fp + 64)) (hfp : fp + 96 < 2 ^ 64)
    (h36 : lookupValue st.bindings v36 = fp) (hlen : lookupValue st.bindings lenVar = cds)
    (hcds : cds < 2 ^ 32) (h96 : 96 ≤ fp) (hnd : [v36, lenVar, v38, v39].Nodup) :
    ∃ m2, execStmtList oracle fields st
        (allocBlock v38 v39 (.literal 32) ++
         [.mstore (.add (.localVar v36) (.literal 32)) (.sub (.localVar v38) (.localVar v36)),
          .mstore (.localVar v38) (.localVar lenVar)]) =
        .continue { st with world := st.world.installPhysicalMemory m2,
                            bindings := bindValue (bindValue st.bindings v38 (fp + 64)) v39 (fp + 96) } ∧
      MemAllocInv m2 (fp + 96) ∧ BytesObs m2 (fp + 32) (w32 64 ++ w32 cds) ∧
      (∀ x, 96 ≤ x → x < fp + 32 → m2.readByte x = st.world.byteMemory.readByte x) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨ha2, _, hinv2, hfr2⟩ := exec_allocBlock (oracle := oracle) (fields := fields)
    (p := v38) (q := v39) hcoh hinv hnd.2.2.1 (lit_small (n := 32) (by norm_num)) (by omega)
  set m0c := st.world.byteMemory.writeWord 64 (valueWord (Verity.Core.Uint256.ofNat (fp + 64 + 32)))
  set b2 := bindValue (bindValue st.bindings v38 (fp + 64)) v39 (fp + 64 + 32)
  set st3 : DenoteState := { st with world := st.world.installPhysicalMemory m0c, bindings := b2 }
  have h36_3 : lookupValue b2 v36 = fp := by rw [lookupValue_bindValue_other _ _ hnd.1.2.2, lookupValue_bindValue_other _ _ hnd.1.2.1, h36]
  have h38_3 : lookupValue b2 v38 = fp + 64 := by rw [lookupValue_bindValue_other _ _ hnd.2.2.1, lookupValue_bindValue_same]
  have hsub : evalExpr oracle fields st3 (.sub (.localVar v38) (.localVar v36)) = some 64 := by
    rw [eval_sub (eval_localVar _) (eval_localVar _), h38_3, h36_3, u_sub (by omega) (by omega)]; simp
  set m0d := m0c.writeWord (fp + 32) (valueWord (Verity.Core.Uint256.ofNat 64))
  set st4 : DenoteState := { st with world := st.world.installPhysicalMemory m0d, bindings := b2 }
  have hm2 : execStmt oracle fields st3 (.mstore (.add (.localVar v36) (.literal 32)) (.sub (.localVar v38) (.localVar v36))) = .continue st4 := by
    simpa only [st3, st4, m0d, install_idem', install_bm'] using exec_mstore_off (oracle := oracle) (fields := fields) st3 (pVar := v36) (off := 32) h36_3 hsub (by omega)
  have hlen4 : lookupValue b2 lenVar = cds := by rw [lookupValue_bindValue_other _ _ hnd.2.1.2, lookupValue_bindValue_other _ _ hnd.2.1.1, hlen]
  set m0e := m0d.writeWord (fp + 64) (valueWord (Verity.Core.Uint256.ofNat cds))
  have hm3 : execStmt oracle fields st4 (.mstore (.localVar v38) (.localVar lenVar)) = .continue { st with world := st.world.installPhysicalMemory m0e, bindings := b2 } := by
    simpa only [st4, m0e, install_idem', install_bm', Verity.ContractState.writePhysicalMemoryValue, Verity.ContractState.writePhysicalMemoryWord] using
      exec_mstore (oracle := oracle) (fields := fields) (d := st4) (by rw [eval_localVar, h38_3]) (by rw [eval_localVar, hlen4])
  refine ⟨m0e, by rw [execStmtList_append_continue _ ha2, execStmtList_cons, hm2]; dsimp only; rw [execStmtList_cons, hm3]; rfl,
    memAllocInv_writeWord_ge96 (memAllocInv_writeWord_ge96 (by rw [show fp + 96 = fp + 64 + 32 by omega]; exact hinv2) (by omega)) (by omega), ?_,
    fun x hx96 hxlt => by rw [Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega)), Memory.readByte_writeWord_outside _ _ _ _ (Or.inl (by omega))]; exact hfr2 x (Or.inr hx96)⟩
  have ho1 : BytesObs m0e (fp + 32) (w32 64) := bytesObs_congr
    (fun k hk => by rw [length_w32] at hk; exact congrArg Fin.val (Memory.readByte_writeWord_outside m0d (fp + 64) _ _ (Or.inl (by omega))))
    (bytesObs_writeWord m0c (fp + 32) 64 (by norm_num))
  exact bytesObs_append ho1 (by rw [length_w32, show fp + 32 + 32 = fp + 64 by omega]; exact bytesObs_writeWord m0d (fp + 64) cds (by omega))

/-! ## Step (f2): word-copy loop into `dst + 32` -/

/-- Word-copy body `mstore ((dst + 32) + iv * 32) (mload (src + iv * 32))`. -/
def wordCopyAdd32Body (iv srcV dstV : String) : List MStmt :=
  [.mstore (.add (.add (.localVar dstV) (.literal 32)) (.mul (.localVar iv) (.literal 32)))
    (.mload (.add (.localVar srcV) (.mul (.localVar iv) (.literal 32))))]

/-- One iteration of `wordCopyAdd32Body`. -/
theorem wordCopyAdd32Body_exec (st : DenoteState) {iv srcV dstV : String} {s d i : Nat}
    {oracle : DenoteOracle} {fields : List Field}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hiv : lookupValue st.bindings iv = i)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hbound : s + (d + 32) + 32 * (i + 1) < 2 ^ 256) :
    execStmtList oracle fields st (wordCopyAdd32Body iv srcV dstV) =
      .continue { st with
        world := st.world.installPhysicalMemory
          (st.world.byteMemory.writeWord (d + 32 + i * 32)
            (st.world.byteMemory.readWord (s + i * 32))) } := by
  have hi256 : i < 2 ^ 256 := by omega
  have hi32 : evalExpr oracle fields st (.mul (.localVar iv) (.literal 32)) = some (i * 32) := by
    rw [eval_mul (eval_localVar _) (lit_small (by norm_num)), hiv,
      u_mul (by omega : i * 32 < 2 ^ 256) hi256 (by norm_num : 32 < 2 ^ 256)]
  have hdst1 : evalExpr oracle fields st (.add (.localVar dstV) (.literal 32)) = some (d + 32) := by
    rw [eval_add (eval_localVar _) (lit_small (by norm_num)), hd, u_add (by omega)]
  have hdst : evalExpr oracle fields st
      (.add (.add (.localVar dstV) (.literal 32)) (.mul (.localVar iv) (.literal 32))) =
      some (d + 32 + i * 32) := by
    rw [eval_add hdst1 hi32, u_add (by omega)]
  have hsrc : evalExpr oracle fields st (.add (.localVar srcV) (.mul (.localVar iv) (.literal 32))) =
      some (s + i * 32) := by
    rw [eval_add (eval_localVar _) hi32, hs, u_add (by omega)]
  have hval : evalExpr oracle fields st
      (.mload (.add (.localVar srcV) (.mul (.localVar iv) (.literal 32)))) =
      some (wordValue (st.world.byteMemory.readWord (s + i * 32))).val := by
    rw [eval_mload hsrc, hcoh (s + i * 32)]
  have hms := exec_mstore (oracle := oracle) (fields := fields) (d := st) hdst hval
  rw [wordCopyAdd32Body, execStmtList_cons, hms]; dsimp only
  rw [execStmtList_nil]
  have hof : Verity.Core.Uint256.ofNat (wordValue (st.world.byteMemory.readWord (s + i * 32))).val =
      wordValue (st.world.byteMemory.readWord (s + i * 32)) := by
    apply Verity.Core.Uint256.ext; simp [Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      Nat.mod_eq_of_lt (wordValue _).isLt]
  simp only [Verity.ContractState.writePhysicalMemoryValue,
    Verity.ContractState.writePhysicalMemoryWord, hof, valueWord_wordValue]

private theorem wordCopyAdd32Loop_exec {oracle : DenoteOracle} {fields : List Field}
    {iv srcV dstV : String} {s d N : Nat} (W : Verity.ContractState) (base : Env)
    (hs : lookupValue base srcV = s) (hd : lookupValue base dstV = d)
    (hsrc : srcV ≠ iv) (hdst : dstV ≠ iv) (hbound : s + (d + 32) + 32 * N < 2 ^ 256) :
    ∀ n k (st : DenoteState), k + n ≤ N →
      st.world = W.installPhysicalMemory (wordCopyMem W.byteMemory s (d + 32) k) →
      (∀ y, y ≠ iv → lookupValue st.bindings y = lookupValue base y) →
      ∃ bs, execForEachLoop iv (fun ls => execStmtList oracle fields ls (wordCopyAdd32Body iv srcV dstV))
          st k n = .continue { st with
            bindings := bs
            world := W.installPhysicalMemory (wordCopyMem W.byteMemory s (d + 32) (k + n)) } ∧
        ∀ y, y ≠ iv → lookupValue bs y = lookupValue base y
  | 0, k, st, _, hw, hb => ⟨st.bindings, by rw [execForEachLoop]; congr; cases st; simp_all, hb⟩
  | n + 1, k, st, hk, hw, hb => by
      let ls : DenoteState := { st with bindings := bindValue st.bindings iv (wordNormalize k) }
      have hlsb : ∀ y, y ≠ iv → lookupValue ls.bindings y = lookupValue st.bindings y :=
        fun y hy => lookupValue_bindValue_other _ _ hy
      have hkiv : lookupValue ls.bindings iv = k := by
        show lookupValue (bindValue _ _ _) _ = _
        rw [lookupValue_bindValue_same]; show k % Verity.Core.Uint256.modulus = k
        rw [modulus_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hstep := wordCopyAdd32Body_exec (oracle := oracle) (fields := fields) ls
        (by rw [show ls.world = st.world from rfl, hw]; exact coherent_install _ _)
        hkiv (by rw [hlsb _ hsrc, hb _ hsrc, hs]) (by rw [hlsb _ hdst, hb _ hdst, hd]) (by omega)
      obtain ⟨bs, hrest, hbs⟩ := wordCopyAdd32Loop_exec W base hs hd hsrc hdst hbound n (k + 1)
        { ls with world := (ls.world.installPhysicalMemory
            (ls.world.byteMemory.writeWord (d + 32 + k * 32)
              (ls.world.byteMemory.readWord (s + k * 32)))) }
        (by omega) (by rw [show ls.world = st.world from rfl, hw]; rfl)
        (fun y hy => by rw [hlsb y hy, hb y hy])
      refine ⟨bs, ?_, hbs⟩
      rw [execForEachLoop]; dsimp only; rw [hstep]; dsimp only
      rw [hrest, show k + 1 + n = k + (n + 1) by omega]

/-- Word-copy loop into `dst + 32` (`forEach iv cnt (wordCopyAdd32Body iv srcV dstV)`). -/
theorem forEach_wordCopy_add32 (st : DenoteState) {oracle : DenoteOracle} {fields : List Field}
    {iv srcV dstV : String} {cnt : MExpr} {s d n : Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hcnt : evalExpr oracle fields st cnt = some n)
    (hs : lookupValue st.bindings srcV = s) (hd : lookupValue st.bindings dstV = d)
    (hsrc : srcV ≠ iv) (hdst : dstV ≠ iv) (hbound : s + (d + 32) + 32 * n < 2 ^ 256)
    (hdisj : s + 32 * n ≤ d + 32 ∨ d + 32 + 32 * n ≤ s) :
    ∃ bs, execStmt oracle fields st (.forEach iv cnt (wordCopyAdd32Body iv srcV dstV)) =
        .continue { st with
          bindings := bs
          world := st.world.installPhysicalMemory (wordCopyMem st.world.byteMemory s (d + 32) n) } ∧
      (∀ y, y ≠ iv → lookupValue bs y = lookupValue st.bindings y) ∧
      (∀ x, (wordCopyMem st.world.byteMemory s (d + 32) n).readByte x =
        if d + 32 ≤ x ∧ x < d + 32 + 32 * n then st.world.byteMemory.readByte (s + (x - (d + 32)))
        else st.world.byteMemory.readByte x) := by
  obtain ⟨bs, hl, hbs⟩ := wordCopyAdd32Loop_exec (oracle := oracle) (fields := fields)
    st.world st.bindings hs hd hsrc hdst hbound n 0
    { st with bindings := bindValue st.bindings iv (wordNormalize 0) } (by omega)
    (by show st.world = _; simp only [wordCopyMem]; exact (install_self _ hcoh).symm)
    (fun y hy => lookupValue_bindValue_other _ _ hy)
  refine ⟨bs, ?_, hbs, wordCopyMem_readByte _ s (d + 32) n hdisj n (Nat.le_refl _)⟩
  unfold execStmt; rw [hcnt]; rw [Nat.zero_add] at hl; exact hl

/-! ## Step (f3): `solidityExtCodeSize` + `yulMemoryCall` + `revertReturndata` -/

/-- Delayed call when authority has empty code: `solidityExtCodeSize` + `ite` reverts empty. -/
theorem exec_amConsumeCall_emptyCode {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {authVar v53 : String} {auth : Nat}
    (hauth : lookupValue st.bindings authVar = auth)
    (hempty : (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length = 0) :
    execStmtList oracle fields st
      [.ecm (Compiler.ECM.SolidityExtCodeSize.module v53) [.localVar authVar],
       .ite (.eq (.localVar v53) (.literal 0)) [.revertEmpty] []] =
      .revertWithData [] := by
  have hecm := exec_extCodeSize_ecm (oracle := oracle) (fields := fields) (st := st) (rv := v53)
    (by rw [eval_localVar, hauth])
  rw [hempty] at hecm
  have hcond : evalExpr oracle fields { st with bindings := bindValue st.bindings v53 0 }
      (.eq (.localVar v53) (.literal 0)) = some 1 := by
    unfold evalExpr; rw [eval_localVar, lookupValue_bindValue_same, eval_literal]; rfl
  rw [execStmtList_cons, hecm]; dsimp only
  rw [execStmtList_cons, exec_ite hcond]
  simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte,
    execStmtList_cons, exec_revertEmpty]

private theorem exec_amConsumeCall_prefix {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {authVar ptrVar lenVar v53 v54 : String} {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas auth ptr len : Nat} {req : ByteExternalCall.Request}
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hauth : lookupValue st.bindings authVar = auth) (hptr : lookupValue st.bindings ptrVar = ptr)
    (hlen : lookupValue st.bindings lenVar = len) (hcode : 0 < (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length)
    (hlim : len = 0 ∨ ptr + len ≤ yulMemoryCallRangeLimit)
    (hreq : req =
      { kind := .call, caller := st.world.thisAddress.val, target := auth % 2 ^ 160, value := 0, gas := gas,
        calldata := (List.range len).map fun i => UInt8.ofNat (st.world.physicalByte (ptr + i)).val })
    (hacc : A.accepts req st.world = true) (hne : authVar ≠ v53 ∧ ptrVar ≠ v53 ∧ lenVar ≠ v53) :
    let obs := ByteExternalCall.execute A req st.world
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0
    execStmtList oracle fields st
      [.ecm (Compiler.ECM.SolidityExtCodeSize.module v53) [.localVar authVar],
       .ite (.eq (.localVar v53) (.literal 0)) [.revertEmpty] [],
       .ecm (Compiler.ECM.YulMemoryCall.module false v54) [.localVar authVar, .localVar ptrVar, .localVar lenVar, .literal 0, .literal 0]] =
      .continue
        { st with
          world := { w1 with rawReturndata := some obs.returndata }
          bindings := bindValue (bindValue st.bindings v53 (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length)
            v54 (if obs.success then 1 else 0)
          byteCallAccesses := st.byteCallAccesses ++ obs.touched } := by
  have hecm1 := exec_extCodeSize_ecm (oracle := oracle) (fields := fields) (st := st) (rv := v53) (by rw [eval_localVar, hauth])
  set b1 := bindValue st.bindings v53 (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length
  set st1 : DenoteState := { st with bindings := b1 }
  have hcond1 : evalExpr oracle fields st1 (.eq (.localVar v53) (.literal 0)) = some 0 := by
    unfold evalExpr; rw [eval_localVar, lookupValue_bindValue_same, eval_literal]
    have hne0 : (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length ≠ 0 := by omega
    have h0 : (Verity.Core.Uint256.ofNat 0).val = 0 := rfl
    simp only [bind, Option.bind, pure, wordNormalize, h0, Denote.boolWord, hne0, decide_false]; rfl
  have hargs : evalExprList oracle fields st1 [.localVar authVar, .localVar ptrVar, .localVar lenVar, .literal 0, .literal 0] = some [auth, ptr, len, 0, 0] := by
    simp [evalExprList, eval_localVar, st1, b1, lookupValue_bindValue_other _ _ hne.1, lookupValue_bindValue_other _ _ hne.2.1,
      lookupValue_bindValue_other _ _ hne.2.2, hauth, hptr, hlen, lit_small (n := 0) (by norm_num)]
  have hecm2 := executeByteYulMemoryCall_ok (oracle := oracle) (fields := fields) (st := st1)
    (isStatic := false) (resultVar := v54) hA hG hargs hlim (Or.inl rfl) req hreq hacc
  rw [execStmtList_cons, hecm1]; dsimp only; rw [execStmtList_cons, exec_ite hcond1]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execStmtList_nil]; rw [execStmtList_cons]
  have hcall : execStmt oracle fields st1 (.ecm (Compiler.ECM.YulMemoryCall.module false v54) [.localVar authVar, .localVar ptrVar, .localVar lenVar, .literal 0, .literal 0]) =
      .continue { st1 with
                  world := let obs := ByteExternalCall.execute A req st.world; { obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0 with rawReturndata := some obs.returndata }
                  bindings := bindValue st1.bindings v54 (if (ByteExternalCall.execute A req st.world).success then 1 else 0)
                  byteCallAccesses := st1.byteCallAccesses ++ (ByteExternalCall.execute A req st.world).touched } := by
    unfold execStmt; change (match executeByteYulMemoryCall oracle fields st1 (Compiler.ECM.YulMemoryCall.module false v54) false v54 _ with | .ok (o, _) => o | .error _ => .revert) = _
    rw [hecm2]; rfl
  rw [hcall]; rfl

/-- Delayed call when authority has non-empty code and the external `call` reverts:
    `solidityExtCodeSize` passes, `yulMemoryCall` returns `0`, `revertReturndata` bubbles `obs.returndata`. -/
theorem exec_amConsumeCall_revert {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {authVar ptrVar lenVar v53 v54 : String}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas auth ptr len : Nat} {req : ByteExternalCall.Request}
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hauth : lookupValue st.bindings authVar = auth)
    (hptr : lookupValue st.bindings ptrVar = ptr) (hlen : lookupValue st.bindings lenVar = len)
    (hcode : 0 < (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length)
    (hlim : len = 0 ∨ ptr + len ≤ yulMemoryCallRangeLimit)
    (hreq : req =
      { kind := .call, caller := st.world.thisAddress.val, target := auth % 2 ^ 160, value := 0, gas := gas,
        calldata := (List.range len).map fun i => UInt8.ofNat (st.world.physicalByte (ptr + i)).val })
    (hacc : A.accepts req st.world = true)
    (hfail : (ByteExternalCall.execute A req st.world).success = false)
    (hne : authVar ≠ v53 ∧ ptrVar ≠ v53 ∧ lenVar ≠ v53) :
    execStmtList oracle fields st
      [.ecm (Compiler.ECM.SolidityExtCodeSize.module v53) [.localVar authVar],
       .ite (.eq (.localVar v53) (.literal 0)) [.revertEmpty] [],
       .ecm (Compiler.ECM.YulMemoryCall.module false v54) [.localVar authVar, .localVar ptrVar, .localVar lenVar, .literal 0, .literal 0],
       .ite (.eq (.localVar v54) (.literal 0)) [.revertReturndata] []] =
      .revertWithData (ByteExternalCall.execute A req st.world).returndata := by
  have hp := exec_amConsumeCall_prefix (oracle := oracle) (fields := fields) (v54 := v54) hA hG hauth hptr hlen hcode hlim hreq hacc hne
  dsimp only at hp; rw [hfail] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
  change execStmtList oracle fields st ([_, _, _] ++ [_]) = _
  rw [execStmtList_append_continue _ hp, execStmtList_cons,
    exec_ite (by unfold evalExpr; rw [eval_localVar, lookupValue_bindValue_same, eval_literal]; rfl)]
  simp only [bne_iff_ne, ne_eq, execStmtList_cons]; rfl

/-- Delayed call when authority has non-empty code and the external `call` succeeds:
    continues with `{ obs.world with rawReturndata := some obs.returndata }`. -/
theorem exec_amConsumeCall_ok {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {authVar ptrVar lenVar v53 v54 : String}
    {A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey}
    {gas auth ptr len : Nat} {req : ByteExternalCall.Request}
    (hA : st.byteCallAdversary = some A) (hG : st.byteCallGas = some gas)
    (hauth : lookupValue st.bindings authVar = auth)
    (hptr : lookupValue st.bindings ptrVar = ptr) (hlen : lookupValue st.bindings lenVar = len)
    (hcode : 0 < (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length)
    (hlim : len = 0 ∨ ptr + len ≤ yulMemoryCallRangeLimit)
    (hreq : req =
      { kind := .call, caller := st.world.thisAddress.val, target := auth % 2 ^ 160, value := 0, gas := gas,
        calldata := (List.range len).map fun i => UInt8.ofNat (st.world.physicalByte (ptr + i)).val })
    (hacc : A.accepts req st.world = true)
    (hsuc : (ByteExternalCall.execute A req st.world).success = true)
    (hne : authVar ≠ v53 ∧ ptrVar ≠ v53 ∧ lenVar ≠ v53) :
    let obs := ByteExternalCall.execute A req st.world
    let w1 := obs.world.copyPhysicalMemory (rawPhysicalByte obs.returndata) 0 0 0
    execStmtList oracle fields st
      [.ecm (Compiler.ECM.SolidityExtCodeSize.module v53) [.localVar authVar],
       .ite (.eq (.localVar v53) (.literal 0)) [.revertEmpty] [],
       .ecm (Compiler.ECM.YulMemoryCall.module false v54) [.localVar authVar, .localVar ptrVar, .localVar lenVar, .literal 0, .literal 0],
       .ite (.eq (.localVar v54) (.literal 0)) [.revertReturndata] []] =
      .continue
        { st with
          world := { w1 with rawReturndata := some obs.returndata }
          bindings := bindValue (bindValue st.bindings v53 (st.world.accountWorld (Verity.Core.Address.ofNat auth)).code.length) v54 1
          byteCallAccesses := st.byteCallAccesses ++ obs.touched } := by
  have hp := exec_amConsumeCall_prefix (oracle := oracle) (fields := fields) (v54 := v54) hA hG hauth hptr hlen hcode hlim hreq hacc hne
  dsimp only at hp; rw [hsuc] at hp; simp only [↓reduceIte] at hp
  change execStmtList oracle fields st ([_, _, _] ++ [_]) = _
  rw [execStmtList_append_continue _ hp, execStmtList_cons,
    exec_ite (by unfold evalExpr; rw [eval_localVar, lookupValue_bindValue_same, eval_literal]; rfl)]
  simp only [execStmtList_nil]; rfl

end VeritySolidCore.Direct.Bytes
