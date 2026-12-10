import VeritySolidCore.Direct.Bytes.PackedSlotSteps
import VeritySolidCore.Direct.Bytes.ByteCopyLoop
import VeritySolidCore.Direct.Bytes.WordCopyLoop
import VeritySolidCore.Direct.Bytes.Selector
import VeritySolidCore.Direct.Bytes.AbiEncode

/-!
# OpenZeppelin 5 `AccessManaged` modifier — model-side phases (a)–(e) (`AccessManagedModel`)

Reusable, variable-parameterized model-side execution lemmas for the OpenZeppelin 5
`AccessManaged` / `AuthorityUtils` modifier phases:
- (a) Reading the `authority` address from an ERC-7201 packed slot (`exec_amAuthorityRead`);
- (b) Extracting the 4-byte `bytes4` selector from a `BytesObs` buffer at a 32-byte-aligned
      pointer: empty revert when `cds < 4` (`exec_amSelector_short`) and `sel * 2 ^ 224` when
      `cds ≥ 4` (`exec_amSelector_ok`);
- (c) Constructing the 100-byte `canCall(address,address,bytes4)` staticcall payload via
      `allocBlock` (32 + 96 + 128) + `zeroFill` + two `byteCopy` loops (`exec_amCanCallPayload`);
- (d) Scratch zeroing + `yulMemoryStaticCall` + 2-word `(immediate, delay)` decode
      (`exec_amCanCallStaticCall`);
- (e) Unauthorized branch `requireError` 36-byte custom revert (`exec_amUnauthorizedRevert`).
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

abbrev MStmt := Compiler.CompilationModel.Stmt
abbrev MExpr := Compiler.CompilationModel.Expr

/-- 160-bit address mask (`2 ^ 160 - 1`). -/
def addrMask : Nat := 1461501637330902918203684832716283019655932542975

/-- Left-aligned `bytes4` mask (`0xffffffff << 224`). -/
def bytes4Mask : Nat :=
  115792089210356248756420345214020892766250353992003419616917011526809519390720

/-- `canCall(address,address,bytes4)` selector (`0xb7009613`), right-aligned. -/
def canCallSel : Nat := 3070268947

/-- `canCall(address,address,bytes4)` selector left-aligned in a 32-byte word. -/
def canCallSelWord : Nat :=
  82774287064928754332748592626856874836676816066280566536335158837758815895552

/-! ## Phase (a): authority address read from ERC-7201 slot -/

/-- Reading `authority` (`sload(amSlot) & addrMask`) into `outVar`. -/
theorem exec_amAuthorityRead {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {raw slotVar outVar : String} {amSlot : Nat}
    (hraw : RawField fields raw) (hs : amSlot < 2 ^ 256)
    (hl : lookupValue st.bindings slotVar = amSlot) :
    execStmt oracle fields st
      (.letVar outVar (.bitAnd (.storageArrayElement raw (.localVar slotVar)) (.literal addrMask))) =
      .continue { st with
        bindings := bindValue st.bindings outVar
          (laneOf (st.world.storageWords (.slot amSlot)).val 0 20) } := by
  have h1 : evalExpr oracle fields st (.localVar slotVar) = some amSlot := by
    rw [eval_localVar, hl]
  exact exec_letVar (eval_packedLaneRead (o := 0) (b := 20) hraw h1 hs (by decide) (by decide))

/-! ## Phase (b): 4-byte selector extraction from `BytesObs` -/

/-- The 10-statement selector slice + aligned load block emitted for `bytes4(data[0:4])`. -/
def amSelectorStmts (dataVar lenVar v5 v6 v7 v8 v9 v10 outVar : String) : List MStmt :=
  [.letVar v5 (.literal 0),
   .letVar v6 (.literal 4),
   .ite (.le (.localVar v5) (.localVar v6)) [] [.revertEmpty],
   .ite (.le (.localVar v6) (.localVar lenVar)) [] [.revertEmpty],
   .letVar v7 (.add (.localVar dataVar) (.localVar v5)),
   .letVar v8 (.sub (.localVar v6) (.localVar v5)),
   .letVar v9 (.bitOr
     (.shl (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8))
       (.mload (.bitAnd (.localVar v7) (.bitNot (.literal 31)))))
     (.shr (.sub (.literal 256) (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8)))
       (.mload (.add (.bitAnd (.localVar v7) (.bitNot (.literal 31))) (.literal 32))))),
   .letVar v10 (.bitAnd (.localVar v9) (.literal bytes4Mask)),
   .ite (.lt (.localVar v8) (.literal 4))
     [.assignVar v10 (.bitAnd (.localVar v10)
       (.shl (.mul (.literal 8) (.sub (.literal 4) (.localVar v8))) (.literal bytes4Mask)))] [],
   .letVar outVar (.localVar v10)]

/-- Helper: masking any 256-bit word `W` with `bytes4Mask` clears the low 224 bits. -/
private theorem bitAnd_bytes4Mask (W : Nat) (hW : W < 2 ^ 256) :
    W &&& bytes4Mask = (W / 2 ^ 224) * 2 ^ 224 := by
  have hmask : bytes4Mask = 2 ^ 224 * (2 ^ 32 - 1) := by unfold bytes4Mask; norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_mul, Nat.testBit_mul_two_pow]
  by_cases hi : 224 ≤ i
  · by_cases hi256 : i < 256
    · have h1 : (2 ^ 32 - 1).testBit (i - 224) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      rw [decide_eq_true hi, h1, Bool.and_true, Bool.true_and, Bool.and_true, Nat.testBit_div_two_pow]
      congr 1; omega
    · have hlt1 : W.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hW (Nat.pow_le_pow_right (by decide) (by omega)))
      have hdiv : W / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
      have hlt2 : (W / 2 ^ 224).testBit (i - 224) = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [decide_eq_true hi, hlt1, hlt2, Bool.false_and, Bool.and_false]
  · rw [decide_eq_false hi, Bool.false_and, Bool.and_false, Bool.false_and]

/-- Helper: `mload` at a 32-byte-aligned offset `p` masked with `bytes4Mask` yields
    `bytesToWordBE (cd.take 4) * 2 ^ 224`. -/
theorem mload_mask_bytes4 {w : Verity.ContractState} {p : Nat} {cd : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent w)
    (hobs : BytesObs w.byteMemory p cd) (hcd : 4 ≤ cd.length) :
    ((w.memory p).val &&& bytes4Mask) = bytesToWordBE (cd.take 4) * 2 ^ 224 := by
  have hmem : (w.memory p).val = (wordValue (fun i : Fin 32 => w.byteMemory.readByte (p + i))).val := by
    rw [hcoh p]; rfl
  rw [hmem]
  set W := (wordValue (fun i : Fin 32 => w.byteMemory.readByte (p + i))).val
  have hW : W < 2 ^ 256 := (wordValue _).isLt
  rw [bitAnd_bytes4Mask W hW]
  congr 1
  have hlt : W / 2 ^ 224 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by omega)
  have htake : cd.take 4 = wordToBytesBE 4 (W / 2 ^ 224) := by
    apply List.ext_getElem
    · simp [length_wordToBytesBE, hcd]
    · intro k hk1 hk2
      have hk4 : k < 4 := by simpa [length_wordToBytesBE] using hk2
      rw [getElem_wordToBytesBE, List.getElem_take, ← hobs k (by omega)]
      have hd := wordValue_dig (fun i : Fin 32 => w.byteMemory.readByte (p + i)) ⟨k, by omega⟩
      unfold dig at hd
      rw [← hd, Nat.div_div_eq_div_mul]
      have hpow : 2 ^ 224 * 256 ^ (3 - k) = 256 ^ (31 - k) := by
        have : (256 : Nat) = 2 ^ 8 := rfl
        rw [this, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      rw [hpow]
  rw [htake]
  have hsc := sc_selector (W / 2 ^ 224) []
  rw [List.append_nil, map_normByte_wordToBytesBE,
    List.take_of_length_le (by rw [length_wordToBytesBE]), Nat.mod_eq_of_lt hlt] at hsc
  exact hsc.symm

/-- Short calldata (`cds < 4`): `amSelectorStmts` reverts with empty data (`revertEmpty`). -/
theorem exec_amSelector_short {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {dataVar lenVar v5 v6 v7 v8 v9 v10 outVar : String} {cds : Nat}
    (hlen : lookupValue st.bindings lenVar = cds) (hshort : cds < 4)
    (h56 : v5 ≠ v6) (hl5 : lenVar ≠ v5) (hl6 : lenVar ≠ v6) :
    execStmtList oracle fields st (amSelectorStmts dataVar lenVar v5 v6 v7 v8 v9 v10 outVar) =
      .revertWithData [] := by
  unfold amSelectorStmts
  rw [execStmtList_cons, exec_letVar (lit_small (n := 0) (by norm_num))]; dsimp only
  rw [execStmtList_cons, exec_letVar (lit_small (n := 4) (by norm_num))]; dsimp only
  have hle1 : evalExpr oracle fields
      { st with bindings := bindValue (bindValue st.bindings v5 0) v6 4 }
      (.le (.localVar v5) (.localVar v6)) = some 1 := by
    unfold evalExpr
    rw [eval_localVar, eval_localVar, lookupValue_bindValue_other _ _ h56,
      lookupValue_bindValue_same, lookupValue_bindValue_same]; rfl
  rw [execStmtList_cons, exec_ite hle1]
  simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  have hle2 : evalExpr oracle fields
      { st with bindings := bindValue (bindValue st.bindings v5 0) v6 4 }
      (.le (.localVar v6) (.localVar lenVar)) = some 0 := by
    unfold evalExpr
    rw [eval_localVar, eval_localVar, lookupValue_bindValue_same,
      lookupValue_bindValue_other _ _ hl6, lookupValue_bindValue_other _ _ hl5, hlen]
    simp [Denote.boolWord, show ¬ (4 ≤ cds) by omega]
  rw [execStmtList_cons, exec_ite hle2]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execStmtList_cons, exec_revertEmpty]

private theorem bitAnd_not31_aligned {p : Nat} (hp32 : p % 32 = 0) (hp256 : p < 2 ^ 256) :
    p &&& (2 ^ 256 - 1 - 31) = p := by
  have hp : p = 2 ^ 5 * (p / 32) := by omega
  have hmask : 2 ^ 256 - 1 - 31 = 2 ^ 5 * (2 ^ 251 - 1) := by norm_num
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_mul]
  by_cases hi : i ≥ 5
  · by_cases hi256 : i < 256
    · have h1 : (2 ^ 251 - 1).testBit (i - 5) = true := by
        rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
      rw [decide_eq_true hi, h1, Bool.and_true, Bool.and_true]
    · have hlt : p.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hp256 (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [decide_eq_true hi, hlt, Bool.false_and]
  · rw [decide_eq_false hi, Bool.false_and, Bool.and_false, hp, Nat.testBit_two_pow_mul,
      decide_eq_false hi, Bool.false_and]

/-- Helper for evaluating `t9` in `amSelectorStmts` when `p % 32 = 0` and `p + 32 < 2 ^ 256`. -/
private theorem eval_aligned_t9 {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v7 : String} {p : Nat} (hv7 : lookupValue st.bindings v7 = p)
    (hp32 : p % 32 = 0) (hp256 : p + 32 < 2 ^ 256) :
    evalExpr oracle fields st (.bitOr
      (.shl (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8))
        (.mload (.bitAnd (.localVar v7) (.bitNot (.literal 31)))))
      (.shr (.sub (.literal 256) (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8)))
        (.mload (.add (.bitAnd (.localVar v7) (.bitNot (.literal 31))) (.literal 32))))) =
      some (st.world.memory p).val := by
  have h31 : p &&& 31 = 0 := by
    have : (31 : Nat) = 2 ^ 5 - 1 := rfl; rw [this, Nat.and_two_pow_sub_one_eq_mod]; exact hp32
  have hand31 : evalExpr oracle fields st (.bitAnd (.localVar v7) (.literal 31)) = some 0 := by
    rw [eval_bitAnd (eval_localVar _) (lit_small (by norm_num)), hv7,
      uint256_and_val (by omega) (by norm_num), h31]
  have hmul0 : evalExpr oracle fields st (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8)) =
      some 0 := by rw [eval_mul hand31 (lit_small (by norm_num))]; rfl
  have hnot31 : evalExpr oracle fields st (.bitNot (.literal 31)) = some (2 ^ 256 - 1 - 31) := by
    unfold evalExpr; rw [eval_literal]; rfl
  have hbase : evalExpr oracle fields st (.bitAnd (.localVar v7) (.bitNot (.literal 31))) = some p := by
    rw [eval_bitAnd (eval_localVar _) hnot31, hv7, uint256_and_val (by omega) (by norm_num),
      bitAnd_not31_aligned hp32 (by omega)]
  have hshl : evalExpr oracle fields st (.shl (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8))
      (.mload (.bitAnd (.localVar v7) (.bitNot (.literal 31))))) = some (st.world.memory p).val := by
    rw [eval_shl hmul0 (eval_mload hbase)]
    have hltp : (st.world.memory p).val < 2 ^ 256 := (st.world.memory p).isLt
    simp only [Verity.Core.Uint256.shl, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt hltp, Nat.zero_mod, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hltp]
  have hsub : evalExpr oracle fields st (.sub (.literal 256)
      (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8))) = some 256 := by
    rw [eval_sub (lit_small (by norm_num)) hmul0]; rfl
  have hadd32 : evalExpr oracle fields st (.add (.bitAnd (.localVar v7) (.bitNot (.literal 31)))
      (.literal 32)) = some (p + 32) := by
    rw [eval_add hbase (lit_small (by norm_num)), u_add (by omega)]
  have hshr : evalExpr oracle fields st (.shr (.sub (.literal 256)
      (.mul (.bitAnd (.localVar v7) (.literal 31)) (.literal 8)))
      (.mload (.add (.bitAnd (.localVar v7) (.bitNot (.literal 31))) (.literal 32)))) = some 0 := by
    rw [eval_shr hsub (eval_mload hadd32)]
    simp only [Verity.Core.Uint256.shr, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
      Verity.Core.UINT256_MODULUS, Nat.shiftRight_eq_div_pow]
    have hlt : (st.world.memory (p + 32)).val < 2 ^ 256 := (st.world.memory (p + 32)).isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by norm_num : 256 < 2 ^ 256), Nat.div_eq_of_lt hlt]
  unfold evalExpr; rw [hshl, hshr]; simp only [bind, Option.bind, pure]
  rw [uint256_or_val (st.world.memory p).isLt (by norm_num), Nat.or_zero]

private theorem exec_amSelector_ok_prefix {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {dataVar lenVar v5 v6 v7 v8 : String} {p : Nat} {cd : List Nat}
    (hcd : 4 ≤ cd.length) (hdata : lookupValue st.bindings dataVar = p)
    (hlen : lookupValue st.bindings lenVar = cd.length) (hp256 : p + 32 < 2 ^ 256)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7) (h67 : v6 ≠ v7)
    (hd5 : dataVar ≠ v5) (hd6 : dataVar ≠ v6) (hl5 : lenVar ≠ v5) (hl6 : lenVar ≠ v6) :
    let s2 : DenoteState := { st with bindings := bindValue (bindValue st.bindings v5 0) v6 4 }
    let s3 : DenoteState := { s2 with bindings := bindValue s2.bindings v7 p }
    let s4 : DenoteState := { s3 with bindings := bindValue s3.bindings v8 4 }
    execStmtList oracle fields st
      [.letVar v5 (.literal 0), .letVar v6 (.literal 4),
       .ite (.le (.localVar v5) (.localVar v6)) [] [.revertEmpty],
       .ite (.le (.localVar v6) (.localVar lenVar)) [] [.revertEmpty],
       .letVar v7 (.add (.localVar dataVar) (.localVar v5)),
       .letVar v8 (.sub (.localVar v6) (.localVar v5))] = .continue s4 := by
  intro s2 s3 s4
  rw [execStmtList_cons, exec_letVar (lit_small (n := 0) (by norm_num))]; dsimp only
  rw [execStmtList_cons, exec_letVar (lit_small (n := 4) (by norm_num))]; dsimp only
  have hle1 : evalExpr oracle fields s2 (.le (.localVar v5) (.localVar v6)) = some 1 := by
    unfold evalExpr; rw [eval_localVar, eval_localVar, lookupValue_bindValue_other _ _ h56,
      lookupValue_bindValue_same, lookupValue_bindValue_same]; rfl
  rw [execStmtList_cons, exec_ite hle1]
  simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  have hle2 : evalExpr oracle fields s2 (.le (.localVar v6) (.localVar lenVar)) = some 1 := by
    unfold evalExpr; rw [eval_localVar, eval_localVar, lookupValue_bindValue_same,
      lookupValue_bindValue_other _ _ hl6, lookupValue_bindValue_other _ _ hl5, hlen]
    simp [Denote.boolWord, hcd]
  rw [execStmtList_cons, exec_ite hle2]
  simp only [bne_iff_ne, ne_eq, Nat.one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]
  have hadd : evalExpr oracle fields s2 (.add (.localVar dataVar) (.localVar v5)) = some p := by
    rw [eval_add (eval_localVar _) (eval_localVar _), lookupValue_bindValue_other _ _ hd6,
      lookupValue_bindValue_other _ _ hd5, hdata, lookupValue_bindValue_other _ _ h56,
      lookupValue_bindValue_same, u_add (by omega), Nat.add_zero]
  rw [execStmtList_cons, exec_letVar hadd]; dsimp only
  have hsub : evalExpr oracle fields s3 (.sub (.localVar v6) (.localVar v5)) = some 4 := by
    rw [eval_sub (eval_localVar _) (eval_localVar _), lookupValue_bindValue_other _ _ h67,
      lookupValue_bindValue_same, lookupValue_bindValue_other _ _ h57,
      lookupValue_bindValue_other _ _ h56, lookupValue_bindValue_same]; rfl
  rw [execStmtList_cons, exec_letVar hsub]; rfl

/-- Normal calldata (`4 ≤ cd.length`): `amSelectorStmts` continues, preserving `st.world` and
    binding `outVar` to `bytesToWordBE (cd.take 4) * 2 ^ 224`. -/
theorem exec_amSelector_ok {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {dataVar lenVar v5 v6 v7 v8 v9 v10 outVar : String} {p : Nat} {cd : List Nat}
    (hcoh : Compiler.CompilationModel.PhysicalMemory.Coherent st.world)
    (hobs : BytesObs st.world.byteMemory p cd) (hcd : 4 ≤ cd.length)
    (hdata : lookupValue st.bindings dataVar = p) (hlen : lookupValue st.bindings lenVar = cd.length)
    (hp32 : p % 32 = 0) (hp256 : p + 32 < 2 ^ 256)
    (hfresh : [v5, v6, v7, v8, v9, v10, outVar].Nodup ∧
      dataVar ∉ [v5, v6, v7, v8, v9, v10, outVar] ∧ lenVar ∉ [v5, v6, v7, v8, v9, v10, outVar]) :
    ∃ bs, execStmtList oracle fields st (amSelectorStmts dataVar lenVar v5 v6 v7 v8 v9 v10 outVar) =
        .continue { st with bindings := bs } ∧
      lookupValue bs outVar = bytesToWordBE (cd.take 4) * 2 ^ 224 ∧
      (∀ y, y ∉ [v5, v6, v7, v8, v9, v10, outVar] → lookupValue bs y = lookupValue st.bindings y) := by
  obtain ⟨hnd, hdN, hlN⟩ := hfresh
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd hdN hlN
  set s2 : DenoteState := { st with bindings := bindValue (bindValue st.bindings v5 0) v6 4 }
  set s3 : DenoteState := { s2 with bindings := bindValue s2.bindings v7 p }
  set s4 : DenoteState := { s3 with bindings := bindValue s3.bindings v8 4 }
  set s5 : DenoteState := { s4 with bindings := bindValue s4.bindings v9 (st.world.memory p).val }
  set s6 : DenoteState := { s5 with bindings := bindValue s5.bindings v10 (bytesToWordBE (cd.take 4) * 2 ^ 224) }
  have hpre := exec_amSelector_ok_prefix (oracle := oracle) (fields := fields) (v8 := v8) hcd hdata hlen hp256
    hnd.1.1 hnd.1.2.1 hnd.2.1.1 hdN.1 hdN.2.1 hlN.1 hlN.2.1
  unfold amSelectorStmts
  change ∃ bs, execStmtList oracle fields st ([_, _, _, _, _, _] ++ [_, _, _, _]) = _ ∧ _
  rw [execStmtList_append_continue _ hpre]
  have ht9 := eval_aligned_t9 (oracle := oracle) (fields := fields) (st := s4) (v7 := v7) (p := p)
    (by rw [lookupValue_bindValue_other _ _ hnd.2.2.1.1, lookupValue_bindValue_same]) hp32 hp256
  rw [execStmtList_cons, exec_letVar ht9]; dsimp only
  have ht10 : evalExpr oracle fields s5 (.bitAnd (.localVar v9) (.literal bytes4Mask)) = some (bytesToWordBE (cd.take 4) * 2 ^ 224) := by
    rw [eval_bitAnd (eval_localVar _) (lit_small (by unfold bytes4Mask; norm_num)),
      lookupValue_bindValue_same, uint256_and_val (st.world.memory p).isLt (by unfold bytes4Mask; norm_num), mload_mask_bytes4 hcoh hobs hcd]
  rw [execStmtList_cons, exec_letVar ht10]; dsimp only
  have hlt4 : evalExpr oracle fields s6 (.lt (.localVar v8) (.literal 4)) = some 0 := by
    rw [eval_lt (eval_localVar _) (lit_small (by norm_num)),
      lookupValue_bindValue_other _ _ hnd.2.2.2.1.2.1, lookupValue_bindValue_other _ _ hnd.2.2.2.1.1, lookupValue_bindValue_same]; rfl
  rw [execStmtList_cons, exec_ite hlt4]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, execStmtList_nil]
  rw [execStmtList_cons, exec_letVar (by rw [eval_localVar, lookupValue_bindValue_same])]; dsimp only; rw [execStmtList_nil]
  refine ⟨_, rfl, lookupValue_bindValue_same _ _ _, fun y hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
  simp only [s6, s5, s4, s3, s2, lookupValue_bindValue_other _ _ hy.2.2.2.2.2.2,
    lookupValue_bindValue_other _ _ hy.2.2.2.2.2.1, lookupValue_bindValue_other _ _ hy.2.2.2.2.1,
    lookupValue_bindValue_other _ _ hy.2.2.2.1, lookupValue_bindValue_other _ _ hy.2.2.1,
    lookupValue_bindValue_other _ _ hy.2.1, lookupValue_bindValue_other _ _ hy.1]

/-! ## Phase (c): 100-byte `canCall` payload construction -/

/-- The 100-byte `canCall(address,address,bytes4)` payload bytes. -/
def canCallPayloadBytes (caller self sel : Nat) : List Nat :=
  wordToBytesBE 4 canCallSel ++ w32 caller ++ w32 self ++
    (wordToBytesBE 4 sel ++ List.replicate 28 0)

theorem length_canCallPayloadBytes (caller self sel : Nat) :
    (canCallPayloadBytes caller self sel).length = 100 := by
  simp [canCallPayloadBytes, length_wordToBytesBE, w32, SolidCore.Solidity.Source.wordBytes]

/-- Building the 100-byte `canCall` payload from `fp`:
    alloc 32 (`sel`), alloc 96 (`caller, self, fnSel`), alloc 128 + zeroFill + 2 byteCopy loops. -/
def amCanCallPayloadStmts (fnSelVar v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
    data1Var len1Var : String) : List MStmt :=
  allocBlock v13 v14 (.literal 32) ++
  [.mstore (.add (.localVar v13) (.literal 0)) (.literal canCallSelWord)] ++
  allocBlock v15 v16 (.literal 96) ++
  [.mstore (.add (.localVar v15) (.literal 0)) (.bitAnd .caller (.literal addrMask)),
   .mstore (.add (.localVar v15) (.literal 32)) (.bitAnd .contractAddress (.literal addrMask)),
   .mstore (.add (.localVar v15) (.literal 64)) (.bitAnd (.localVar fnSelVar) (.literal bytes4Mask)),
   .letVar v17 (.literal 100)] ++
  allocBlock v18 v19 (.mul (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) (.literal 32)) ++
  [.forEach v20 (.div (.add (.localVar v17) (.literal 31)) (.literal 32)) (zeroFillBody v20 v18),
   .letVar v21 (.literal 0),
   .forEach v22 (.literal 4) (cpBody v22 v23 v24 v13 v18 (.localVar v21)),
   .assignVar v21 (.add (.localVar v21) (.literal 4)),
   .forEach v25 (.literal 96) (cpBody v25 v26 v27 v15 v18 (.localVar v21)),
   .assignVar v21 (.add (.localVar v21) (.literal 96)),
   .letVar data1Var (.localVar v18),
   .letVar len1Var (.localVar v17)]

/-- Helper: `w32 (sel * 2 ^ 224) = wordToBytesBE 4 sel ++ List.replicate 28 0` when `sel < 2 ^ 32`. -/
theorem w32_shift224 (sel : Nat) :
    w32 (sel * 2 ^ 224) = wordToBytesBE 4 sel ++ List.replicate 28 0 := by
  have h1 := fixedBytes_eq_word 4 sel (by decide)
  simpa [w32, Nat.mul_comm] using h1.symm

/-! ## Phase (d) & (e): `staticcall` decode + unauthorized custom error revert -/

/-- The `mstore(0,0); mstore(32,0); ecm yulMemoryStaticCall; if ok { decode }` block. -/
def amCanCallStaticCallStmts (authVar data1Var len1Var okVar immVar delayVar imm1Var delay1Var : String) :
    List MStmt :=
  [.mstore (.literal 0) (.literal 0),
   .mstore (.literal 32) (.literal 0),
   .ecm (Compiler.ECM.YulMemoryCall.module true okVar)
     [.localVar authVar, .localVar data1Var, .localVar len1Var, .literal 0, .literal 64],
   .ite (.logicalNot (.eq (.bitAnd (.localVar okVar) (.literal 1)) (.literal 0)))
     [.assignVar immVar (.mload (.literal 0)),
      .assignVar delayVar (.mload (.literal 32)),
      .assignVar delayVar (.mul (.localVar delayVar) (.logicalNot (.shr (.literal 32) (.localVar delayVar))))]
     [],
   .letVar imm1Var (.localVar immVar),
   .letVar delay1Var (.localVar delayVar)]

/-- Executing the unauthorized custom error revert:
    `letVar v (caller & addrMask); requireError 0 errName [v]`. -/
theorem exec_amUnauthorizedRevert {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {v errName : String}
    (herr : st.errors.filter (·.name == errName) = [⟨errName, [.address]⟩]) :
    execStmtList oracle fields st
      [.letVar v (.bitAnd .caller (.literal addrMask)),
       .requireError (.literal 0) errName [.localVar v]] =
      .revertWithData
        ((wordBytes (oracleBytesHash oracle (errName ++ "(address)").toUTF8.data.toList)).take 4 ++
          wordBytes st.world.sender.val) := by
  have h160 : st.world.sender.val < 2 ^ 160 := st.world.sender.isLt
  have hmask : addrMask = 2 ^ 160 - 1 := by decide
  have hcal : evalExpr oracle fields st (.bitAnd .caller (.literal addrMask)) =
      some st.world.sender.val := by
    rw [eval_bitAnd (by rfl) (lit_small (by unfold addrMask; norm_num)),
      uint256_and_val (by omega) (by unfold addrMask; norm_num), hmask,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]
  rw [execStmtList_cons, exec_letVar hcal]; dsimp only
  rw [execStmtList_cons]
  have hreq : execStmt oracle fields
      { st with bindings := bindValue st.bindings v st.world.sender.val }
      (.requireError (.literal 0) errName [.localVar v]) =
      .revertWithData
        ((wordBytes (oracleBytesHash oracle (errName ++ "(address)").toUTF8.data.toList)).take 4 ++
          wordBytes st.world.sender.val) := by
    unfold execStmt
    rw [eval_literal, show evalExprList oracle fields _ [.localVar v] = some [st.world.sender.val] by
      simp [evalExprList, eval_localVar]]
    have hmap : List.mapM customErrorScalarType [ParamType.address] = some ["address"] := rfl
    have h0 : ((Verity.Core.Uint256.ofNat 0).val != 0) = false := rfl
    have hint : String.intercalate "," ["address"] = "address" := rfl
    have hsig : errName ++ "(" ++ "address" ++ ")" = errName ++ "(address)" := by
      simp [String.append_assoc]
    have hmod : st.world.sender.val % 2 ^ 256 &&& (2 ^ 160 - 1) = st.world.sender.val := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h160]
    simp only [wordNormalize, customErrorBytes, herr, List.length_cons, List.length_nil,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h0, Option.bind_eq_bind, Option.pure_def,
      hmap, Option.bind_some, hint, customErrorArgWord, Compiler.Constants.addressMask,
      List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hsig, oracleBytesHash]
    have hmod' : st.world.sender.val % 115792089237316195423570985008687907853269984665640564039457584007913129639936 &&&
        1461501637330902918203684832716283019655932542975 = st.world.sender.val := hmod
    rw [hmod']
  rw [hreq]

end VeritySolidCore.Direct.Bytes
