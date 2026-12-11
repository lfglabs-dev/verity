import VeritySolidCore.Direct.Bytes.AbiEncode
import VeritySolidCore.Direct.Bytes.CalldataCopy
import VeritySolidCore.Direct.Bytes.FreePtrAlloc
import VeritySolidCore.Direct.Entry
import VeritySolidCore.Direct.CertStmtSound

/-!
# Direct entry checker for `(uint256, uint256, address, address, bytes calldata)` with static 1-word `abi.decode`

Certifies void entry points taking four static words (`uint256, uint256, address, address`) and
one trailing `bytes calldata` argument, executing an optional pre-decode statement (e.g. `_checkCaller()`),
decoding one static `bool` or `uint256` word from the `bytes calldata`, and calling an internal
body certified by `chkStmt`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST
open Compiler.Proofs.SolidityImport.SolAST.CertChecker
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ModularCalls
open Compiler.CompilationModel.PhysicalMemory
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

set_option autoImplicit false

/-! ## ABI calldata hypothesis for `(uint256, uint256, address, address, bytes)` -/

/-- Well-formed ABI calldata for `(w0 : uint256, w1 : uint256, w2 : address, w3 : address, bs : bytes)`. -/
structure CdDecodeCalldata (world : Verity.ContractState) (w0 w1 w2 w3 : Nat) (bs : List Nat) : Prop where
  hw0 : w0 < 2 ^ 256
  hw1 : w1 < 2 ^ 256
  hw2 : w2 < 2 ^ 160
  hw3 : w3 < 2 ^ 160
  hbs : ∀ b ∈ bs, b < 256
  hlen : bs.length < 2 ^ 64
  hsz_lo : 196 + bs.length ≤ world.calldataSize.val
  hsz_hi : world.calldataSize.val < 2 ^ 255
  hcd0 : world.calldata[0]? = some w0
  hcd1 : world.calldata[1]? = some w1
  hcd2 : world.calldata[2]? = some w2
  hcd3 : world.calldata[3]? = some w3
  hcd4 : world.calldata[4]? = some 160
  hcd5 : world.calldata[5]? = some bs.length
  hcd6 : 32 ≤ bs.length → world.calldata[6]? = some (bytesToWordBE (bs.take 32))

/-! ## Model prefix & decode templates -/

/-- The 16-statement ABI entry prologue for `(uint256, uint256, address, address, bytes calldata)`. -/
def cdDecodePrologue (t0 t1 t2 t3 toff tbase tlen tptr : String) : List MStmt :=
  [ .mstore (.literal 64) (.literal 128),
    .letVar t0 (.calldataload (.literal 4)),
    .letVar t1 (.calldataload (.literal 36)),
    .ite (.lt (.calldataload (.literal 68)) (.literal (2 ^ 160))) [] [.revertEmpty],
    .letVar t2 (.calldataload (.literal 68)),
    .ite (.lt (.calldataload (.literal 100)) (.literal (2 ^ 160))) [] [.revertEmpty],
    .letVar t3 (.calldataload (.literal 100)),
    .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
    .letVar toff (.calldataload (.literal 132)),
    .ite (.le (.localVar toff) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
    .letVar tbase (.add (.literal 4) (.localVar toff)),
    .ite (.slt (.add (.localVar tbase) (.literal 31)) .calldatasize) [] [.revertEmpty],
    .letVar tlen (.calldataload (.localVar tbase)),
    .ite (.le (.localVar tlen) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
    .letVar tptr (.add (.localVar tbase) (.literal 32)),
    .ite (.le (.add (.localVar tptr) (.localVar tlen)) .calldatasize) [] [.revertEmpty] ]

/-- The 11- or 12-statement static 1-word `abi.decode(bytes, (bool | uint256))` model slice. -/
def cdDecodeWordStmts (isBool : Bool) (tptr tlen dp dl p q dv dec : String) : List MStmt :=
  [ .letVar dp (.localVar tptr),
    .letVar dl (.localVar tlen),
    .ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty] ] ++
  allocFmpStmts p q 32 ++
  [ .letVar dv (.calldataload (.localVar dp)) ] ++
  (if isBool then [.ite (.lt (.localVar dv) (.literal 2)) [] [.revertEmpty]] else []) ++
  [ .mstore (.add (.localVar p) (.literal 0)) (.localVar dv),
    .letVar dec (.localVar dv) ]

/-! ## SolidCore `abi.decode` 1-word evaluation lemmas -/

private theorem abiCleanup_bool_eq (v : Nat) :
    AbiCleanup.accepts .none (Value.word (SolidCore.Solidity.Shared.norm v)) = true := by
  simp [AbiCleanup.accepts]

theorem norm_bytesToWordBE_lt (bs : List Nat) :
    bytesToWordBE (bs.take 32) < 2 ^ 256 :=
  VeritySolidCore.Core.norm_lt _

private theorem map_normByte_eq {bs : List Nat} (h : ∀ b ∈ bs, b < 256) :
    bs.map normByte = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb : b < 256 := h b (List.mem_cons_self ..)
    simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt hb,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem decode_tuple_uint256_ok (p : Nat) {bs : List Nat} (hbs : ∀ b ∈ bs, b < 256) (h32 : 32 ≤ bs.length) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.tuple [Ty.uint256]]
      [AbiCleanup.tuple [AbiCleanup.uint 256]] bs =
      .ok [Value.tuple [Value.word (bytesToWordBE (bs.take 32))]] := by
  have hn : ¬ bs.length < 32 := by omega
  have hbt : (bs.take 32).map normByte = bs.take 32 :=
    map_normByte_eq (fun b hb => hbs b (List.mem_of_mem_take hb))
  have hlt := norm_bytesToWordBE_lt bs
  have hnr : SolidCore.Solidity.Shared.norm (bytesToWordBE (bs.take 32)) = bytesToWordBE (bs.take 32) :=
    VeritySolidCore.Core.norm_of_lt hlt
  have hge : ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      bytesToWordBE (bs.take 32)) := Nat.not_le.mpr (lt_of_lt_of_eq hlt (by norm_num))
  simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
    Ty.staticAbiHeadWords?, Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, Ty.listAbiDecodeFuel,
    abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
    abiDecodeValueAt?, abiDecodeValueAtWithFuel?, abiDecodeValueAtWithFuel?.decodeTupleValues?,
    Ty.abiDecodeFuel, Ty.isDynamicAbi, readWord?, readBytes?, abiDecodeOpt,
    AbiCleanups.accept, AbiCleanup.accepts, SolidCore.Solidity.Source.wordBytes,
    h32, hn, hbt, hnr, hge, bind, Except.bind, pure, Except.pure]

private theorem decode_tuple_bool_ok (p : Nat) {bs : List Nat} (hbs : ∀ b ∈ bs, b < 256)
    (h32 : 32 ≤ bs.length) (hb2 : bytesToWordBE (bs.take 32) < 2) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.tuple [Ty.bool]]
      [AbiCleanup.tuple [AbiCleanup.none]] bs =
      .ok [Value.tuple [Value.word (bytesToWordBE (bs.take 32))]] := by
  have hn : ¬ bs.length < 32 := by omega
  have hbt : (bs.take 32).map normByte = bs.take 32 :=
    map_normByte_eq (fun b hb => hbs b (List.mem_of_mem_take hb))
  have hlt := norm_bytesToWordBE_lt bs
  have hnr : SolidCore.Solidity.Shared.norm (bytesToWordBE (bs.take 32)) = bytesToWordBE (bs.take 32) :=
    VeritySolidCore.Core.norm_of_lt hlt
  have hcase : bytesToWordBE (bs.take 32) = 0 ∨ bytesToWordBE (bs.take 32) = 1 := by
    cases h : bytesToWordBE (bs.take 32) with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ k => rw [h] at hb2; exact absurd hb2 (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))
  rcases hcase with h0 | h1
  · simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
      Ty.staticAbiHeadWords?, Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, Ty.listAbiDecodeFuel,
      abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
      abiDecodeValueAt?, abiDecodeValueAtWithFuel?, abiDecodeValueAtWithFuel?.decodeTupleValues?,
      Ty.abiDecodeFuel, Ty.isDynamicAbi, readWord?, readBytes?, abiDecodeOpt,
      AbiCleanups.accept, AbiCleanup.accepts, SolidCore.Solidity.Source.wordBytes,
      h32, hn, hbt, h0, wordEq, SolidCore.Solidity.Shared.norm,
      VeritySolidCore.Core.wordModulus_eq, bind, Except.bind, pure, Except.pure]
  · simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
      Ty.staticAbiHeadWords?, Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, Ty.listAbiDecodeFuel,
      abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
      abiDecodeValueAt?, abiDecodeValueAtWithFuel?, abiDecodeValueAtWithFuel?.decodeTupleValues?,
      Ty.abiDecodeFuel, Ty.isDynamicAbi, readWord?, readBytes?, abiDecodeOpt,
      AbiCleanups.accept, AbiCleanup.accepts, SolidCore.Solidity.Source.wordBytes,
      h32, hn, hbt, h1, wordEq, SolidCore.Solidity.Shared.norm,
      VeritySolidCore.Core.wordModulus_eq, bind, Except.bind, pure, Except.pure]

private theorem decode_tuple_short (p : Nat) {ty : Ty} {cl : AbiCleanup} {bs : List Nat}
    (hty : ty = .bool ∨ ty = .uint256) (hshort : bs.length < 32) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.tuple [ty]] [AbiCleanup.tuple [cl]] bs =
      .error .empty := by
  rcases hty with rfl | rfl <;>
    simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
      Ty.staticAbiHeadWords?, Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, Ty.isDynamicAbi,
      abiDecodeOpt, SolidCore.Solidity.Source.wordBytes, abiCheckTopLevelAllocationAt?,
      hshort, bind, Except.bind]

private theorem decode_tuple_bool_bad (p : Nat) {bs : List Nat} (hbs : ∀ b ∈ bs, b < 256)
    (h32 : 32 ≤ bs.length) (hge : 2 ≤ bytesToWordBE (bs.take 32)) :
    abiDecodeValuesWithCleanupsAtExcept? p [Ty.tuple [Ty.bool]]
      [AbiCleanup.tuple [AbiCleanup.none]] bs = .error .empty := by
  have hn : ¬ bs.length < 32 := by omega
  have hbt : (bs.take 32).map normByte = bs.take 32 :=
    map_normByte_eq (fun b hb => hbs b (List.mem_of_mem_take hb))
  have hlt := norm_bytesToWordBE_lt bs
  have hnr : SolidCore.Solidity.Shared.norm (bytesToWordBE (bs.take 32)) = bytesToWordBE (bs.take 32) :=
    VeritySolidCore.Core.norm_of_lt hlt
  have hne0 : wordEq (bytesToWordBE (bs.take 32)) 0 = false := by
    simp only [wordEq, hnr, SolidCore.Solidity.Shared.norm, VeritySolidCore.Core.wordModulus_eq,
      Nat.mod_eq_of_lt hlt, Nat.zero_mod, beq_eq_false_iff_ne]
    intro h; rw [h] at hge; exact absurd hge (by decide)
  have hne1 : wordEq (bytesToWordBE (bs.take 32)) 1 = false := by
    simp only [wordEq, hnr, SolidCore.Solidity.Shared.norm, VeritySolidCore.Core.wordModulus_eq,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 1 < 2 ^ 256 by decide), beq_eq_false_iff_ne]
    intro h; rw [h] at hge; exact absurd hge (by decide)
  simp [abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, Ty.abiHeadWords?,
    Ty.staticAbiHeadWords?, Ty.listHasDynamicAbi, Ty.listStaticAbiHeadWords?, Ty.listAbiDecodeFuel,
    abiDecodeValuesWithCleanupsAux?, abiCheckTopLevelAllocationAt?,
    abiDecodeValueAt?, abiDecodeValueAtWithFuel?, abiDecodeValueAtWithFuel?.decodeTupleValues?,
    Ty.abiDecodeFuel, Ty.isDynamicAbi, readWord?, readBytes?, abiDecodeOpt,
    SolidCore.Solidity.Source.wordBytes, h32, hn, hbt, hne0, hne1, bind, Except.bind, pure, Except.pure]

/-! ## SolidCore `varDecl` of `abi.decode(bytesParam, (bool | uint256))[0]` -/

/-- SolidCore expression for `abi.decode(bytesParam, (bool | uint256))` element 0. -/
def cdDecodeCExpr (isBool : Bool) (bytesParam : String) : CExpr :=
  let core : CExpr := .index
    (.abiDecode [Ty.tuple [if isBool then .bool else .uint256]]
      [AbiCleanup.tuple [if isBool then .none else .uint 256]]
      (.var bytesParam))
    (.word 0)
  if isBool then core else .castOp .uintCleanup 256 core

private theorem eval_abiDecode_tuple_ok {ctx : Context} {rt : Runtime} {ty : Ty} {cl : AbiCleanup}
    {bytesParam : String} {bs : List Nat} {w : Nat}
    (hlk : rt.lookupLocal? bytesParam = some (Value.bytes bs))
    (hbs : ∀ b ∈ bs, b < 256)
    (hdec : abiDecodeValuesWithCleanupsAtExcept? rt.nextMemoryByte [Ty.tuple [ty]] [AbiCleanup.tuple [cl]] bs =
      .ok [Value.tuple [Value.word w]]) :
    ExprEvals ctx rt (.index (.abiDecode [Ty.tuple [ty]] [AbiCleanup.tuple [cl]] (.var bytesParam)) (.word 0))
      (Value.word w) rt := by
  have hnb : rt.lookupStorageBase? bytesParam = none := by simp [Runtime.lookupStorageBase?, hlk]
  have hvar := exprEvals_var (ctx := ctx) hnb hlk rfl
  have habi : ExprEvals ctx rt (.abiDecode [Ty.tuple [ty]] [AbiCleanup.tuple [cl]] (.var bytesParam))
      (Value.tuple [Value.word w]) rt := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]
    have hv := hvar g (by simp [Expr.orderFuel] at hf ⊢; omega)
    simp [hv, Value.asBytes?, map_normByte_eq hbs, hdec, Value.forceAbiLazy, solidcore_simps]
  intro f hf
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 4 := ⟨f - 4, by simp [Expr.orderFuel] at hf; omega⟩
  rw [Expr.evalFuel.eq_def]
  have ha := habi (g + 2) (by simp [Expr.orderFuel] at hf ⊢; omega)
  have hw := exprEvals_word ctx rt 0 (g + 1) (by simp [Expr.orderFuel] at hf ⊢; omega)
  have hlst : Expr.evalListFuel (g + 3) ctx rt
      [.abiDecode [Ty.tuple [ty]] [AbiCleanup.tuple [cl]] (.var bytesParam), .word 0] =
      pure ([Value.tuple [Value.word w], Value.word 0], rt) := by
    rw [Expr.evalListFuel.eq_def]; simp only [ha, solidcore_simps]
    rw [Expr.evalListFuel.eq_def]; simp only [hw, normWord, solidcore_simps]
    rw [Expr.evalListFuel.eq_def]; simp [solidcore_simps]
  simp [Expr.hasStorageRoot, Expr.hasStorageRefRoot, hlst,
    Value.forceAbiLazy, Value.expectWord, Value.index?, listGet?, Runtime.derefMemoryValue,
    Runtime.derefMemoryValueWithFuel, norm_of_lt (show 0 < 2 ^ 256 by decide), solidcore_simps]

theorem eval_cdDecodeCExpr_ok {ctx : Context} {rt : Runtime} {isBool : Bool}
    {bytesParam : String} {bs : List Nat}
    (hlk : rt.lookupLocal? bytesParam = some (Value.bytes bs))
    (hbs : ∀ b ∈ bs, b < 256) (h32 : 32 ≤ bs.length)
    (hb : isBool = true → bytesToWordBE (bs.take 32) < 2) :
    ExprEvals ctx rt (cdDecodeCExpr isBool bytesParam)
      (Value.word (bytesToWordBE (bs.take 32))) rt := by
  cases isBool
  · exact exprEvals_uintCleanup (eval_abiDecode_tuple_ok hlk hbs (decode_tuple_uint256_ok rt.nextMemoryByte hbs h32))
      (uintCleanup_word_of_lt (by decide) (by decide) (norm_bytesToWordBE_lt bs))
  · exact eval_abiDecode_tuple_ok hlk hbs (decode_tuple_bool_ok rt.nextMemoryByte hbs h32 (hb rfl))

theorem eval_cdDecodeCExpr_rev {ctx : Context} {rt : Runtime} {isBool : Bool}
    {bytesParam : String} {bs : List Nat}
    (hlk : rt.lookupLocal? bytesParam = some (Value.bytes bs))
    (hbs : ∀ b ∈ bs, b < 256)
    (hbad : bs.length < 32 ∨ (isBool = true ∧ 2 ≤ bytesToWordBE (bs.take 32))) :
    ExprReverts ctx rt (cdDecodeCExpr isBool bytesParam) .empty := by
  have hnb : rt.lookupStorageBase? bytesParam = none := by simp [Runtime.lookupStorageBase?, hlk]
  have hvar := exprEvals_var (ctx := ctx) hnb hlk rfl
  have hdec : abiDecodeValuesWithCleanupsAtExcept? rt.nextMemoryByte
      [Ty.tuple [if isBool then .bool else .uint256]]
      [AbiCleanup.tuple [if isBool then .none else .uint 256]] bs = .error .empty := by
    by_cases hshort : bs.length < 32
    · exact decode_tuple_short rt.nextMemoryByte (by cases isBool <;> simp) hshort
    · rcases hbad with h' | ⟨rfl, hge⟩
      · exact absurd h' hshort
      · exact decode_tuple_bool_bad rt.nextMemoryByte hbs (by omega) hge
  have habi : ExprReverts ctx rt (.abiDecode [Ty.tuple [if isBool then .bool else .uint256]]
      [AbiCleanup.tuple [if isBool then .none else .uint 256]] (.var bytesParam)) .empty := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]
    have hv := hvar g (by simp [Expr.orderFuel] at hf ⊢; omega)
    simp [hv, Value.asBytes?, map_normByte_eq hbs, hdec, Value.forceAbiLazy, solidcore_simps]
  have hidx : ExprReverts ctx rt (.index (.abiDecode [Ty.tuple [if isBool then .bool else .uint256]]
      [AbiCleanup.tuple [if isBool then .none else .uint 256]] (.var bytesParam)) (.word 0)) .empty := by
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 2 := ⟨f - 2, by simp [Expr.orderFuel] at hf; omega⟩
    rw [Expr.evalFuel.eq_def]
    have ha := habi g (by simp [Expr.orderFuel] at hf ⊢; omega)
    have hlst : Expr.evalListFuel (g + 1) ctx rt
        [.abiDecode [Ty.tuple [if isBool then .bool else .uint256]]
          [AbiCleanup.tuple [if isBool then .none else .uint 256]] (.var bytesParam), .word 0] =
        EvmCompiler.Simulation.Interaction.done (.error (.revert .empty)) := by
      rw [Expr.evalListFuel.eq_def]; simp [ha, solidcore_simps]
    simp [Expr.hasStorageRoot, Expr.hasStorageRefRoot, hlst, solidcore_simps]
  cases isBool
  · exact exprReverts_castOp hidx
  · exact hidx

/-! ## Model execution of `cdDecodePrologue` and `cdDecodeWordStmts` -/

theorem exec_cdDecodePrologue_part1 {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {w0 w1 w2 w3 : Nat} {bs : List Nat} {t0 t1 t2 t3 : String}
    (hcd : CdDecodeCalldata d.world w0 w1 w2 w3 bs) :
    let d1 : DenoteState := { d with
      world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128)
      bindings := bindValue (bindValue (bindValue (bindValue d.bindings t0 w0) t1 w1) t2 w2) t3 w3 }
    execStmtList oracle fields d
      [ .mstore (.literal 64) (.literal 128), .letVar t0 (.calldataload (.literal 4)),
        .letVar t1 (.calldataload (.literal 36)),
        .ite (.lt (.calldataload (.literal 68)) (.literal (2 ^ 160))) [] [.revertEmpty],
        .letVar t2 (.calldataload (.literal 68)),
        .ite (.lt (.calldataload (.literal 100)) (.literal (2 ^ 160))) [] [.revertEmpty],
        .letVar t3 (.calldataload (.literal 100)) ] = .continue d1 := by
  intro d1
  have h256_2 : w2 < 2 ^ 256 := Nat.lt_trans hcd.hw2 (by decide)
  have h256_3 : w3 < 2 ^ 256 := Nat.lt_trans hcd.hw3 (by decide)
  have hm0 : execStmt oracle fields d (.mstore (.literal 64) (.literal 128)) =
      .continue { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128) } := by
    rw [exec_mstore (eval_literal 64) (eval_literal 128), wordNormalize_eq_of_lt (by decide), wordNormalize_eq_of_lt (by decide)]
  set s0 := { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 128) }
  have hc0 : evalExpr oracle fields s0 (.calldataload (.literal 4)) = some w0 := by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt (by decide)]
    exact congrArg some (calldataloadWord_arg (i := 0) hcd.hcd0 hcd.hw0)
  have hc1 : ∀ b, evalExpr oracle fields { s0 with bindings := b } (.calldataload (.literal 36)) = some w1 := fun _ => by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt (by decide)]
    exact congrArg some (calldataloadWord_arg (i := 1) hcd.hcd1 hcd.hw1)
  have hc2 : ∀ b, evalExpr oracle fields { s0 with bindings := b } (.calldataload (.literal 68)) = some w2 := fun _ => by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt (by decide)]
    exact congrArg some (calldataloadWord_arg (i := 2) hcd.hcd2 h256_2)
  have hc3 : ∀ b, evalExpr oracle fields { s0 with bindings := b } (.calldataload (.literal 100)) = some w3 := fun _ => by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt (by decide)]
    exact congrArg some (calldataloadWord_arg (i := 3) hcd.hcd3 h256_3)
  simp only [execStmtList_cons, execStmtList_nil, hm0, exec_letVar hc0, exec_letVar (hc1 _),
    exec_letVar (hc2 _), exec_letVar (hc3 _), wordNormalize_eq_of_lt hcd.hw0,
    wordNormalize_eq_of_lt hcd.hw1, wordNormalize_eq_of_lt h256_2, wordNormalize_eq_of_lt h256_3]
  have hg2 : execStmt oracle fields { s0 with bindings := bindValue (bindValue s0.bindings t0 w0) t1 w1 }
      (.ite (.lt (.calldataload (.literal 68)) (.literal (2 ^ 160))) [] [.revertEmpty]) =
      .continue { s0 with bindings := bindValue (bindValue s0.bindings t0 w0) t1 w1 } :=
    exec_entryGuard (i := 2) (bits := 160) hcd.hcd2 hcd.hw2 (by decide) (by decide)
  have hg3 : execStmt oracle fields { s0 with bindings := bindValue (bindValue (bindValue s0.bindings t0 w0) t1 w1) t2 w2 }
      (.ite (.lt (.calldataload (.literal 100)) (.literal (2 ^ 160))) [] [.revertEmpty]) =
      .continue { s0 with bindings := bindValue (bindValue (bindValue s0.bindings t0 w0) t1 w1) t2 w2 } :=
    exec_entryGuard (i := 3) (bits := 160) hcd.hcd3 hcd.hw3 (by decide) (by decide)
  rw [hg2]; simp only [execStmtList_cons, exec_letVar (hc2 _)]
  rw [hg3]; simp only [execStmtList_cons, execStmtList_nil, exec_letVar (hc3 _)]; rfl

private theorem eval_slt_small {oracle : DenoteOracle} {fields : List Field} {d : DenoteState}
    {a b : MExpr} {va vb : Nat}
    (ha : evalExpr oracle fields d a = some va) (hb : evalExpr oracle fields d b = some vb)
    (hva : va < 2 ^ 255) (hvb : vb < 2 ^ 255) :
    evalExpr oracle fields d (.slt a b) = some (if va < vb then 1 else 0) := by
  have hva256 : va < 2 ^ 256 := by omega
  have hvb256 : vb < 2 ^ 256 := by omega
  simp [Denote.evalExpr, ha, hb, wordNormalize_eq_of_lt hva256, wordNormalize_eq_of_lt hvb256,
    Verity.Core.Int256.ofUint256, Verity.Core.Int256.slt, Verity.Core.Int256.toInt,
    Verity.Core.Int256.signBit, Verity.Core.Uint256.ofNat, Verity.Core.Uint256.modulus,
    Verity.Core.UINT256_MODULUS,
    show va % 2 ^ 256 = va from Nat.mod_eq_of_lt hva256,
    show vb % 2 ^ 256 = vb from Nat.mod_eq_of_lt hvb256,
    show ¬ (2 ^ 255 ≤ va) by omega, show ¬ (2 ^ 255 ≤ vb) by omega, Denote.boolWord]
  by_cases h : va < vb <;> simp [h] <;> omega

private theorem exec_cdDecodePrologue_part2a {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {w0 w1 w2 w3 : Nat} {bs : List Nat} {toff tbase : String}
    (hcd : CdDecodeCalldata d.world w0 w1 w2 w3 bs) :
    execStmtList oracle fields d
      [ .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
        .letVar toff (.calldataload (.literal 132)),
        .ite (.le (.localVar toff) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tbase (.add (.literal 4) (.localVar toff)) ] =
      .continue { d with bindings := bindValue (bindValue d.bindings toff 160) tbase 164 } := by
  have h1 : evalExpr oracle fields d (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) = some 1 := by
    have hsub : evalExpr oracle fields d (.sub .calldatasize (.literal 4)) = some (d.world.calldataSize.val - 4) := by
      have h0 := eval_sub (eval_calldatasize (oracle := oracle) (fields := fields) d) (eval_literal 4)
      rw [wordNormalize_eq_of_lt (show 4 < 2 ^ 256 by decide), u256_sub_val (by have := hcd.hsz_hi; omega) (by decide)] at h0
      have hmod : (2 ^ 256 - 4 + d.world.calldataSize.val) % 2 ^ 256 = d.world.calldataSize.val - 4 := by
        rw [show 2 ^ 256 - 4 + d.world.calldataSize.val = (d.world.calldataSize.val - 4) + 2 ^ 256 by have := hcd.hsz_lo; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hcd.hsz_hi; omega)]
      rw [hmod] at h0; exact h0
    have hslt := eval_slt_small hsub (eval_literal 160) (by have := hcd.hsz_hi; omega) (by decide)
    rw [wordNormalize_eq_of_lt (show 160 < 2 ^ 256 by decide)] at hslt
    rw [eval_logicalNot hslt]; simp [show ¬ (d.world.calldataSize.val - 4 < 160) by have := hcd.hsz_lo; omega, Denote.boolWord]
  have hite1 : execStmt oracle fields d (.ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty]) = .continue d := by
    rw [exec_ite h1]; simp [execStmtList_nil]
  have hcd4 : evalExpr oracle fields d (.calldataload (.literal 132)) = some 160 := by
    rw [eval_calldataload (eval_literal _), wordNormalize_eq_of_lt (by decide)]; exact congrArg some (calldataloadWord_arg (i := 4) hcd.hcd4 (by decide))
  set d1 := { d with bindings := bindValue d.bindings toff 160 }
  have hlet1 : execStmt oracle fields d (.letVar toff (.calldataload (.literal 132))) = .continue d1 := exec_letVar hcd4
  have hlv : evalExpr oracle fields d1 (.localVar toff) = some 160 := by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
  have hite2 : execStmt oracle fields d1 (.ite (.le (.localVar toff) (.literal (2 ^ 64 - 1))) [] [.revertEmpty]) = .continue d1 := by
    have hlit : evalExpr oracle fields d1 (.literal (2 ^ 64 - 1)) = some (2 ^ 64 - 1) := by rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
    rw [exec_ite (eval_le hlv hlit)]; simp [Denote.boolWord, execStmtList_nil]
  have hlet2 : execStmt oracle fields d1 (.letVar tbase (.add (.literal 4) (.localVar toff))) =
      .continue { d with bindings := bindValue d1.bindings tbase 164 } := by
    have hadd := eval_add (eval_literal (oracle := oracle) (fields := fields) (d := d1) 4) hlv
    rw [wordNormalize_eq_of_lt (by decide), uint256_add_val (by decide) (by decide)] at hadd; rw [exec_letVar hadd]; rfl
  simp only [execStmtList_cons, execStmtList_nil, hite1, hlet1, hite2, hlet2]; rfl

private theorem exec_cdDecodePrologue_part2b {oracle : DenoteOracle} {fields : List Field}
    {d2 : DenoteState} {w0 w1 w2 w3 : Nat} {bs : List Nat} {tbase tlen tptr : String}
    (hcd : CdDecodeCalldata d2.world w0 w1 w2 w3 bs)
    (htb : lookupValue d2.bindings tbase = 164) (hbl : tbase ≠ tlen) (hnd : tptr ≠ tlen) :
    execStmtList oracle fields d2
      [ .ite (.slt (.add (.localVar tbase) (.literal 31)) .calldatasize) [] [.revertEmpty],
        .letVar tlen (.calldataload (.localVar tbase)),
        .ite (.le (.localVar tlen) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tptr (.add (.localVar tbase) (.literal 32)),
        .ite (.le (.add (.localVar tptr) (.localVar tlen)) .calldatasize) [] [.revertEmpty] ] =
      .continue { d2 with bindings := bindValue (bindValue d2.bindings tlen bs.length) tptr 196 } := by
  have hlen256 : bs.length < 2 ^ 256 := Nat.lt_trans hcd.hlen (by decide)
  have hlv2 : evalExpr oracle fields d2 (.localVar tbase) = some 164 := by rw [eval_localVar, htb]
  have hite3 : execStmt oracle fields d2 (.ite (.slt (.add (.localVar tbase) (.literal 31)) .calldatasize) [] [.revertEmpty]) = .continue d2 := by
    have hadd := eval_add hlv2 (eval_literal (oracle := oracle) (fields := fields) (d := d2) 31)
    rw [wordNormalize_eq_of_lt (by decide), uint256_add_val (by decide) (by decide)] at hadd
    rw [exec_ite (eval_slt_small hadd (eval_calldatasize d2) (by decide) hcd.hsz_hi)]
    simp [show 195 < d2.world.calldataSize.val by have := hcd.hsz_lo; omega, execStmtList_nil]
  set d3 := { d2 with bindings := bindValue d2.bindings tlen bs.length }
  have hlet3 : execStmt oracle fields d2 (.letVar tlen (.calldataload (.localVar tbase))) = .continue d3 :=
    exec_letVar (by rw [eval_calldataload hlv2]; exact congrArg some (by simpa using calldataloadWord_arg (i := 5) hcd.hcd5 hlen256))
  have hite4 : execStmt oracle fields d3 (.ite (.le (.localVar tlen) (.literal (2 ^ 64 - 1))) [] [.revertEmpty]) = .continue d3 := by
    have hlv : evalExpr oracle fields d3 (.localVar tlen) = some bs.length := by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
    have hlit : evalExpr oracle fields d3 (.literal (2 ^ 64 - 1)) = some (2 ^ 64 - 1) := by rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
    have hev := eval_le hlv hlit; rw [decide_eq_true (by have := hcd.hlen; omega)] at hev; rw [exec_ite hev]; simp [Denote.boolWord, execStmtList_nil]
  set d4 := { d2 with bindings := bindValue d3.bindings tptr 196 }
  have hlet4 : execStmt oracle fields d3 (.letVar tptr (.add (.localVar tbase) (.literal 32))) = .continue d4 := by
    have hlv : evalExpr oracle fields d3 (.localVar tbase) = some 164 := by rw [eval_localVar]; exact congrArg some ((lookupValue_bindValue_ne _ _ hbl).trans htb)
    have hadd := eval_add hlv (eval_literal (oracle := oracle) (fields := fields) (d := d3) 32)
    rw [wordNormalize_eq_of_lt (by decide), uint256_add_val (by decide) (by decide)] at hadd; rw [exec_letVar hadd]; rfl
  have hite5 : execStmt oracle fields d4 (.ite (.le (.add (.localVar tptr) (.localVar tlen)) .calldatasize) [] [.revertEmpty]) = .continue d4 := by
    have hlvp : evalExpr oracle fields d4 (.localVar tptr) = some 196 := by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
    have hlvl : evalExpr oracle fields d4 (.localVar tlen) = some bs.length := by
      rw [eval_localVar]; exact congrArg some ((lookupValue_bindValue_ne _ _ hnd.symm).trans (lookupValue_bindValue_eq _ _ _))
    have hadd := eval_add hlvp hlvl
    rw [uint256_add_val (by decide) hlen256, Nat.mod_eq_of_lt (by have := hcd.hlen; omega)] at hadd
    rw [exec_ite (eval_le hadd (eval_calldatasize d4))]
    simp [d4, wordNormalize_eq_of_lt (show 196 + bs.length < 2 ^ 256 by have := hcd.hlen; omega),
      wordNormalize_eq_of_lt (show d2.world.calldataSize.val < 2 ^ 256 by have := hcd.hsz_hi; omega), hcd.hsz_lo, Denote.boolWord, execStmtList_nil]
  simp only [execStmtList_cons, execStmtList_nil, hite3, hlet3, hite4, hlet4, hite5]

theorem exec_cdDecodePrologue_part2 {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {w0 w1 w2 w3 : Nat} {bs : List Nat} {toff tbase tlen tptr : String}
    (hcd : CdDecodeCalldata d.world w0 w1 w2 w3 bs) (hbl : tbase ≠ tlen) (hnd : tptr ≠ tlen) :
    let b' := bindValue (bindValue (bindValue (bindValue d.bindings toff 160) tbase 164) tlen bs.length) tptr 196
    execStmtList oracle fields d
      [ .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
        .letVar toff (.calldataload (.literal 132)),
        .ite (.le (.localVar toff) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tbase (.add (.literal 4) (.localVar toff)),
        .ite (.slt (.add (.localVar tbase) (.literal 31)) .calldatasize) [] [.revertEmpty],
        .letVar tlen (.calldataload (.localVar tbase)),
        .ite (.le (.localVar tlen) (.literal (2 ^ 64 - 1))) [] [.revertEmpty],
        .letVar tptr (.add (.localVar tbase) (.literal 32)),
        .ite (.le (.add (.localVar tptr) (.localVar tlen)) .calldatasize) [] [.revertEmpty] ] =
      .continue { d with bindings := b' } := by
  have ha := exec_cdDecodePrologue_part2a (oracle := oracle) (fields := fields) (toff := toff) (tbase := tbase) hcd
  have hb := exec_cdDecodePrologue_part2b (oracle := oracle) (fields := fields)
    (d2 := { d with bindings := bindValue (bindValue d.bindings toff 160) tbase 164 })
    (tbase := tbase) (tlen := tlen) (tptr := tptr) hcd (lookupValue_bindValue_eq _ _ _) hbl hnd
  exact (execStmtList_append_continue _ ha).trans hb

theorem exec_cdDecodeWordStmts_short {oracle : DenoteOracle} {fields : List Field}
    {d : DenoteState} {isBool : Bool} {tptr tlen dp dl p q dv dec : String}
    {len : Nat} (hlen : lookupValue d.bindings tlen = len) (hshort : len < 32)
    (hdp : dp ≠ tlen) :
    execStmtList oracle fields d (cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec) = .revertWithData [] := by
  have h1 : evalExpr oracle fields d (.localVar tptr) = some (lookupValue d.bindings tptr) := eval_localVar tptr
  set d1 := { d with bindings := bindValue d.bindings dp (lookupValue d.bindings tptr) }
  have h2 : evalExpr oracle fields d1 (.localVar tlen) = some len := by
    rw [eval_localVar]; exact congrArg some ((lookupValue_bindValue_ne _ _ hdp.symm).trans hlen)
  set d2 := { d with bindings := bindValue d1.bindings dl len }
  have hlt : evalExpr oracle fields d2 (.logicalNot (.lt (.localVar dl) (.literal 32))) = some 0 := by
    have hlv : evalExpr oracle fields d2 (.localVar dl) = some len := by
      rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
    have hlit : evalExpr oracle fields d2 (.literal 32) = some 32 := by
      rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
    rw [eval_logicalNot (eval_lt hlv hlit), decide_eq_true hshort]; rfl
  have hs1 : execStmt oracle fields d (.letVar dp (.localVar tptr)) = .continue d1 := exec_letVar h1
  have hs2 : execStmt oracle fields d1 (.letVar dl (.localVar tlen)) = .continue d2 := exec_letVar h2
  have hs3 : execStmt oracle fields d2 (.ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty]) =
      .revertWithData [] := by
    rw [exec_ite hlt]; simp [execStmtList_singleton, exec_revertEmpty]
  simp only [cdDecodeWordStmts, List.cons_append, List.nil_append, execStmtList_cons, hs1, hs2, hs3]

private theorem exec_cdDecodeWordStmts_ge32_pre {X : DCtx} {d : DenoteState}
    {tptr tlen dp dl p q dv : String} {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hcd : CdDecodeCalldata d.world w0 w1 w2 w3 bs) (h32 : 32 ≤ bs.length)
    (hptr : lookupValue d.bindings tptr = 196) (hlen : lookupValue d.bindings tlen = bs.length)
    (hm64 : (d.world.memory 64).val = 128)
    (hdp : dp ≠ tlen) (hpq : p ≠ q) (hdp_p : dp ≠ p) (hdp_q : dp ≠ q) (hdp_dl : dp ≠ dl) :
    let v := bytesToWordBE (bs.take 32)
    let b1 := bindValue (bindValue (bindValue (bindValue (bindValue d.bindings dp 196) dl bs.length) p 128) q 160) dv v
    execStmtList X.oracle X.fields d
      ([ .letVar dp (.localVar tptr), .letVar dl (.localVar tlen),
         .ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty] ] ++
       allocFmpStmts p q 32 ++ [.letVar dv (.calldataload (.localVar dp))]) =
      .continue { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160), bindings := b1 } := by
  intro v b1
  set d1 := { d with bindings := bindValue d.bindings dp 196 }
  have h2 : evalExpr X.oracle X.fields d1 (.localVar tlen) = some bs.length := by
    rw [eval_localVar]; exact congrArg some ((lookupValue_bindValue_ne _ _ hdp.symm).trans hlen)
  set d2 := { d with bindings := bindValue d1.bindings dl bs.length }
  have hge : evalExpr X.oracle X.fields d2 (.logicalNot (.lt (.localVar dl) (.literal 32))) = some 1 := by
    have hlv : evalExpr X.oracle X.fields d2 (.localVar dl) = some bs.length := by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
    have hlit : evalExpr X.oracle X.fields d2 (.literal 32) = some 32 := by rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
    rw [eval_logicalNot (eval_lt hlv hlit), decide_eq_false (show ¬ bs.length < 32 by omega)]; rfl
  have halloc := exec_allocFmp (X := X) (d := d2) (pv := p) (qv := q) (fp := 128) (sz := 32) hm64 (by decide) hpq
  set d3 := { d2 with world := d2.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160), bindings := bindValue (bindValue d2.bindings p 128) q 160 }
  have hdp3 : lookupValue d3.bindings dp = 196 :=
    (lookupValue_bindValue_ne _ _ hdp_q).trans ((lookupValue_bindValue_ne _ _ hdp_p).trans ((lookupValue_bindValue_ne _ _ hdp_dl).trans (lookupValue_bindValue_eq _ _ _)))
  have hcd6 : evalExpr X.oracle X.fields d3 (.calldataload (.localVar dp)) = some v := by
    rw [eval_calldataload (by rw [eval_localVar, hdp3])]
    have hwcd : d3.world.calldata = d.world.calldata := rfl
    rw [hwcd]; exact congrArg some (by simpa [d3, d2, d1, v] using calldataloadWord_arg (i := 6) (hcd.hcd6 h32) (norm_bytesToWordBE_lt bs))
  have hs1 : execStmt X.oracle X.fields d (.letVar dp (.localVar tptr)) = .continue d1 := exec_letVar (by rw [eval_localVar, hptr])
  have hs2 : execStmt X.oracle X.fields d1 (.letVar dl (.localVar tlen)) = .continue d2 := exec_letVar h2
  have hs3 : execStmt X.oracle X.fields d2 (.ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty]) = .continue d2 := by
    rw [exec_ite hge]; simp [execStmtList_nil]
  have h123 : execStmtList X.oracle X.fields d
      [.letVar dp (.localVar tptr), .letVar dl (.localVar tlen), .ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty]] = .continue d2 := by
    simp only [execStmtList_cons, execStmtList_nil, hs1, hs2, hs3]
  rw [execStmtList_append_continue _ (by rw [execStmtList_append_continue _ h123]; exact halloc), execStmtList_singleton, exec_letVar hcd6]

theorem exec_cdDecodeWordStmts_ge32 {X : DCtx} {d : DenoteState}
    {isBool : Bool} {tptr tlen dp dl p q dv dec : String} {w0 w1 w2 w3 : Nat} {bs : List Nat}
    (hcd : CdDecodeCalldata d.world w0 w1 w2 w3 bs) (h32 : 32 ≤ bs.length)
    (hptr : lookupValue d.bindings tptr = 196) (hlen : lookupValue d.bindings tlen = bs.length)
    (hm64 : (d.world.memory 64).val = 128)
    (hdp : dp ≠ tlen) (hpq : p ≠ q) (hdp_p : dp ≠ p) (hdp_q : dp ≠ q) (hdp_dl : dp ≠ dl) (hp_dv : p ≠ dv) :
    let v := bytesToWordBE (bs.take 32)
    let w' := (d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160)).writePhysicalMemoryValue 128 (Verity.Core.Uint256.ofNat v)
    let b1 := bindValue (bindValue (bindValue (bindValue (bindValue d.bindings dp 196) dl bs.length) p 128) q 160) dv v
    if isBool = true ∧ 2 ≤ v then execStmtList X.oracle X.fields d (cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec) = .revertWithData []
    else execStmtList X.oracle X.fields d (cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec) = .continue { d with world := w', bindings := bindValue b1 dec v } := by
  intro v w' b1
  have hpre := exec_cdDecodeWordStmts_ge32_pre (X := X) (d := d) (tptr := tptr) (tlen := tlen) (dp := dp) (dl := dl) (p := p) (q := q) (dv := dv)
    hcd h32 hptr hlen hm64 hdp hpq hdp_p hdp_q hdp_dl
  set d4 : DenoteState := { d with world := d.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat 160), bindings := b1 }
  have hdv4 : evalExpr X.oracle X.fields d4 (.localVar dv) = some v := by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _)
  have hp4 : evalExpr X.oracle X.fields d4 (.localVar p) = some 128 := by
    rw [eval_localVar]; exact congrArg some ((lookupValue_bindValue_ne _ _ hp_dv).trans ((lookupValue_bindValue_ne _ _ hpq).trans (lookupValue_bindValue_eq _ _ _)))
  have hmst : execStmt X.oracle X.fields d4 (.mstore (.add (.localVar p) (.literal 0)) (.localVar dv)) = .continue { d4 with world := w' } := by
    have hadd := eval_add hp4 (eval_literal (oracle := X.oracle) (fields := X.fields) (d := d4) 0)
    rw [wordNormalize_eq_of_lt (by decide), uint256_add_val (by decide) (by decide)] at hadd
    rw [exec_mstore hadd hdv4]; simp [d4, w']
  have hdec4 : execStmt X.oracle X.fields { d4 with world := w' } (.letVar dec (.localVar dv)) =
      .continue { d with world := w', bindings := bindValue b1 dec v } :=
    exec_letVar (by rw [eval_localVar]; exact congrArg some (lookupValue_bindValue_eq _ _ _))
  have htail : execStmtList X.oracle X.fields d4 [.mstore (.add (.localVar p) (.literal 0)) (.localVar dv), .letVar dec (.localVar dv)] =
      .continue { d with world := w', bindings := bindValue b1 dec v } := by
    simp only [execStmtList_cons, execStmtList_nil, hmst, hdec4]
  have hsplit : cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec =
      (([.letVar dp (.localVar tptr), .letVar dl (.localVar tlen), .ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty]] ++
        allocFmpStmts p q 32 ++ [.letVar dv (.calldataload (.localVar dp))]) ++
       ((if isBool then [.ite (.lt (.localVar dv) (.literal 2)) [] [.revertEmpty]] else []) ++
        [.mstore (.add (.localVar p) (.literal 0)) (.localVar dv), .letVar dec (.localVar dv)])) := by simp [cdDecodeWordStmts, List.append_assoc]
  rw [hsplit, execStmtList_append_continue _ hpre]
  cases isBool
  · simp only [Bool.false_eq_true, false_and, ↓reduceIte, List.nil_append]; exact htail
  · simp only [true_and, ↓reduceIte, List.cons_append, List.nil_append, execStmtList_cons]
    have hlit2 : evalExpr X.oracle X.fields d4 (.literal 2) = some 2 := by rw [eval_literal, wordNormalize_eq_of_lt (by decide)]
    by_cases hge2 : 2 ≤ v
    · rw [if_pos hge2, exec_ite (eval_lt hdv4 hlit2), decide_eq_false (Nat.not_lt_of_ge hge2)]; simp [Denote.boolWord, execStmtList_singleton, exec_revertEmpty]
    · rw [if_neg hge2, exec_ite (eval_lt hdv4 hlit2), decide_eq_true (Nat.lt_of_not_ge hge2)]
      simp only [Denote.boolWord, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte, execStmtList_nil]; exact htail

/-! ## SolidCore body shape & checker -/

/-- Structural matcher for `cdDecodeCExpr isBool p4`. -/
def isCdDecodeCExpr (isBool : Bool) (p4 : String) : CExpr → Bool
  | .index (.abiDecode [Ty.tuple [.bool]] [AbiCleanup.tuple [.none]] (.var x)) (.word 0) =>
      isBool && x == p4
  | .castOp .uintCleanup 256
      (.index (.abiDecode [Ty.tuple [.uint256]] [AbiCleanup.tuple [.uint 256]] (.var x)) (.word 0)) =>
      !isBool && x == p4
  | _ => false

theorem isCdDecodeCExpr_eq {isBool : Bool} {p4 : String} {ce : CExpr}
    (h : isCdDecodeCExpr isBool p4 ce = true) : ce = cdDecodeCExpr isBool p4 := by
  unfold isCdDecodeCExpr at h; split at h <;> cases isBool <;> simp_all [cdDecodeCExpr]

/-- Extract the parts of a `(uint256, uint256, address, address, bytes calldata)` void entry body
    with pre-decode check (`_checkCaller`), static 1-word `abi.decode`, and inner call. -/
def unCdDecodeBody (p0 p1 p4 : String) (isBool : Bool) :
    CStmt → Option (CStmt × List CStmt × String × CStmt)
  | .block
      [ .assign (.var a0) (.castOp .uintCleanup 256 (.var a0')),
        .assign (.var a1) (.castOp .uintCleanup 256 (.var a1')),
        .skip, .skip, .skip,
        .block
          [ .block
              [ .block [preStmt],
                .captureReturn [] (.block [.block innerStmts]) ] ] ] =>
      if a0 == p0 && a0' == p0 && a1 == p1 && a1' == p1 && innerStmts.length ≥ 2 then
        let argDecls := innerStmts.take (innerStmts.length - 2)
        match innerStmts.drop (innerStmts.length - 2) with
        | [.varDecl decTy decC (some decExpr), callStmt] =>
            let tyOk := if isBool then CV.isBoolTy decTy else (match decTy with | .uint256 => true | _ => false)
            if tyOk && isCdDecodeCExpr isBool p4 decExpr then
              some (preStmt, argDecls, decC, callStmt)
            else none
        | _ => none
      else none
  | _ => none

/-- Certificate for a `(uint256, uint256, address, address, bytes calldata)` static 1-word decode entry. -/
structure CdDecodeCert where
  isBool : Bool
  t0 : String
  t1 : String
  t2 : String
  t3 : String
  toff : String
  tbase : String
  tlen : String
  tptr : String
  dp : String
  dl : String
  p : String
  q : String
  dv : String
  dec : String
  preLen : Nat
  preCert : StC
  argCert : LC
  callCert : StC
  assume : DAssume
  deriving Repr

/-- Boolean duplicate check on a list of strings. -/
def nodupB : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Check the 5 parameter types are `(uint256, uint256, address, address, bytesCalldata)`. -/
def isCdDecodeParams : List BindingDecl → Option (String × String × String × String × String)
  | [b0, b1, b2, b3, b4] =>
      if !b0.isStorageRef && !b1.isStorageRef && !b2.isStorageRef && !b3.isStorageRef && !b4.isStorageRef &&
         (match b0.ty, b1.ty, b2.ty, b3.ty, b4.ty with
          | .uint256, .uint256, .address, .address, .bytesCalldata => true | _, _, _, _, _ => false) &&
         nodupB [b0.name, b1.name, b2.name, b3.name, b4.name] then
        some (b0.name, b1.name, b2.name, b3.name, b4.name)
      else none
  | _ => none

/-- Check that `argDecls` are simple `varDecl` copies that do not touch `x`. -/
def declsPreserve (x : String) : List CStmt → Bool
  | [] => true
  | .varDecl _ y (some (.var _)) :: rest => y != x && declsPreserve x rest
  | .varDecl _ y (some (.castOp .uintCleanup 256 (.var _))) :: rest => y != x && declsPreserve x rest
  | _ => false

/-- Check that `preStmt` is a 0-argument void internal call (so caller locals are preserved). -/
def isZeroArgVoidCall : CStmt → Bool
  | .captureReturn [] (.internalCall [] _ []) => true
  | _ => false

/-- Structural matcher for `cdDecodePrologue`. -/
def isCdPrologue (t0 t1 t2 t3 toff tbase tlen tptr : String) : List MStmt → Bool
  | [ .mstore (.literal 64) (.literal 128),
      .letVar a0 (.calldataload (.literal 4)),
      .letVar a1 (.calldataload (.literal 36)),
      .ite (.lt (.calldataload (.literal 68)) (.literal 1461501637330902918203684832716283019655932542976)) [] [.revertEmpty],
      .letVar a2 (.calldataload (.literal 68)),
      .ite (.lt (.calldataload (.literal 100)) (.literal 1461501637330902918203684832716283019655932542976)) [] [.revertEmpty],
      .letVar a3 (.calldataload (.literal 100)),
      .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty],
      .letVar ao (.calldataload (.literal 132)),
      .ite (.le (.localVar ao') (.literal 18446744073709551615)) [] [.revertEmpty],
      .letVar ab (.add (.literal 4) (.localVar ao'')),
      .ite (.slt (.add (.localVar ab') (.literal 31)) .calldatasize) [] [.revertEmpty],
      .letVar al (.calldataload (.localVar ab'')),
      .ite (.le (.localVar al') (.literal 18446744073709551615)) [] [.revertEmpty],
      .letVar ap (.add (.localVar ab''') (.literal 32)),
      .ite (.le (.add (.localVar ap') (.localVar al'')) .calldatasize) [] [.revertEmpty] ] =>
    a0 == t0 && a1 == t1 && a2 == t2 && a3 == t3 &&
    ao == toff && ao' == toff && ao'' == toff &&
    ab == tbase && ab' == tbase && ab'' == tbase && ab''' == tbase &&
    al == tlen && al' == tlen && al'' == tlen && ap == tptr && ap' == tptr
  | _ => false

theorem isCdPrologue_eq {t0 t1 t2 t3 toff tbase tlen tptr : String} {ms : List MStmt}
    (h : isCdPrologue t0 t1 t2 t3 toff tbase tlen tptr ms = true) :
    ms = cdDecodePrologue t0 t1 t2 t3 toff tbase tlen tptr := by
  unfold isCdPrologue at h; split at h <;> simp_all [cdDecodePrologue]

private def isCdDecHead (tptr tlen dp dl : String) : List MStmt → Bool
  | [ .letVar dp0 (.localVar tp), .letVar dl0 (.localVar tl),
      .ite (.logicalNot (.lt (.localVar dl1) (.literal 32))) [] [.revertEmpty] ] =>
    dp0 == dp && tp == tptr && dl0 == dl && tl == tlen && dl1 == dl
  | _ => false

private def isCdDecAlloc (p q : String) : List MStmt → Bool
  | [ .letVar p0 (.mload (.literal 64)),
      .letVar q0 (.add (.localVar p1) (.literal 32)),
      .ite (.le (.localVar q1) (.literal 18446744073709551615)) [] [.panicCode (.literal 65)],
      .ite (.ge (.localVar q2) (.localVar p2)) [] [.panicCode (.literal 65)],
      .mstore (.literal 64) (.localVar q3) ] =>
    p0 == p && q0 == q && p1 == p && q1 == q && q2 == q && p2 == p && q3 == q
  | _ => false

private def isCdDecTail (isBool : Bool) (dp p dv dec : String) : List MStmt → Bool
  | [ .letVar dv0 (.calldataload (.localVar dp1)),
      .ite (.lt (.localVar dv1) (.literal 2)) [] [.revertEmpty],
      .mstore (.add (.localVar p3) (.literal 0)) (.localVar dv2),
      .letVar dec0 (.localVar dv3) ] =>
    isBool && dv0 == dv && dp1 == dp && dv1 == dv && p3 == p && dv2 == dv && dec0 == dec && dv3 == dv
  | [ .letVar dv0 (.calldataload (.localVar dp1)),
      .mstore (.add (.localVar p3) (.literal 0)) (.localVar dv2),
      .letVar dec0 (.localVar dv3) ] =>
    !isBool && dv0 == dv && dp1 == dp && p3 == p && dv2 == dv && dec0 == dec && dv3 == dv
  | _ => false

/-- Structural matcher for `cdDecodeWordStmts`. -/
def isCdDec (isBool : Bool) (tptr tlen dp dl p q dv dec : String) (ms : List MStmt) : Bool :=
  isCdDecHead tptr tlen dp dl (ms.take 3) &&
  isCdDecAlloc p q ((ms.drop 3).take 5) &&
  isCdDecTail isBool dp p dv dec (ms.drop 8)

private theorem isCdDecHead_eq {tptr tlen dp dl : String} {ms : List MStmt}
    (h : isCdDecHead tptr tlen dp dl ms = true) :
    ms = [ .letVar dp (.localVar tptr), .letVar dl (.localVar tlen),
           .ite (.logicalNot (.lt (.localVar dl) (.literal 32))) [] [.revertEmpty] ] := by
  unfold isCdDecHead at h; split at h <;> simp_all

private theorem isCdDecAlloc_eq {p q : String} {ms : List MStmt}
    (h : isCdDecAlloc p q ms = true) : ms = allocFmpStmts p q 32 := by
  unfold isCdDecAlloc at h; split at h <;> simp_all [allocFmpStmts]

private theorem isCdDecTail_eq {isBool : Bool} {dp p dv dec : String} {ms : List MStmt}
    (h : isCdDecTail isBool dp p dv dec ms = true) :
    ms = [.letVar dv (.calldataload (.localVar dp))] ++
      (if isBool then [.ite (.lt (.localVar dv) (.literal 2)) [] [.revertEmpty]] else []) ++
      [.mstore (.add (.localVar p) (.literal 0)) (.localVar dv), .letVar dec (.localVar dv)] := by
  unfold isCdDecTail at h; split at h <;> cases isBool <;> simp_all

theorem isCdDec_eq {isBool : Bool} {tptr tlen dp dl p q dv dec : String} {ms : List MStmt}
    (h : isCdDec isBool tptr tlen dp dl p q dv dec ms = true) :
    ms = cdDecodeWordStmts isBool tptr tlen dp dl p q dv dec := by
  have hsp : ms = ms.take 3 ++ (ms.drop 3).take 5 ++ ms.drop 8 := by
    rw [List.append_assoc, show (8 : Nat) = 3 + 5 by rfl, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  simp only [isCdDec, Bool.and_eq_true] at h
  rw [hsp, isCdDecHead_eq h.1.1, isCdDecAlloc_eq h.1.2, isCdDecTail_eq h.2]
  simp [cdDecodeWordStmts, List.append_assoc]

mutual
/-- Check that a statement contains only pure/local/memory/revert statements
    (so `world.calldata` and `world.calldataSize` are guaranteed unchanged on `.continue`). -/
def cdPreservingMStmt : MStmt → Bool
  | .letVar _ _ | .assignVar _ _ | .mstore _ _ | .revertEmpty | .revertError _ _
  | .requireError _ _ _ | .stop => true
  | .ite _ t e => cdPreservingMStmts t && cdPreservingMStmts e
  | _ => false

def cdPreservingMStmts : List MStmt → Bool
  | [] => true
  | s :: ss => cdPreservingMStmt s && cdPreservingMStmts ss
end

/-- Executable certificate checker for `CdDecodeCert`. -/
def chkCdDecode (st : DStatic) (c : CdDecodeCert) (body : List MStmt) (cfn : FunctionDef) : Bool :=
  match isCdDecodeParams cfn.params with
  | none => false
  | some (p0, p1, p2, p3, p4) =>
    match unCdDecodeBody p0 p1 p4 c.isBool cfn.body with
    | none => false
    | some (preStmt, argDecls, decC, callStmt) =>
      let preStart := 16
      let decLen := if c.isBool then 12 else 11
      let decStart := preStart + c.preLen
      let callStart := decStart + decLen
      if body.length < callStart + 1 then false else
      let preMs := (body.drop preStart).take c.preLen
      let callMs := (body.drop callStart).dropLast
      let S0 : DScope := {
        locals := [⟨c.t0, p0, 256, false⟩, ⟨c.t1, p1, 256, false⟩,
                   ⟨c.t2, p2, 160, false⟩, ⟨c.t3, p3, 160, false⟩],
        fmp := some 128 }
      match chkStmt st c.assume S0 (.entry []) c.preCert preMs preStmt with
      | none => false
      | some o1 =>
        match chkList st c.assume o1.S (.entry []) c.argCert [] argDecls with
        | none => false
        | some o2 =>
          let S3 : DScope := (o2.S.addLocal ⟨c.dec, decC, if c.isBool then 1 else 256, false⟩)
          let S3' : DScope := { S3 with fmp := some 160 }
          match chkStmt st c.assume S3' (.entry []) c.callCert callMs callStmt with
          | none => false
          | some o3 =>
            cfn.returns.isEmpty && !cfn.payable &&
            isCdPrologue c.t0 c.t1 c.t2 c.t3 c.toff c.tbase c.tlen c.tptr (body.take preStart) &&
            isCdDec c.isBool c.tptr c.tlen c.dp c.dl c.p c.q c.dv c.dec ((body.drop decStart).take decLen) &&
            (body.getLast?.map MSV.isStop == some true) &&
            nodupB [c.t0, c.t1, c.t2, c.t3, c.toff, c.tbase, c.tlen, c.tptr] &&
            c.dp != c.tlen && c.p != c.q && c.dp != c.p && c.dp != c.q && c.dp != c.dl && c.p != c.dv &&
            !(asgL preMs).contains c.tptr && !(asgL preMs).contains c.tlen &&
            o1.ft && !o1.rv && o1.S.fmp == some 128 &&
            o2.ft && !o2.rv && o2.S.fmp == some 128 &&
            declsPreserve p4 argDecls && isZeroArgVoidCall preStmt && !(o2.S.cnames.contains decC) &&
            !o2.S.mnames.contains c.dp && !o2.S.mnames.contains c.dl &&
            !o2.S.mnames.contains c.p && !o2.S.mnames.contains c.q &&
            !o2.S.mnames.contains c.dv && !o2.S.mnames.contains c.dec &&
            !o3.rv && c.assume.smallArraySlots.isEmpty && cdPreservingMStmts preMs &&
            st.checked && !c.assume.arrayKeccak

end VeritySolidCore.Direct.Bytes
