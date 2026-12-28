/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreDelay — Layer-3 SolidCore rules
  for OpenZeppelin 5 `AuthorityUtils.canCallWithDelay`.

  Proves:
  - `ozCanCallWithDelayBody`: the standard OpenZeppelin 5 `canCallWithDelay`
    SolidCore AST (staticcall `canCall(address,address,bytes4)` + 2-word decode
    of `(bool immediate, uint32 delay)` with 64-byte zero padding).
  - `ozCanCallWithDelay_body_fail` / `ozCanCallWithDelay_body_ok`: body-level
    step lemmas under `StmtEvalsA`.
  - `ozCanCallWithDelay_call_fail` / `ozCanCallWithDelay_call_ok`: caller-side
    `captureReturn` + `internalCall` lemmas.
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCore
import VeritySolidCore.Direct.Bytes.AccessManagedModel

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open SolidCore.Solidity.Shared (Word)
open VeritySolidCore.Core

/-- Canonical OpenZeppelin 5 `AuthorityUtils.canCallWithDelay` SolidCore AST body. -/
def ozCanCallWithDelayBody : Stmt :=
  Stmt.block
    [Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip,
     Stmt.block
       [Stmt.memoryVarDecl Ty.bytesCalldata "data"
          (some (Expr.encode EncodeKind.withSelector (some (Expr.word 3070268947)) []
            [Ty.address, Ty.address, Ty.fixedBytes 4]
            [Expr.var "caller", Expr.var "target", Expr.var "selector"])),
        Stmt.block
          [Stmt.varDecl Ty.bool "__solidcore_yul_ok" none,
           Stmt.memoryVarDecl Ty.bytesCalldata "__solidcore_yul_ret" none,
           Stmt.varDecl (Ty.tuple [Ty.bool, Ty.bytesCalldata]) "__solidcore_low_level_return"
             (some (Expr.lowLevelCall SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall
               (Expr.var "authority") (Expr.var "data") (Expr.word 0) none false)),
           Stmt.assignTuple
             [some (LValue.var "__solidcore_yul_ok"), some (LValue.var "__solidcore_yul_ret")]
             (Expr.var "__solidcore_low_level_return"),
           Stmt.ifElse (Expr.var "__solidcore_yul_ok")
             (Stmt.block
               [Stmt.varDecl Ty.uint256 "__solidcore_yul_w0" none,
                Stmt.varDecl Ty.uint256 "__solidcore_yul_w1" none,
                Stmt.assignTuple
                  [some (LValue.var "__solidcore_yul_w0"), some (LValue.var "__solidcore_yul_w1")]
                  (Expr.abiDecode [Ty.uint256, Ty.uint256]
                    [AbiCleanup.uint 256, AbiCleanup.uint 256]
                    (Expr.encode EncodeKind.packed none [0, 0]
                      [Ty.bytesCalldata, Ty.bytesCalldata]
                      [Expr.var "__solidcore_yul_ret", Expr.newBytes (Expr.word 64)])),
                Stmt.assign (LValue.var "immediate")
                  (Expr.binary BinaryOp.ne
                    (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w0"))
                    (Expr.word 0)),
                Stmt.ifElse
                  (Expr.binary BinaryOp.eq
                    (Expr.castOp CastKind.uintCleanup 256
                      (Expr.binary BinaryOp.shr (Expr.var "__solidcore_yul_w1") (Expr.word 32)))
                    (Expr.word 0))
                  (Stmt.assign (LValue.var "delay")
                    (Expr.castOp CastKind.uintCast 32
                      (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w1"))))
                  (Stmt.assign (LValue.var "delay")
                    (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))])
             Stmt.skip]]]

/-- `Stmt.assign (LValue.var name) e` when `name` is not a memory-ref local,
    `e` is not a storage-base expression, `e` evaluates purely to `v`, and
    `rt.assignLocal? name v = some rt'`. -/
theorem stmtEvalsA_assign_var {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {name : String} {e : Expr} {v : Value}
    (hnm : rt.lookupMemoryRef? name = none)
    (hnsb : rt.lookupStorageBase? name = none)
    (hl : (rt.lookupLocal? name).isSome = true)
    (hns : (match e with
      | Expr.storageRead _ _ _ => true
      | Expr.var n => (rt.lookupStorageBase? n).isSome
      | _ => false) = false)
    (he : ExprEvals ctx rt e v rt)
    (ha : rt.assignLocal? name v = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.assign (LValue.var name) e) (.normal rt') := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  have hwants : (LValue.var name).wantsMemoryRefRhs rt = false := by
    simp [LValue.wantsMemoryRefRhs, hnm]
  have heA : ExprEvalsA ans ctx rt e v rt := exprEvals_to_A ans he
  have hres : runAns ans ((LValue.var name).resolveWithRuntime ctx rt) =
      .ok (ResolvedLValue.local name, rt) := by
    obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp hl
    simp [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
      hnsb, hv0, solidcore_simps]; rfl
  have hwrite : ResolvedLValue.write ctx rt (ResolvedLValue.local name) v = .ok rt' := by
    simp [ResolvedLValue.write, ha]
  cases e with
  | var src =>
    simp only [hnm, hwants, Bool.false_eq_true, if_false]
    change runAns ans ((Expr.eval ctx rt (Expr.var src)).caught >>= fun res => _) = _
    rw [runAns_bind, runAns_caught_ok ans _ _ heA.eval]
    change runAns ans (((LValue.var name).resolveWithRuntime ctx rt).caught >>= fun res => _) = _
    rw [runAns_bind, runAns_caught_ok ans _ _ hres]
    simp only [hns, Bool.false_eq_true, if_false, hwrite]; rfl
  | _ =>
    simp only [hwants, Bool.false_eq_true, if_false]
    change runAns ans ((Expr.eval ctx rt _).caught >>= fun res => _) = _
    rw [runAns_bind, runAns_caught_ok ans _ _ heA.eval]
    change runAns ans (((LValue.var name).resolveWithRuntime ctx rt).caught >>= fun res => _) = _
    rw [runAns_bind, runAns_caught_ok ans _ _ hres]
    simp only [hwrite]; rfl

/-- The `canCall` payload encoded by SolidCore equals `canCallPayloadBytes`. -/
theorem ozCanCall_payload_eq (c t sel : Nat) :
    wordToBytesBE 4 3070268947 ++
      (w32 c ++ w32 t ++ (wordToBytesBE 4 sel ++ List.replicate 28 0)) =
      canCallPayloadBytes c t sel := by
  simp only [canCallPayloadBytes, canCallSel, List.append_assoc]

/-- Evaluating the `abi.encodeWithSelector(canCall.selector, caller, target, selector)`
    expression inside `AuthorityUtils.canCallWithDelay`. -/
theorem eval_ozCanCall_encode {ctx : Context} {rt : Runtime} {c t sel : Nat}
    (hc : c < 2 ^ 160) (ht : t < 2 ^ 160) (hsel : sel < 2 ^ 32)
    (hlc : rt.lookupLocal? "caller" = some (Value.word c))
    (hlt : rt.lookupLocal? "target" = some (Value.word t))
    (hls : rt.lookupLocal? "selector" = some (Value.fixedBytes 4 sel)) :
    ExprEvals ctx rt
      (Expr.encode EncodeKind.withSelector (some (Expr.word 3070268947)) []
        [Ty.address, Ty.address, Ty.fixedBytes 4]
        [Expr.var "caller", Expr.var "target", Expr.var "selector"])
      (Value.bytes (canCallPayloadBytes c t sel)) rt := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
  have hw : Expr.evalFuel (k + 4) ctx rt (Expr.word 3070268947) =
      pure (Value.word 3070268947, rt) := by
    simp [Expr.evalFuel, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq]
  have hvc : Expr.evalFuel (k + 3) ctx rt (Expr.var "caller") = pure (Value.word c, rt) := by
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlc, Runtime.derefMemoryValue, solidcore_simps]
  have hvt : Expr.evalFuel (k + 2) ctx rt (Expr.var "target") = pure (Value.word t, rt) := by
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlt, Runtime.derefMemoryValue, solidcore_simps]
  have hvs : Expr.evalFuel (k + 1) ctx rt (Expr.var "selector") =
      pure (Value.fixedBytes 4 sel, rt) := by
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hls, Runtime.derefMemoryValue, solidcore_simps]
  have hlist : Expr.evalListFuel (k + 5) ctx rt
      [Expr.word 3070268947, Expr.var "caller", Expr.var "target", Expr.var "selector"] =
      pure ([Value.word 3070268947, Value.word c, Value.word t, Value.fixedBytes 4 sel], rt) := by
    simp only [Expr.evalListFuel, hw, hvc, hvt, hvs, solidcore_simps]
  rw [Expr.evalFuel]; simp only [hlist, Value.expectWord, Runtime.materializeForValueUseList,
    Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
    encode_addr_addr_b4 c t sel hc ht hsel, selectorBytes,
    norm_of_lt (by decide : 3070268947 < 2 ^ 256), ozCanCall_payload_eq c t sel,
    liftM, solidcore_simps]

/-- Evaluating the `abi.decode(abi.encodePacked(ret, new bytes(64)), (uint256, uint256))`
    expression inside `AuthorityUtils.canCallWithDelay`. -/
theorem eval_ozCanCall_decode {ctx : Context} {rt : Runtime} {ret : List Nat}
    (hm : ctx.memoryAllocationLimit? = none)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (Value.bytes ret) ∨
      ∃ id, rt.lookupLocal? "__solidcore_yul_ret" = some (Value.memoryRef id) ∧
        rt.loadMemory? id = some (Value.bytes ret)) :
    ExprEvals ctx rt
      (Expr.abiDecode [Ty.uint256, Ty.uint256] [AbiCleanup.uint 256, AbiCleanup.uint 256]
        (Expr.encode EncodeKind.packed none [0, 0] [Ty.bytesCalldata, Ty.bytesCalldata]
          [Expr.var "__solidcore_yul_ret", Expr.newBytes (Expr.word 64)]))
      (Value.tuple
        [Value.word (bytesToWordBE (((ret.map normByte ++ List.replicate 64 0).take 32).map normByte)),
         Value.word (bytesToWordBE ((((ret.map normByte ++ List.replicate 64 0).drop 32).take 32).map normByte))])
      rt := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
  have hvr : Expr.evalFuel (k + 3) ctx rt (Expr.var "__solidcore_yul_ret") =
      pure (Value.bytes ret, rt) := by
    rcases hret with h | ⟨id, h1, h2⟩
    · simp [Expr.evalFuel, Runtime.lookupStorageBase?, h, Runtime.derefMemoryValue, solidcore_simps]
    · simp [Expr.evalFuel, Runtime.lookupStorageBase?, h1, Runtime.derefMemoryValue, h2, solidcore_simps]
  have hnb : Expr.evalFuel (k + 2) ctx rt (Expr.newBytes (Expr.word 64)) =
      pure (Value.bytes (List.replicate 64 0), rt) := by
    simp [Expr.evalFuel, Context.checkMemoryAllocation, hm, normWord, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, Value.expectWord, liftM, solidcore_simps]
  have hlist : Expr.evalListFuel (k + 4) ctx rt
      [Expr.var "__solidcore_yul_ret", Expr.newBytes (Expr.word 64)] =
      pure ([Value.bytes ret, Value.bytes (List.replicate 64 0)], rt) := by
    simp only [Expr.evalListFuel, hvr, hnb, solidcore_simps]
  have henc : Expr.evalFuel (k + 5) ctx rt
      (Expr.encode EncodeKind.packed none [0, 0] [Ty.bytesCalldata, Ty.bytesCalldata]
        [Expr.var "__solidcore_yul_ret", Expr.newBytes (Expr.word 64)]) =
      pure (Value.bytes (ret.map normByte ++ List.replicate 64 0), rt) := by
    rw [Expr.evalFuel]; simp only [hlist, Runtime.materializeForValueUseList,
      Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
      packed_concat ret 64, liftM, solidcore_simps]
  have hlen : 64 ≤ (ret.map normByte ++ List.replicate 64 0).length := by simp
  have hidem : (ret.map normByte ++ List.replicate 64 0).map normByte =
      ret.map normByte ++ List.replicate 64 0 := by
    rw [List.map_append, List.map_map]; congr 1
    apply List.map_congr_left; intro x _; simp [normByte, SolidCore.Solidity.Shared.Account.byte]
  rw [Expr.evalFuel]; simp only [henc, Value.asBytes?, hidem,
    decode_two_words rt.nextMemoryByte _ hlen, solidcore_simps]

/-- Normalizing `byteArrayToBytes bs` is the identity. -/
theorem map_normByte_byteArrayToBytes (bs : ByteArray) :
    (byteArrayToBytes bs).map normByte = byteArrayToBytes bs := by
  unfold byteArrayToBytes
  rw [List.map_map]; apply List.map_congr_left; intro x _
  simp [normByte, SolidCore.Solidity.Shared.Account.byte, Nat.mod_eq_of_lt x.toNat_lt]

/-- For any `ret : ByteArray`, the 2-word decode of `byteArrayToBytes ret ++ 64 zeros`
    yields `bytesToWordBE (((scPad ret.toList 64).drop 0).take 32)` and
    `bytesToWordBE (((scPad ret.toList 64).drop 32).take 32)`. -/
theorem decode_words_eq_scPad (ret : ByteArray) :
    bytesToWordBE ((((byteArrayToBytes ret).map normByte ++ List.replicate 64 0).take 32).map normByte) =
      bytesToWordBE (((scPad ret.toList 64).drop 0).take 32) ∧
    bytesToWordBE (((((byteArrayToBytes ret).map normByte ++ List.replicate 64 0).drop 32).take 32).map normByte) =
      bytesToWordBE (((scPad ret.toList 64).drop 32).take 32) := by
  have hnorm := map_normByte_byteArrayToBytes ret
  have hpad : byteArrayToBytes ret ++ List.replicate 64 0 = scPad ret.toList 64 := rfl
  have hall : (scPad ret.toList 64).map normByte = scPad ret.toList 64 := by
    rw [← hpad, List.map_append, hnorm]; congr 1
  have h1 : ((scPad ret.toList 64).take 32).map normByte =
      (scPad ret.toList 64).take 32 := by rw [List.map_take, hall]
  have h2 : (((scPad ret.toList 64).drop 32).take 32).map normByte =
      ((scPad ret.toList 64).drop 32).take 32 := by
    rw [List.map_take, List.map_drop, hall]
  simp only [hnorm, hpad, h1, h2, List.drop_zero, and_self]

/-- Post-staticcall `Runtime` after `AuthorityUtils.canCallWithDelay` executes its
    `staticcall` to `auth` with payload `canCallPayloadBytes c t sel`. -/
def ozCanCallPostState (ans : Answerer) (ctx : Context) (rt : Runtime)
    (auth c t sel : Nat) : State × ExternalInteraction :=
  let payload := canCallPayloadBytes c t sel
  let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
  (adoptWorld resp.postWorld ctx rt.state,
   ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall
     (normWord auth) payload 0 none))

/-- Pure helper: `w0 ≠ 0` as a Solidity `bool` word (`0` or `1`). -/
def ozCanCallImmWord (w0 : Nat) : Nat := if w0 = 0 then 0 else 1

/-- Pure helper: `delay` word computed by `AuthorityUtils.canCallWithDelay`. -/
def ozCanCallDelayWord (w1 : Nat) : Nat :=
  if w1 / 2 ^ 32 = 0 then w1 % 2 ^ 32 else 0

/-- Helper: stepping the 6 leading `Stmt.skip`s of `ozCanCallWithDelayBody`. -/
theorem stmtList_six_skips (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (rt : Runtime) (s : Stmt) (res : Result)
    (h : StmtEvalsA ans table ctx rt s res) :
    StmtListEvalsA ans table ctx rt
      [Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip, Stmt.skip, s] res := by
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  refine stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) ?_
  cases res with
  | normal _ => exact stmtListEvalsA_cons_normal h (stmtListEvalsA_nil _ _ _ _)
  | _ => exact stmtListEvalsA_cons_abrupt h (fun _ h => nomatch h)

private theorem ozCanCall_delay_cond {ctx : Context} {rt : Runtime} {w1 : Nat} (hw1 : w1 < 2 ^ 256)
    (hlw1 : rt.lookupLocal? "__solidcore_yul_w1" = some (Value.word w1)) :
    ExprEvals ctx rt
      (Expr.binary BinaryOp.eq
        (Expr.castOp CastKind.uintCleanup 256
          (Expr.binary BinaryOp.shr (Expr.var "__solidcore_yul_w1") (Expr.word 32)))
        (Expr.word 0))
      (Value.word (if w1 / 2 ^ 32 = 0 then 1 else 0)) rt := by
  have hsh : w1 / 2 ^ 32 < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_self w1 _) hw1
  have hlt256 : ∀ n : Nat, ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      n % 115792089237316195423570985008687907853269984665640564039457584007913129639936) := fun n =>
    Nat.not_le.mpr (Nat.mod_lt n (Nat.two_pow_pos 256))
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by simp [Expr.orderFuel] at hfuel; omega⟩
  have hshrW : SolidCore.Solidity.Shared.shrWord 32 w1 = w1 / 2 ^ 32 := by
    have hw1' : w1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936 := hw1
    have hsh' : w1 / 4294967296 <
        115792089237316195423570985008687907853269984665640564039457584007913129639936 := hsh
    simp [SolidCore.Solidity.Shared.shrWord, SolidCore.Solidity.Shared.ofEvmWord,
      SolidCore.Solidity.Shared.toEvmWord, EvmYul.UInt256.shiftRight, EvmYul.UInt256.ofNat,
      EvmYul.UInt256.toNat, EvmYul.UInt256.size, SolidCore.Solidity.Shared.norm, wordModulus_eq,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hw1', Nat.mod_eq_of_lt hsh']
  have hmod_sh : w1 / 4294967296 %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      w1 / 4294967296 := Nat.mod_eq_of_lt hsh
  norm_num at hsh
  simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlw1, Runtime.derefMemoryValue,
    BinaryOp.apply, BinaryOp.applyWord, BinaryOp.preservesFixedBytesWidth, uintCleanup?,
    uintCast?, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, wordEq, boolWord,
    hshrW, hlt256, hmod_sh, Nat.not_le.mpr hsh, Value.forceAbiLazy, Value.asStorageWord?,
    SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]

/-- Helper: stepping the `if (w1 >> 32 == 0)` delay assignment inside `canCallWithDelay`. -/
theorem ozCanCall_delay_branch {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {w1 : Nat} (hw1 : w1 < 2 ^ 256)
    (hlw1 : rt.lookupLocal? "__solidcore_yul_w1" = some (Value.word w1))
    (hnm : rt.lookupMemoryRef? "delay" = none)
    (hnsb : rt.lookupStorageBase? "delay" = none)
    (hld : (rt.lookupLocal? "delay").isSome = true)
    (ha : rt.assignLocal? "delay" (Value.word (ozCanCallDelayWord w1)) = some rt') :
    StmtEvalsA ans table ctx rt
      (Stmt.ifElse
        (Expr.binary BinaryOp.eq
          (Expr.castOp CastKind.uintCleanup 256
            (Expr.binary BinaryOp.shr (Expr.var "__solidcore_yul_w1") (Expr.word 32)))
          (Expr.word 0))
        (Stmt.assign (LValue.var "delay")
          (Expr.castOp CastKind.uintCast 32
            (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w1"))))
        (Stmt.assign (LValue.var "delay")
          (Expr.castOp CastKind.uintCast 32 (Expr.word 0))))
      (.normal rt') := by
  have hcond := ozCanCall_delay_cond (ctx := ctx) hw1 hlw1
  have hlt256 : ∀ n : Nat, ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤
      n % 115792089237316195423570985008687907853269984665640564039457584007913129639936) := fun n =>
    Nat.not_le.mpr (Nat.mod_lt n (Nat.two_pow_pos 256))
  by_cases hz : w1 / 2 ^ 32 = 0
  · rw [if_pos hz] at hcond
    refine stmtEvalsA_ifElse_true (exprEvals_to_A ans hcond) rfl (by decide)
      (stmtEvalsA_assign_var hnm hnsb hld rfl ?_ (by simpa [ozCanCallDelayWord, hz] using ha))
    intro fuel hfuel; obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 4 := ⟨fuel - 4, by simp [Expr.orderFuel] at hfuel; omega⟩
    have hmod_w1 : w1 % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = w1 :=
      Nat.mod_eq_of_lt hw1
    norm_num at hw1
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlw1, Runtime.derefMemoryValue, uintCleanup?,
      uintCast?, SolidCore.Solidity.Shared.norm, wordModulus_eq, hlt256, hmod_w1, Nat.not_le.mpr hw1, Value.forceAbiLazy,
      Value.asStorageWord?, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps,
      ozCanCallDelayWord, show w1 < 4294967296 by omega]
  · rw [if_neg hz] at hcond
    refine stmtEvalsA_ifElse_false (exprEvals_to_A ans hcond) rfl (by decide)
      (stmtEvalsA_assign_var hnm hnsb hld rfl ?_ (by simpa [ozCanCallDelayWord, hz] using ha))
    intro fuel hfuel; obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by simp [Expr.orderFuel] at hfuel; omega⟩
    simp [Expr.evalFuel, uintCast?, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq,
      Value.forceAbiLazy, Value.asStorageWord?, SolI.ofExcept, liftM, monadLift,
      MonadLift.monadLift, solidcore_simps, ozCanCallDelayWord, show ¬ w1 < 4294967296 by omega]

end VeritySolidCore.Direct.Bytes
