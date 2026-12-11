/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayed — Layer-3 SolidCore rules
  for the delayed execution branches (Branches 4, 5, 6) of OpenZeppelin 5
  `AccessManaged._checkCanCall(address, bytes)`:
  - `ozAM_write_consumingSchedule`: `$._consumingSchedule = bit` packed-lane RMW.
  - `eval_ozConsume_encode`: `abi.encodeWithSelector(consumeScheduledOp.selector, caller, data)`.
  - `ozCheck_delayed_prefix`: steps `$._consumingSchedule = 1` + `authority()` hoist.
  - `ozCheckCanCall_delayed_noCode`: Branch 4 (empty authority code → empty revert).
  - `ozCheckCanCall_delayed_revert`: Branch 5 (authority call reverts → raw revert bubble).
  - `ozCheckCanCall_delayed_ok`: Branch 6 (authority call succeeds + `_consumingSchedule = 0`).
  - `ozCheckCanCall_call`: general caller-side `internalCall` wrapper for `_checkCanCall`.
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCoreBranches

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core
open EvmCompiler.Simulation

/-- `$._consumingSchedule = bit` (`bit ∈ {0, 1}`) updates byte 20 of `amSlot`. -/
theorem ozAM_write_consumingSchedule {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot bit : Nat}
    (hslot : amSlot < 2 ^ 256) (hbit : bit < 2)
    (hl : rt.lookupStorageBase? "$" = some (StorageBase.slot amSlot ozAMStorageLayout)) :
    StmtEvalsA ans table ctx rt
      (Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word bit))
      (.normal { rt with
        state := rt.state.storeSlot amSlot (wordReplaceBitRange 160 8 (rt.state.loadSlot amSlot) bit) }) := by
  have h := stmtEvalsA_structPackedWrite (ans := ans) (table := table) (ctx := ctx) (rt := rt)
    (p := "$") (rhs := Expr.word bit) (root := amSlot) (ord := 1) (off := 0) (o := 20) (b := 1)
    (v := bit) (cty := Ty.bool)
    (ls := [StorageLayout.packedScalar 0 20 false Ty.address,
      StorageLayout.packedScalar 20 1 false Ty.bool])
    hl hslot (by decide)
    (by simp [StorageLayouts.fieldOffsetAndLayout?, StorageLayouts.fieldOffsetAndLayoutFrom?,
      StorageLayout.cursorStep, wordBytes])
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, normWord, norm_of_lt (Nat.lt_trans hbit (by decide))])
    (fun _ h => nomatch h) (fun _ _ _ h => nomatch h)
    (Nat.lt_trans hbit (by decide)) (Or.inr ⟨rfl, hbit⟩)
  have hslot' : (amSlot + 0) % 2 ^ 256 = amSlot := by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt hslot
  rw [hslot'] at h
  exact h

/-- Evaluating `abi.encodeWithSelector(consumeScheduledOp.selector, caller, data)`. -/
theorem eval_ozConsume_encode {ctx : Context} {rt : Runtime} {c : Nat} {cd : List Nat}
    (hc : c < 2 ^ 160)
    (hlc : rt.lookupLocal? "caller" = some (Value.word c))
    (hld : rt.lookupLocal? "data" = some (Value.bytes cd)) :
    ExprEvals ctx rt
      (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) []
        [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"])
      (Value.bytes (consumePayloadBytes c cd)) rt := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 5 := ⟨fuel - 5, by simp [Expr.orderFuel, Expr.listEvalFuel] at hfuel; omega⟩
  have hw : Expr.evalFuel (k + 3) ctx rt (Expr.word 2496124910) = pure (Value.word 2496124910, rt) := by
    simp [Expr.evalFuel, normWord, norm_of_lt (by decide : 2496124910 < 2 ^ 256)]
  have hvc : Expr.evalFuel (k + 2) ctx rt (Expr.var "caller") = pure (Value.word c, rt) := by
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlc, Runtime.derefMemoryValue, solidcore_simps]
  have hvd : Expr.evalFuel (k + 1) ctx rt (Expr.var "data") = pure (Value.bytes cd, rt) := by
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hld, Runtime.derefMemoryValue, solidcore_simps]
  have hlist : Expr.evalListFuel (k + 4) ctx rt
      [Expr.word 2496124910, Expr.var "caller", Expr.var "data"] =
      pure ([Value.word 2496124910, Value.word c, Value.bytes cd], rt) := by
    simp only [Expr.evalListFuel, hw, hvc, hvd, solidcore_simps]
  have hcp : wordToBytesBE 4 2496124910 ++ (w32 c ++ w32 64 ++ (w32 cd.length ++ abiPadRightWord cd)) =
      consumePayloadBytes c cd := by
    simp only [consumePayloadBytes, consumeSel, List.append_assoc]
  rw [Expr.evalFuel]; simp only [hlist, Value.expectWord, Runtime.materializeForValueUseList,
    Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel,
    encode_addr_bytes c cd hc, selectorBytes, norm_of_lt (by decide : 2496124910 < 2 ^ 256),
    hcp, liftM, solidcore_simps]

/-- `consumePayloadBytes c cd` is already normalized under `normByte` when `cd` is. -/
theorem map_normByte_consumePayloadBytes (c : Nat) (cd : List Nat) (hnorm : cd.map normByte = cd) :
    (consumePayloadBytes c cd).map normByte = consumePayloadBytes c cd := by
  have h0 : normByte 0 = 0 := rfl
  simp only [consumePayloadBytes, abiPadRightWord, w32, List.map_append,
    map_normByte_wordToBytesBE, hnorm, List.map_replicate, h0]

/-- Post-staticcall `State` produced by `canCallWithDelay` inside `_checkCanCall`. -/
def ozCheckPostStaticState (ans : Answerer) (ctx : Context) (rt : Runtime)
    (amSlot c : Nat) (cd : List Nat) : State × CallResponse :=
  let auth := laneOf (rt.state.loadSlot amSlot) 0 20
  let sel := bytesToWordBE ((cd.take 4).map normByte)
  let payload := canCallPayloadBytes c ctx.self sel
  let resp := ans (Query.external (snapshotWorld ctx rt.state)
    (ExternalRequest.call (buildCallRequest ctx .staticcall (normWord auth) payload 0 none)))
  let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
    (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall
      (normWord auth) payload 0 none))).state
  (stPost, resp)

/-- Helper: executing a 1-element statement list matches executing the single statement. -/
lemma stmtListEvalsA_singleton {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {s : Stmt} {res : Result}
    (hs : StmtEvalsA ans table ctx rt s res) :
    StmtListEvalsA ans table ctx rt [s] res := by
  cases res with
  | normal r => exact stmtListEvalsA_cons_normal hs (stmtListEvalsA_nil _ _ _ _)
  | _ => exact stmtListEvalsA_cons_abrupt hs (fun _ h => nomatch h)

private theorem ozCheck_delayed_gt_pos {ctx : Context} {r0 : Runtime} {amSlot auth c sel delay : Nat}
    {cd : List Nat} (hdelPos : 0 < delay) (hdelLt : delay < 2 ^ 32)
    (hloc : r0.locals = [ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd]) :
    ExprEvals ctx r0.pushScope
      (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay"))
        (Expr.castOp CastKind.uintCast 32 (Expr.word 0))) (Value.word 1) r0.pushScope := by
  intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 4 := ⟨f - 4, by simp [Expr.orderFuel] at hf; omega⟩
  have hdel256 : delay < 2 ^ 256 := Nat.lt_trans hdelLt (by decide : 2 ^ 32 < 2 ^ 256)
  have hd32 : ¬ (4294967296 ≤ delay % 115792089237316195423570985008687907853269984665640564039457584007913129639936) := by
    omega
  have hdMod : delay % 4294967296 = delay := Nat.mod_eq_of_lt hdelLt
  have hgtW : SolidCore.Solidity.Shared.gtWord delay 0 = 1 := by
    have hlt : ({ toBitVec := BitVec.ofNat 256 0 } : EvmYul.UInt256) < { toBitVec := BitVec.ofNat 256 delay } := by
      show (BitVec.ofNat 256 0).toNat < (BitVec.ofNat 256 delay).toNat
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hdel256]; exact hdelPos
    simp only [SolidCore.Solidity.Shared.gtWord, SolidCore.Solidity.Shared.liftEvmBinary,
      SolidCore.Solidity.Shared.ofEvmWord, SolidCore.Solidity.Shared.toEvmWord, EvmYul.UInt256.gt,
      EvmYul.UInt256.ofNat, EvmYul.UInt256.toNat, SolidCore.Solidity.Shared.norm, wordModulus_eq,
      Nat.mod_eq_of_lt hdel256, Nat.zero_mod, hlt, decide_true, EvmYul.UInt256.fromBool]; rfl
  simp [Expr.evalFuel, Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc,
    ozCheckPostFrame, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, BinaryOp.apply,
    BinaryOp.applyWord, BinaryOp.preservesFixedBytesWidth, uintCleanup?, uintCast?, normWord,
    SolidCore.Solidity.Shared.norm, wordModulus_eq, hd32, hdMod, hgtW, Value.forceAbiLazy,
    Value.asStorageWord?, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]

private theorem ozCheck_delayed_inner {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {stPost : State} {mem : MemoryMap} {nm nmb amSlot auth c sel delay : Nat} {cd rd : List Nat}
    {nAM nAuth nCC : String} {res : Result} (htab : OzAMTable table amSlot nAM nAuth nCC) (hslot : amSlot < 2 ^ 256)
    (hdelPos : 0 < delay) (hdelLt : delay < 2 ^ 32) :
    let st1 := stPost.storeSlot amSlot (wordReplaceBitRange 160 8 (stPost.loadSlot amSlot) 1)
    let auth2 := laneOf (st1.loadSlot amSlot) 0 20
    let r0 : Runtime := { state := stPost, locals := [ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rd }
    StmtListEvalsA ans table ctx
      { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rd }
      [Stmt.tryExternalCall SolidCore.Solidity.Shared.Call.ExternalCallKind.call (Expr.var "_sol_hoist_0")
         (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) [] [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"]) (Expr.word 0) none false true [] [] Stmt.skip [],
       Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 0)] res →
    StmtListEvalsA ans table ctx r0
      [Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.var "immediate"))
        (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay")) (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))
          (ozCheckDelayedBlock nAuth) (Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])]) Stmt.skip]
      (res.mapRuntime (fun r => r.popScope.popScope)) := by
  intro st1 auth2 r0 hbody
  set r1 : Runtime := { r0.pushScope.pushScope with state := st1 }
  have hw1 : StmtEvalsA ans table ctx r0.pushScope.pushScope (Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 1)) (.normal r1) :=
    ozAM_write_consumingSchedule hslot (by decide) (by simp [r0, ozCheckPostFrame, Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
  set r2 := r1.declareLocal "_sol_hoist_0" (Value.word 0)
  have hvH : StmtEvalsA ans table ctx r1 (Stmt.varDecl Ty.address "_sol_hoist_0" none) (.normal r2) := by
    simpa [r2, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx r1 Ty.address "_sol_hoist_0"
  set r3 : Runtime := { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rd }
  have hraw2 : st1.loadSlot amSlot < 2 ^ 256 := by
    simp only [st1, State.loadSlot, State.storeSlot, StorageMap.lookup?, StorageMap.insertLoop]; rw [Std.HashMap.get?_insert]; simp only [beq_self_eq_true, ↓reduceIte]; exact norm_lt _
  have hhoist := ozCheck_hoist_authority (ans := ans) (table := table) (ctx := ctx) (rt := r2) (rt' := r3) htab hslot hraw2
    (by simp [r2, r1, r0, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r2, r1, r0, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r2, r1, r0, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r2, r1, r0, r3, Runtime.declareLocal, Runtime.pushScope, Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?]; rfl)
  have hdelBlk := stmtEvalsA_block (stmtListEvalsA_cons_normal hw1 (stmtListEvalsA_cons_normal hvH (stmtListEvalsA_cons_normal hhoist hbody)))
  have hif2 := stmtEvalsA_ifElse_true (table := table) (e := Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])
    (exprEvals_to_A ans (ozCheck_delayed_gt_pos hdelPos hdelLt rfl)) rfl (by decide) hdelBlk
  have hnot0 : ExprEvals ctx r0 (Expr.unary UnaryOp.logicalNot (Expr.var "immediate")) (Value.word 1) r0 := by
    intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by simp [Expr.orderFuel] at hf; omega⟩
    simp [Expr.evalFuel, r0, ozCheckPostFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, UnaryOp.apply, wordTruthy, boolWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]
  have hif1 := stmtEvalsA_ifElse_true (table := table) (e := Stmt.skip) (exprEvals_to_A ans hnot0) rfl (by decide) (stmtEvalsA_block (stmtListEvalsA_singleton hif2))
  have hmap : (res.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope = res.mapRuntime (fun r => r.popScope.popScope) := by cases res <;> rfl
  rw [hmap] at hif1; exact stmtListEvalsA_singleton hif1

/-- Helper: entering the delayed block (`imm = 0`, `0 < delay`) through
    `$._consumingSchedule = 1` and `authority()` hoist (CPS). -/
theorem ozCheck_delayed_prefix {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length)
    (himm : (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).1 = 0)
    (hdelPos : 0 < (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).2) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let sel := bytesToWordBE ((cd.take 4).map normByte)
    let stPost := (ozCheckPostStaticState ans ctx rt amSlot c cd).1
    let resp := (ozCheckPostStaticState ans ctx rt amSlot c cd).2
    let delay := (ozCanCallOutcome resp.success resp.returnData).2
    let st1 := stPost.storeSlot amSlot (wordReplaceBitRange 160 8 (stPost.loadSlot amSlot) 1)
    let auth2 := laneOf (st1.loadSlot amSlot) 0 20
    ∀ {res : MemoryMap → Nat → Nat → Result},
      (∀ mem nm nmb, StmtListEvalsA ans table ctx
        { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }
        [Stmt.tryExternalCall SolidCore.Solidity.Shared.Call.ExternalCallKind.call (Expr.var "_sol_hoist_0")
           (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) [] [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"])
           (Expr.word 0) none false true [] [] Stmt.skip [],
         Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 0)] (res mem nm nmb)) →
      ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] }
        (ozCheckCanCallBody nAM nAuth nCC) ((res mem' nm' nmb').mapRuntime (fun r => r.popScope.popScope.popScope.popScope)) := by
  intro auth sel stPost resp delay st1 auth2 res hbody
  have hdelLt : delay < 2 ^ 32 := by
    simp only [delay, ozCanCallOutcome, ozCanCallDelayWord]; split
    · split; exact Nat.mod_lt _ (by decide); exact Nat.two_pow_pos 32
    · exact Nat.two_pow_pos 32
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_after_canCall htab hm hslot hraw hc hself hcd
    (tail := [Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.var "immediate"))
      (Stmt.block [Stmt.ifElse (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay"))
          (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))
        (ozCheckDelayedBlock nAuth) (Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])]) Stmt.skip])
    (res := fun mem nm nmb => (res mem nm nmb).mapRuntime (fun r => r.popScope.popScope))
    (fun mem nm nmb => by
      change StmtListEvalsA ans table ctx
        { state := stPost,
          locals := [ozCheckPostFrame amSlot auth c ctx.self sel
            (ozCanCallOutcome resp.success resp.returnData).1 delay, [], ozCheckFrame c cd],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData } _ _
      rw [himm]; exact ozCheck_delayed_inner htab hslot hdelPos hdelLt (hbody mem nm nmb))
  refine ⟨mem', nm', nmb', ?_⟩
  cases hrr : res mem' nm' nmb' <;> simpa [ozCheckCanCallBody, ozCheckDelayedBlock, hrr, Result.mapRuntime] using h

private theorem ozCheck_delayed_call_args {ctx : Context} {r3 : Runtime}
    {amSlot auth auth2 c sel delay : Nat} {cd : List Nat} (hc : c < 2 ^ 160)
    (hloc : r3.locals = [[("_sol_hoist_0", Value.word auth2)], [],
      ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd]) :
    (Expr.var "_sol_hoist_0").evalWithRuntimeByContext ctx r3 = .ok (Value.word auth2, r3) ∧
    (Expr.word 0).evalWithRuntimeByContext ctx r3 = .ok (Value.word 0, r3) ∧
    (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) []
      [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"]).evalWithRuntimeByContext ctx r3 =
      .ok (Value.bytes (consumePayloadBytes c cd), r3) := by
  refine ⟨exprEvals_to_evalWithRuntime (by
      intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
      simp [Expr.evalFuel, Runtime.lookupStorageBase?, Runtime.lookupLocal?, hloc, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps]),
    exprEvals_to_evalWithRuntime (by
      intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
      simp [Expr.evalFuel, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq]),
    exprEvals_to_evalWithRuntime (eval_ozConsume_encode (ctx := ctx) (rt := r3) (cd := cd) hc
      (by simp [Runtime.lookupLocal?, hloc, ozCheckPostFrame, ozCheckFrame, LocalEnv.lookup?, Frame.lookup?])
      (by simp [Runtime.lookupLocal?, hloc, ozCheckPostFrame, ozCheckFrame, LocalEnv.lookup?, Frame.lookup?]))⟩

/-- Branch 4 of `_checkCanCall`: delayed execution with empty authority code reverts empty. -/
theorem ozCheckCanCall_delayed_noCode {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length) (hnorm : cd.map normByte = cd)
    (himm : (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).1 = 0)
    (hdelPos : 0 < (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).2)
    (hnoCode : ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
      (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).envAccountHasCode
      ctx (laneOf (((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
        (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).loadSlot amSlot) 0 20) = false) :
    let stPost := (ozCheckPostStaticState ans ctx rt amSlot c cd).1
    let resp := (ozCheckPostStaticState ans ctx rt amSlot c cd).2
    let st1 := stPost.storeSlot amSlot (wordReplaceBitRange 160 8 (stPost.loadSlot amSlot) 1)
    ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] } (ozCheckCanCallBody nAM nAuth nCC)
      (.reverted { state := st1, locals := [ozCheckFrame c cd], memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                   returnData := byteArrayToBytes resp.returnData } RevertData.empty) := by
  intro stPost resp st1
  set auth := laneOf (rt.state.loadSlot amSlot) 0 20; set sel := bytesToWordBE ((cd.take 4).map normByte)
  set delay := (ozCanCallOutcome resp.success resp.returnData).2; set auth2 := laneOf (st1.loadSlot amSlot) 0 20
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_delayed_prefix htab hm hslot hraw hc hself hcd himm hdelPos
    (res := fun mem nm nmb => .reverted
      { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [],
          ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData } RevertData.empty)
    (fun mem nm nmb => by
      obtain ⟨hT, hV, hC⟩ := ozCheck_delayed_call_args (ctx := ctx)
        (r3 :=
          { state := st1,
            locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd],
            memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }) hc rfl
      exact stmtListEvalsA_cons_abrupt (stmtEvalsA_tryExternalCall_noCode (ans := ans) (table := table) (kind := .call)
        (cd := consumePayloadBytes c cd) (returns := []) (cleanups := []) (successBody := Stmt.skip) (catches := [])
        hT hV hC (by simp [Value.asBytes?, map_normByte_consumePayloadBytes c cd hnorm])
        (norm_of_lt (Nat.lt_trans (laneOf_lt _ 0 20) (by decide : 2 ^ 160 < 2 ^ 256))) (Or.inl hns) hnoCode) (fun _ h => nomatch h))
  exact ⟨mem', nm', nmb', by simpa [Result.mapRuntime, Runtime.popScope] using h⟩

/-- Branch 5 of `_checkCanCall`: delayed execution where `consumeScheduledOp` reverts. -/
theorem ozCheckCanCall_delayed_revert {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length) (hnorm : cd.map normByte = cd)
    (himm : (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).1 = 0)
    (hdelPos : 0 < (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).2)
    (hhasCode : ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
      (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).envAccountHasCode
      ctx (laneOf (((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
        (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).loadSlot amSlot) 0 20) = true)
    (hfail : (ans (Query.external (snapshotWorld ctx ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
        (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)))
      (ExternalRequest.call (buildCallRequest ctx .call
        (laneOf (((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
          (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).loadSlot amSlot) 0 20)
        (consumePayloadBytes c cd) 0 none)))).success = false) :
    let stPost := (ozCheckPostStaticState ans ctx rt amSlot c cd).1
    let st1 := stPost.storeSlot amSlot (wordReplaceBitRange 160 8 (stPost.loadSlot amSlot) 1)
    let auth2 := laneOf (st1.loadSlot amSlot) 0 20
    let resp2 := ans (Query.external (snapshotWorld ctx st1)
      (ExternalRequest.call (buildCallRequest ctx .call auth2 (consumePayloadBytes c cd) 0 none)))
    let st2 := ({ rt with state := adoptWorld resp2.postWorld ctx st1 }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp2 .call auth2 (consumePayloadBytes c cd) 0 none))).state
    ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] } (ozCheckCanCallBody nAM nAuth nCC)
      (.reverted { state := st2, locals := [ozCheckFrame c cd], memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                   returnData := byteArrayToBytes resp2.returnData } (RevertData.fromRawBytes (byteArrayToBytes resp2.returnData))) := by
  intro stPost st1 auth2 resp2 st2
  set auth := laneOf (rt.state.loadSlot amSlot) 0 20; set sel := bytesToWordBE ((cd.take 4).map normByte)
  set resp := (ozCheckPostStaticState ans ctx rt amSlot c cd).2; set delay := (ozCanCallOutcome resp.success resp.returnData).2
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_delayed_prefix htab hm hslot hraw hc hself hcd himm hdelPos
    (res := fun mem nm nmb => .reverted { state := st2, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp2.returnData } (RevertData.fromRawBytes (byteArrayToBytes resp2.returnData)))
    (fun mem nm nmb => by
      obtain ⟨hT, hV, hC⟩ := ozCheck_delayed_call_args (ctx := ctx) (r3 := { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }) hc rfl
      have hrv := stmtEvalsA_tryExternalCall_revert (ans := ans) (table := table) (checkCode := true) (returns := [])
        (cleanups := []) (successBody := Stmt.skip) hT hV hC (by simp [Value.asBytes?, map_normByte_consumePayloadBytes c cd hnorm])
        (norm_of_lt (Nat.lt_trans (laneOf_lt _ 0 20) (by decide : 2 ^ 160 < 2 ^ 256))) (Or.inl hns) (Or.inr hhasCode) hfail
      exact stmtListEvalsA_cons_abrupt (by simpa only [st2, resp2, scCallQuery, Runtime.recordExternalInteraction, decodeCallResponse, map_normByte_byteArrayToBytes] using hrv) (fun _ h => nomatch h))
  exact ⟨mem', nm', nmb', by simpa [Result.mapRuntime, Runtime.popScope] using h⟩

/-- Branch 6 of `_checkCanCall`: delayed execution where `consumeScheduledOp` succeeds,
    followed by `$._consumingSchedule = false`. -/
theorem ozCheckCanCall_delayed_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none) (hns : ctx.selfDispatch? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length) (hnorm : cd.map normByte = cd)
    (himm : (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).1 = 0)
    (hdelPos : 0 < (ozCanCallOutcome (ozCheckPostStaticState ans ctx rt amSlot c cd).2.success
      (ozCheckPostStaticState ans ctx rt amSlot c cd).2.returnData).2)
    (hhasCode : ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
      (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).envAccountHasCode
      ctx (laneOf (((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
        (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).loadSlot amSlot) 0 20) = true)
    (hsucc : (ans (Query.external (snapshotWorld ctx ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
        (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)))
      (ExternalRequest.call (buildCallRequest ctx .call
        (laneOf (((ozCheckPostStaticState ans ctx rt amSlot c cd).1.storeSlot amSlot
          (wordReplaceBitRange 160 8 ((ozCheckPostStaticState ans ctx rt amSlot c cd).1.loadSlot amSlot) 1)).loadSlot amSlot) 0 20)
        (consumePayloadBytes c cd) 0 none)))).success = true) :
    let stPost := (ozCheckPostStaticState ans ctx rt amSlot c cd).1
    let st1 := stPost.storeSlot amSlot (wordReplaceBitRange 160 8 (stPost.loadSlot amSlot) 1)
    let auth2 := laneOf (st1.loadSlot amSlot) 0 20
    let resp2 := ans (Query.external (snapshotWorld ctx st1)
      (ExternalRequest.call (buildCallRequest ctx .call auth2 (consumePayloadBytes c cd) 0 none)))
    let st2 := ({ rt with state := adoptWorld resp2.postWorld ctx st1 }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp2 .call auth2 (consumePayloadBytes c cd) 0 none))).state
    let st3 := st2.storeSlot amSlot (wordReplaceBitRange 160 8 (st2.loadSlot amSlot) 0)
    ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] } (ozCheckCanCallBody nAM nAuth nCC)
      (.normal { state := st3, locals := [ozCheckFrame c cd], memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                 returnData := byteArrayToBytes resp2.returnData }) := by
  intro stPost st1 auth2 resp2 st2 st3
  set auth := laneOf (rt.state.loadSlot amSlot) 0 20; set sel := bytesToWordBE ((cd.take 4).map normByte)
  set resp := (ozCheckPostStaticState ans ctx rt amSlot c cd).2; set delay := (ozCanCallOutcome resp.success resp.returnData).2
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_delayed_prefix htab hm hslot hraw hc hself hcd himm hdelPos
    (res := fun mem nm nmb => .normal { state := st3, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp2.returnData })
    (fun mem nm nmb => by
      obtain ⟨hT, hV, hC⟩ := ozCheck_delayed_call_args (ctx := ctx) (r3 := { state := st1, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }) hc rfl
      have hok := stmtEvalsA_tryExternalCall_void_ok (ans := ans) (table := table) (checkCode := true) (catches := [])
        hT hV hC (by simp [Value.asBytes?, map_normByte_consumePayloadBytes c cd hnorm])
        (norm_of_lt (Nat.lt_trans (laneOf_lt _ 0 20) (by decide : 2 ^ 160 < 2 ^ 256))) (Or.inl hns) (Or.inr hhasCode) rfl hsucc
      have hw0 := ozAM_write_consumingSchedule (ans := ans) (table := table) (ctx := ctx)
        (rt := { state := st2, locals := [[("_sol_hoist_0", Value.word auth2)], [], ozCheckPostFrame amSlot auth c ctx.self sel 0 delay, [], ozCheckFrame c cd], memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp2.returnData })
        (bit := 0) hslot (by decide) (by simp [ozCheckPostFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      exact stmtListEvalsA_cons_normal (by simpa only [st2, resp2, scCallQuery, Runtime.recordExternalInteraction, decodeCallResponse, map_normByte_byteArrayToBytes] using hok)
        (stmtListEvalsA_cons_normal hw0 (stmtListEvalsA_nil _ _ _ _)))
  exact ⟨mem', nm', nmb', by simpa [Result.mapRuntime, Runtime.popScope] using h⟩

/-- Helper for evaluating the two arguments of `_checkCanCall(cVar, dVar)`. -/
lemma ozCheckCanCall_evalArgs {ans : Answerer} {ctx : Context} {rt : Runtime}
    {cVar dVar : String} {c : Nat} {cd : List Nat}
    (hcVar : rt.lookupLocal? cVar = some (Value.word c))
    (hdVar : rt.lookupLocal? dVar = some (Value.bytes cd)) :
    runAns ans (Expr.evalRefArgList ctx rt [Expr.var cVar, Expr.var dVar]) =
      .ok ([Value.word c, Value.bytes cd], rt) := by
  simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.evalRefArg, Expr.eval, Expr.evalFuel,
    Expr.listEvalFuel, Expr.orderFuel, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?,
    hcVar, hdVar, Runtime.derefMemoryValue, SolI.ofExcept, liftM, monadLift,
    MonadLift.monadLift, solidcore_simps]; rfl

/-- Caller-side wrapper for `_checkCanCall(cVar, dVar)` returning normally. -/
theorem ozCheckCanCall_call_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt r : Runtime} {nCheck cVar dVar : String} {fnCheck : InternalFunction}
    {c : Nat} {cd : List Nat}
    (hl : table.lookup? nCheck = some fnCheck)
    (hp : fnCheck.params =
      [{ name := "caller", ty := Ty.address, isStorageRef := false },
       { name := "data", ty := Ty.bytesCalldata, isStorageRef := false }])
    (hret : fnCheck.returns = [])
    (hcVar : rt.lookupLocal? cVar = some (Value.word c))
    (hdVar : rt.lookupLocal? dVar = some (Value.bytes cd))
    (hbo : StmtEvalsA ans table { ctx with checked := true }
      { rt with locals := [ozCheckFrame c cd] } fnCheck.body (.normal r)) :
    StmtEvalsA ans table ctx rt (Stmt.internalCall [] nCheck [Expr.var cVar, Expr.var dVar])
      (.normal { r with locals := rt.locals }) := by
  have hframe : fnCheck.initialFrame? [Value.word c, Value.bytes cd] = some (ozCheckFrame c cd) := by
    simp [InternalFunction.initialFrame?, hp, hret, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?,
      BindingDecl.bindArg?, Ty.coerceValue?, InternalFunction.returnDefaultBindings,
      ozCheckFrame, bind, Option.bind]
  exact stmtEvalsA_internalCall (ozCheckCanCall_evalArgs hcVar hdVar) hl hframe hbo
    (internalCallFinish_normal (by rw [hret]; rfl) (internalCallAssign_nil _ _ _))

/-- Caller-side wrapper for `_checkCanCall(cVar, dVar)` reverting. -/
theorem ozCheckCanCall_call_reverted {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt r : Runtime} {nCheck cVar dVar : String} {fnCheck : InternalFunction}
    {c : Nat} {cd : List Nat} {rd : RevertData}
    (hl : table.lookup? nCheck = some fnCheck)
    (hp : fnCheck.params =
      [{ name := "caller", ty := Ty.address, isStorageRef := false },
       { name := "data", ty := Ty.bytesCalldata, isStorageRef := false }])
    (hret : fnCheck.returns = [])
    (hcVar : rt.lookupLocal? cVar = some (Value.word c))
    (hdVar : rt.lookupLocal? dVar = some (Value.bytes cd))
    (hbo : StmtEvalsA ans table { ctx with checked := true }
      { rt with locals := [ozCheckFrame c cd] } fnCheck.body (.reverted r rd)) :
    StmtEvalsA ans table ctx rt (Stmt.internalCall [] nCheck [Expr.var cVar, Expr.var dVar])
      (.reverted r rd) := by
  have hframe : fnCheck.initialFrame? [Value.word c, Value.bytes cd] = some (ozCheckFrame c cd) := by
    simp [InternalFunction.initialFrame?, hp, hret, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?,
      BindingDecl.bindArg?, Ty.coerceValue?, InternalFunction.returnDefaultBindings,
      ozCheckFrame, bind, Option.bind]
  exact stmtEvalsA_internalCall (ozCheckCanCall_evalArgs hcVar hdVar) hl hframe hbo
    (internalCallFinish_reverted _ _ _ _ _ _)

end VeritySolidCore.Direct.Bytes
