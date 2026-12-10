/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreBranches — Layer-3 SolidCore rules
  for all remaining branches of OpenZeppelin 5 `AccessManaged._checkCanCall`:
  - `ozCheck_after_canCall`: steps `_ic_arg_3` + `canCallWithDelay` + `immediate`/`delay`.
  - `ozCheckCanCall_immediate`: Branch 2 (`imm = 1` → normal continuation).
  - `ozCheckCanCall_unauth`: Branch 3 (`imm = 0`, `delay = 0` → `AccessManagedUnauthorized`).
  - `ozCheckCanCall_delayed_noCode`: Branch 4 (empty authority code → empty revert).
  - `ozCheckCanCall_delayed_revert`: Branch 5 (authority call reverts → raw revert bubble).
  - `ozCheckCanCall_delayed_ok`: Branch 6 (authority call succeeds + `_consumingSchedule` RMWs).
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCoreMod
import VeritySolidCore.Direct.Bytes.AccessManagedDelayedModel

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- Helper: `bytesToWordBE bs < 2 ^ 32` whenever `bs.length ≤ 4`. -/
theorem bytesToWordBE_lt_32 (bs : List Nat) (h : bs.length ≤ 4) :
    bytesToWordBE bs < 2 ^ 32 := by
  have go : ∀ (l : List Nat), l.foldl (fun a b => a * 256 + normByte b) 0 < 256 ^ l.length := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : normByte x < 256 := Nat.mod_lt _ (by decide)
      have hshift : ∀ (m : List Nat) (a : Nat),
          m.foldl (fun r b => r * 256 + normByte b) a =
            a * 256 ^ m.length + m.foldl (fun r b => r * 256 + normByte b) 0 := by
        intro m; induction m with
        | nil => intro a; simp
        | cons y ys ihy =>
          intro a; simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
          rw [ihy (a * 256 + normByte y), ihy (normByte y)]; ring
      simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add, List.length_cons]
      rw [hshift xs (normByte x), Nat.pow_succ]
      have hmul : (normByte x + 1) * 256 ^ xs.length ≤ 256 * 256 ^ xs.length :=
        Nat.mul_le_mul_right _ hx
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 256] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ih _) hmul
  have h1 : bs.foldl (fun a b => a * 256 + normByte b) 0 < 2 ^ 32 := by
    have h2 := go bs
    have hp : 256 ^ bs.length ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) h
    have h3 : 256 ^ 4 = 2 ^ 32 := by decide
    exact Nat.lt_of_lt_of_le h2 (by rw [← h3]; exact hp)
  unfold bytesToWordBE
  rw [norm_of_lt (Nat.lt_trans h1 (by decide))]; exact h1

/-- Delayed execution block inside OpenZeppelin 5 `AccessManaged._checkCanCall`. -/
def ozCheckDelayedBlock (nAuth : String) : Stmt :=
  Stmt.block
    [Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 1),
     Stmt.varDecl Ty.address "_sol_hoist_0" none,
     Stmt.block
       [Stmt.varDecl Ty.address "_ret_authority_0" none,
        Stmt.captureReturn ["_ret_authority_0"]
          (Stmt.internalCall ["_ret_authority_0"] nAuth []),
        Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")],
     Stmt.tryExternalCall SolidCore.Solidity.Shared.Call.ExternalCallKind.call
       (Expr.var "_sol_hoist_0")
       (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) []
         [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"])
       (Expr.word 0) none false true [] [] Stmt.skip [],
     Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 0)]

/-- Helper: stepping `_ic_arg_3`, `canCallWithDelay`, `immediate`, and `delay` (CPS). -/
private theorem ozCheck_assign_imm_delay {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {stPost : State} {mem : MemoryMap} {nm nmb amSlot auth c sel imm delay : Nat} {cd rd : List Nat}
    {tail : List Stmt} {res : Result} :
    let s4 : Runtime :=
      { state := stPost,
        locals := [[("_ret___library_AuthorityUtils_canCallWithDelay_1", Value.word delay),
          ("_ret___library_AuthorityUtils_canCallWithDelay_0", Value.word imm),
          ("_ic_arg_3", Value.fixedBytes 4 sel)] ++ ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rd }
    let s6 : Runtime := { s4 with locals := [ozCheckPostFrame amSlot auth c ctx.self sel imm delay, [], ozCheckFrame c cd] }
    StmtListEvalsA ans table ctx s6 tail res →
    StmtListEvalsA ans table ctx s4
      (Stmt.assign (LValue.var "immediate") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0") ::
       Stmt.assign (LValue.var "delay") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1") :: tail) res := by
  intro s4 s6 htail
  set s5 : Runtime := { s4 with locals :=
    [[("_ret___library_AuthorityUtils_canCallWithDelay_1", Value.word delay),
      ("_ret___library_AuthorityUtils_canCallWithDelay_0", Value.word imm), ("_ic_arg_3", Value.fixedBytes 4 sel),
      ("_ic_arg_2", Value.word ctx.self), ("_ic_arg_1", Value.word c), ("_ic_arg_0", Value.word auth),
      ("delay", Value.word 0), ("immediate", Value.word imm), ("_sol_hoist_0", Value.word auth),
      ("$", Value.storageSlotRef amSlot ozAMStorageLayout),
      ("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)], [], ozCheckFrame c cd] }
  have himm := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := s4) (rt' := s5)
    (name := "immediate") (e := Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0") (v := Value.word imm)
    (by simp [s4, ozCheckMidFrame, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, ozCheckMidFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, ozCheckMidFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, s4, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps])
    (by simp [s4, s5, ozCheckMidFrame, Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
  have hdel := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx) (rt := s5) (rt' := s6)
    (name := "delay") (e := Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1") (v := Value.word delay)
    (by simp [s5, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s5, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s5, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s5, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, s5, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps])
    (by simp [s5, s6, ozCheckPostFrame, Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
  exact stmtListEvalsA_cons_normal himm (stmtListEvalsA_cons_normal hdel htail)

private theorem ozCheck_slice_and_call {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let sel := bytesToWordBE ((cd.take 4).map normByte)
    let payload := canCallPayloadBytes c ctx.self sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    let imm := (ozCanCallOutcome resp.success resp.returnData).1
    let delay := (ozCanCallOutcome resp.success resp.returnData).2
    ∀ {tail : List Stmt} {res : MemoryMap → Nat → Nat → Result},
      (∀ mem nm nmb, StmtListEvalsA ans table ctx
        { state := stPost, locals := [ozCheckPostFrame amSlot auth c ctx.self sel imm delay, [], ozCheckFrame c cd],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData } tail (res mem nm nmb)) →
      ∃ mem' nm' nmb', StmtListEvalsA ans table ctx { rt with locals := [ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd] }
        (Stmt.varDecl (Ty.fixedBytes 4) "_ic_arg_3" (some (Expr.castOp CastKind.fixedBytesFromBytes 4 (Expr.slice (Expr.var "data") (some (Expr.word 0)) (some (Expr.word 4))))) ::
         Stmt.varDecl Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0" none ::
         Stmt.varDecl Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1" none ::
         Stmt.captureReturn ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"]
           (Stmt.internalCall ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"] nCC [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3"]) ::
         Stmt.assign (LValue.var "immediate") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0") ::
         Stmt.assign (LValue.var "delay") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1") :: tail) (res mem' nm' nmb') := by
  intro auth sel payload resp stPost imm delay tail res htail
  set rMid : Runtime := { rt with locals := [ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd] }
  have hsel : sel < 2 ^ 32 := bytesToWordBE_lt_32 _ (by simp [hcd])
  set s1 := rMid.declareLocal "_ic_arg_3" (Value.fixedBytes 4 sel)
  have ha3 : StmtEvalsA ans table ctx rMid (Stmt.varDecl (Ty.fixedBytes 4) "_ic_arg_3" (some (Expr.castOp CastKind.fixedBytesFromBytes 4 (Expr.slice (Expr.var "data") (some (Expr.word 0)) (some (Expr.word 4)))))) (.normal s1) :=
    stmtEvalsA_varDecl_some (v := Value.fixedBytes 4 sel) (coerced := Value.fixedBytes 4 sel)
      (exprEvals_to_A ans (exprEvals_slice_bytes4_ok (Or.inl (by simp [rMid, ozCheckMidFrame, ozCheckFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])) hcd))
      (by simp [Ty.coerceValue?]; exact norm_of_lt (Nat.lt_trans hsel (by decide)))
  set s2 := s1.declareLocal "_ret___library_AuthorityUtils_canCallWithDelay_0" (Value.word 0)
  set s3 := s2.declareLocal "_ret___library_AuthorityUtils_canCallWithDelay_1" (Value.word 0)
  have hv0 : StmtEvalsA ans table ctx s1 (Stmt.varDecl Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0" none) (.normal s2) := by
    simpa [s2, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx s1 Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0"
  have hv1 : StmtEvalsA ans table ctx s2 (Stmt.varDecl Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1" none) (.normal s3) := by
    simpa [s3, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx s2 Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1"
  set rCC : Runtime := { rt with state := stPost, locals := [[("_ret___library_AuthorityUtils_canCallWithDelay_1", Value.word delay), ("_ret___library_AuthorityUtils_canCallWithDelay_0", Value.word imm), ("_ic_arg_3", Value.fixedBytes 4 sel)] ++ ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd], returnData := byteArrayToBytes resp.returnData }
  obtain ⟨mem', nm', nmb', hcc⟩ := ozCanCallWithDelay_call (ans := ans) (table := table) (ctx := ctx) (rt := s3)
    (a0 := "_ic_arg_0") (a1 := "_ic_arg_1") (a2 := "_ic_arg_2") (a3 := "_ic_arg_3")
    (t0 := "_ret___library_AuthorityUtils_canCallWithDelay_0") (t1 := "_ret___library_AuthorityUtils_canCallWithDelay_1")
    hm htab.hlCC htab.hpCC htab.hretCC htab.hbodyCC (laneOf_lt (rt.state.loadSlot amSlot) 0 20) hc hself hsel
    (by simp [s3, s2, s1, rMid, ozCheckMidFrame, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]; rfl)
    (by simp [s3, s2, s1, rMid, ozCheckMidFrame, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s3, s2, s1, rMid, ozCheckMidFrame, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s3, s2, s1, rMid, ozCheckMidFrame, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (rt' := rCC) (fun mem nm nmb => by simp [s3, s2, s1, rMid, rCC, stPost, resp, payload, auth, scCallQuery, ozCheckMidFrame, Runtime.recordExternalInteraction, Runtime.declareLocal, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?, List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩)
  exact ⟨mem', nm', nmb', stmtListEvalsA_cons_normal ha3 (stmtListEvalsA_cons_normal hv0 (stmtListEvalsA_cons_normal hv1 (stmtListEvalsA_cons_normal hcc (ozCheck_assign_imm_delay (htail mem' nm' nmb')))))⟩

theorem ozCheck_after_canCall {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let sel := bytesToWordBE ((cd.take 4).map normByte)
    let payload := canCallPayloadBytes c ctx.self sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    let imm := (ozCanCallOutcome resp.success resp.returnData).1
    let delay := (ozCanCallOutcome resp.success resp.returnData).2
    ∀ {tail : List Stmt} {res : MemoryMap → Nat → Nat → Result},
      (∀ mem nm nmb, StmtListEvalsA ans table ctx
        { state := stPost, locals := [ozCheckPostFrame amSlot auth c ctx.self sel imm delay, [], ozCheckFrame c cd],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }
        tail (res mem nm nmb)) →
      ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] }
        (Stmt.block [Stmt.skip, Stmt.skip, Stmt.block
          (Stmt.storageAlias "_ret__getAccessManagedStorage_0" "__solidcore_uninitialized_storage_return" ::
           Stmt.captureReturn ["_ret__getAccessManagedStorage_0"] (Stmt.internalCall ["_ret__getAccessManagedStorage_0"] nAM []) ::
           Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0" ::
           Stmt.varDecl Ty.address "_sol_hoist_0" none ::
           Stmt.block [Stmt.varDecl Ty.address "_ret_authority_0" none,
             Stmt.captureReturn ["_ret_authority_0"] (Stmt.internalCall ["_ret_authority_0"] nAuth []),
             Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")] ::
           Stmt.varDecl Ty.bool "immediate" none :: Stmt.varDecl Ty.uint256 "delay" none ::
           Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")) ::
           Stmt.varDecl Ty.address "_ic_arg_1" (some (Expr.var "caller")) ::
           Stmt.varDecl Ty.address "_ic_arg_2" (some Expr.self) ::
           Stmt.varDecl (Ty.fixedBytes 4) "_ic_arg_3"
             (some (Expr.castOp CastKind.fixedBytesFromBytes 4 (Expr.slice (Expr.var "data") (some (Expr.word 0)) (some (Expr.word 4))))) ::
           Stmt.varDecl Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0" none ::
           Stmt.varDecl Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1" none ::
           Stmt.captureReturn ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"]
             (Stmt.internalCall ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"]
               nCC [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3"]) ::
           Stmt.assign (LValue.var "immediate") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0") ::
           Stmt.assign (LValue.var "delay") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1") :: tail)])
        ((res mem' nm' nmb').mapRuntime (fun r => r.popScope.popScope)) := by
  intro auth sel payload resp stPost imm delay tail res htail
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_slice_and_call htab hm hc hself hcd htail
  exact ⟨mem', nm', nmb', ozCheck_prefix htab hslot hraw hself h⟩

private def ozCheckBranchTail (nAuth : String) : List Stmt :=
  [Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.var "immediate"))
    (Stmt.block [Stmt.ifElse
      (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay"))
        (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))
      (ozCheckDelayedBlock nAuth)
      (Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])]) Stmt.skip]

/-- Branch 2 of `_checkCanCall`: immediate authorization (`imm = 1`) returns normally
    with post-staticcall state `stPost`. -/
theorem ozCheckCanCall_immediate {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length)
    (himm : (ozCanCallOutcome
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).success
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).returnData).1 = 1) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let sel := bytesToWordBE ((cd.take 4).map normByte)
    let payload := canCallPayloadBytes c ctx.self sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] } (ozCheckCanCallBody nAM nAuth nCC)
      (.normal { state := stPost, locals := [ozCheckFrame c cd], memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                 returnData := byteArrayToBytes resp.returnData }) := by
  intro auth sel payload resp stPost
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_after_canCall htab hm hslot hraw hc hself hcd (tail := ozCheckBranchTail nAuth)
    (res := fun mem nm nmb => .normal
      { state := stPost,
        locals := [ozCheckPostFrame amSlot auth c ctx.self sel 1 (ozCanCallOutcome resp.success resp.returnData).2, [], ozCheckFrame c cd],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData })
    (fun mem nm nmb => by
      rw [himm]; refine stmtListEvalsA_cons_normal ?_ (stmtListEvalsA_nil _ _ _ _)
      refine stmtEvalsA_ifElse_false (v := Value.word 0) (w := 0) (exprEvals_to_A ans ?_) rfl (by decide) (stmtEvalsA_skip _ _ _ _)
      intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by simp [Expr.orderFuel] at hf; omega⟩
      simp [Expr.evalFuel, ozCheckPostFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
        Runtime.derefMemoryValue, UnaryOp.apply, wordTruthy, boolWord, SolidCore.Solidity.Shared.norm, wordModulus_eq,
        SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps, -List.map_take]; rfl)
  exact ⟨mem', nm', nmb', by simpa [ozCheckCanCallBody, ozCheckBranchTail, ozCheckDelayedBlock, Result.mapRuntime, Runtime.popScope] using h⟩

private theorem ozCheck_unauth_tail {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {stPost : State} {mem : MemoryMap} {nm nmb amSlot auth c sel : Nat} {cd rd : List Nat}
    {nAuth : String} {decl : ErrorDecl}
    (herr : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hfields : decl.fields = [Ty.address]) :
    let r0 : Runtime :=
      { state := stPost, locals := [ozCheckPostFrame amSlot auth c ctx.self sel 0 0, [], ozCheckFrame c cd],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rd }
    StmtListEvalsA ans table ctx r0 (ozCheckBranchTail nAuth)
      (.reverted r0 (RevertData.custom "AccessManagedUnauthorized" [Value.word c])) := by
  intro r0
  have hrev : StmtEvalsA ans table ctx r0.pushScope.pushScope (Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"])
      (.reverted r0.pushScope.pushScope (RevertData.custom "AccessManagedUnauthorized" [Value.word c])) :=
    stmtEvalsA_revert_custom (vs := [Value.word c]) (mvs := [Value.word c])
      (by simp [Expr.evalList, Expr.evalListFuel, Expr.listEvalFuel, Expr.evalFuel, r0, ozCheckPostFrame, ozCheckFrame,
        Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps]; rfl)
      (by simp [Runtime.materializeForValueUseList, Runtime.materializeForValueUse, Runtime.materializeForValueUseFuel, bind, Except.bind])
      herr (by rw [hfields]; simp [Ty.coerceTupleValues?, Ty.coerceValue?, bind, Option.bind])
  have helse := stmtEvalsA_block (stmtListEvalsA_cons_abrupt (ss := []) hrev (fun _ h => nomatch h))
  have hgt0 : ExprEvals ctx r0.pushScope (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay"))
      (Expr.castOp CastKind.uintCast 32 (Expr.word 0))) (Value.word 0) r0.pushScope := by
    intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 4 := ⟨f - 4, by simp [Expr.orderFuel] at hf; omega⟩
    simp [Expr.evalFuel, r0, ozCheckPostFrame, Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?,
      Frame.lookup?, Runtime.derefMemoryValue, BinaryOp.apply, BinaryOp.applyWord, BinaryOp.preservesFixedBytesWidth, uintCleanup?,
      uintCast?, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, Value.forceAbiLazy, Value.asStorageWord?,
      SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl
  have hif2 := stmtEvalsA_ifElse_false (table := table) (t := ozCheckDelayedBlock nAuth) (exprEvals_to_A ans hgt0) rfl (by decide) helse
  have hblk := stmtEvalsA_block (stmtListEvalsA_cons_abrupt (ss := []) hif2 (fun _ h => nomatch h))
  have hnot0 : ExprEvals ctx r0 (Expr.unary UnaryOp.logicalNot (Expr.var "immediate")) (Value.word 1) r0 := by
    intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 2 := ⟨f - 2, by simp [Expr.orderFuel] at hf; omega⟩
    simp [Expr.evalFuel, r0, ozCheckPostFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
      Runtime.derefMemoryValue, UnaryOp.apply, Value.forceAbiLazy, wordTruthy, boolWord, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]
  have hif1 := stmtEvalsA_ifElse_true (table := table) (e := Stmt.skip) (exprEvals_to_A ans hnot0) rfl (by decide) hblk
  exact stmtListEvalsA_cons_abrupt (ss := []) (by simpa [Result.mapRuntime, r0, Runtime.popScope, Runtime.pushScope] using hif1) (fun _ h => nomatch h)

/-- Branch 3 of `_checkCanCall`: unauthorized (`imm = 0`, `delay = 0`) reverts with
    custom error `AccessManagedUnauthorized(caller)`. -/
theorem ozCheckCanCall_unauth {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC) (hm : ctx.memoryAllocationLimit? = none)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hc : c < 2 ^ 160) (hself : ctx.self < 2 ^ 160) (hcd : 4 ≤ cd.length)
    {decl : ErrorDecl} (herr : ctx.errorDecl? "AccessManagedUnauthorized" = some decl) (hfields : decl.fields = [Ty.address])
    (himm : (ozCanCallOutcome
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).success
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).returnData).1 = 0)
    (hdel : (ozCanCallOutcome
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).success
      (ans (scCallQuery ctx rt .staticcall (normWord (laneOf (rt.state.loadSlot amSlot) 0 20))
        (canCallPayloadBytes c ctx.self (bytesToWordBE ((cd.take 4).map normByte))))).returnData).2 = 0) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let sel := bytesToWordBE ((cd.take 4).map normByte)
    let payload := canCallPayloadBytes c ctx.self sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    ∃ mem' nm' nmb', StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] } (ozCheckCanCallBody nAM nAuth nCC)
      (.reverted { state := stPost, locals := [ozCheckFrame c cd], memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                   returnData := byteArrayToBytes resp.returnData }
        (RevertData.custom "AccessManagedUnauthorized" [Value.word c])) := by
  intro auth sel payload resp stPost
  obtain ⟨mem', nm', nmb', h⟩ := ozCheck_after_canCall htab hm hslot hraw hc hself hcd (tail := ozCheckBranchTail nAuth)
    (res := fun mem nm nmb => .reverted
      { state := stPost, locals := [ozCheckPostFrame amSlot auth c ctx.self sel 0 0, [], ozCheckFrame c cd],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData }
      (RevertData.custom "AccessManagedUnauthorized" [Value.word c]))
    (fun mem nm nmb => by rw [himm, hdel]; exact ozCheck_unauth_tail herr hfields)
  exact ⟨mem', nm', nmb', by simpa [ozCheckCanCallBody, ozCheckBranchTail, ozCheckDelayedBlock, Result.mapRuntime, Runtime.popScope] using h⟩

end VeritySolidCore.Direct.Bytes
