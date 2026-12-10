/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayCall — Complete body & call
  rules for OpenZeppelin 5 `AuthorityUtils.canCallWithDelay`.

  Proves:
  - `ozCanCallOutcome`: pure `(immediate, delay)` pair for `(success, returnData)`.
  - `ozCanCallWithDelay_body`: full `StmtEvalsA` rule for `ozCanCallWithDelayBody`.
  - `ozCanCallWithDelay_call`: full caller-side `captureReturn` + `internalCall`
    rule returning `(immediate, delay)` and the exact post-staticcall `State`.
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelay

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- Pure `(immediate, delay)` result of `AuthorityUtils.canCallWithDelay`. -/
def ozCanCallOutcome (success : Bool) (returnData : ByteArray) : Nat × Nat :=
  if success then
    let w0 := bytesToWordBE (((scPad returnData.toList 64).drop 0).take 32)
    let w1 := bytesToWordBE (((scPad returnData.toList 64).drop 32).take 32)
    (ozCanCallImmWord w0, ozCanCallDelayWord w1)
  else
    (0, 0)

/-- `bytesToWordBE bs` is always `< 2 ^ 256`. -/
theorem bytesToWordBE_lt_256 (bs : List Nat) : bytesToWordBE bs < 2 ^ 256 := by
  unfold bytesToWordBE; exact VeritySolidCore.Core.norm_lt _

/-- `canCallPayloadBytes c t sel` is already normalized under `normByte`. -/
theorem map_normByte_canCallPayloadBytes (c t sel : Nat) :
    (canCallPayloadBytes c t sel).map normByte = canCallPayloadBytes c t sel := by
  simp only [canCallPayloadBytes, w32, List.map_append, map_normByte_wordToBytesBE,
    List.map_replicate]
  rfl

/-- Helper: `immediate = (w0 != 0)` assignment inside `canCallWithDelay`. -/
private theorem ozCanCall_imm_assign {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {w0 : Nat} (hw0 : w0 < 2 ^ 256)
    (hlw0 : rt.lookupLocal? "__solidcore_yul_w0" = some (Value.word w0))
    (hnm : rt.lookupMemoryRef? "immediate" = none)
    (hnsb : rt.lookupStorageBase? "immediate" = none)
    (hli : (rt.lookupLocal? "immediate").isSome = true)
    (ha : rt.assignLocal? "immediate" (Value.word (ozCanCallImmWord w0)) = some rt') :
    StmtEvalsA ans table ctx rt
      (Stmt.assign (LValue.var "immediate")
        (Expr.binary BinaryOp.ne
          (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w0"))
          (Expr.word 0))) (.normal rt') := by
  refine stmtEvalsA_assign_var hnm hnsb hli rfl ?_ ha
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 4 := ⟨fuel - 4, by simp [Expr.orderFuel] at hfuel; omega⟩
  have hlt256 : ¬ (115792089237316195423570985008687907853269984665640564039457584007913129639936 ≤ w0) :=
    Nat.not_le.mpr hw0
  have hw0' : w0 %
      115792089237316195423570985008687907853269984665640564039457584007913129639936 = w0 :=
    Nat.mod_eq_of_lt hw0
  by_cases h : w0 = 0
  · subst h
    simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlw0, Runtime.derefMemoryValue,
      BinaryOp.apply, BinaryOp.preservesFixedBytesWidth, uintCleanup?, uintCast?,
      normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, wordEq, boolWord,
      ozCanCallImmWord, Value.forceAbiLazy, Value.asStorageWord?,
      SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]
  · simp [Expr.evalFuel, Runtime.lookupStorageBase?, hlw0, Runtime.derefMemoryValue,
      BinaryOp.apply, BinaryOp.preservesFixedBytesWidth, uintCleanup?, uintCast?,
      normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq, wordEq, boolWord,
      ozCanCallImmWord, hlt256, hw0', h, Value.forceAbiLazy, Value.asStorageWord?,
      SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]

private def ozCanCallThenBody : Stmt :=
  Stmt.block
    [Stmt.varDecl Ty.uint256 "__solidcore_yul_w0" none,
     Stmt.varDecl Ty.uint256 "__solidcore_yul_w1" none,
     Stmt.assignTuple
       [some (LValue.var "__solidcore_yul_w0"), some (LValue.var "__solidcore_yul_w1")]
       (Expr.abiDecode [Ty.uint256, Ty.uint256] [AbiCleanup.uint 256, AbiCleanup.uint 256]
         (Expr.encode EncodeKind.packed none [0, 0] [Ty.bytesCalldata, Ty.bytesCalldata]
           [Expr.var "__solidcore_yul_ret", Expr.newBytes (Expr.word 64)])),
     Stmt.assign (LValue.var "immediate")
       (Expr.binary BinaryOp.ne
         (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w0")) (Expr.word 0)),
     Stmt.ifElse
       (Expr.binary BinaryOp.eq
         (Expr.castOp CastKind.uintCleanup 256
           (Expr.binary BinaryOp.shr (Expr.var "__solidcore_yul_w1") (Expr.word 32)))
         (Expr.word 0))
       (Stmt.assign (LValue.var "delay")
         (Expr.castOp CastKind.uintCast 32
           (Expr.castOp CastKind.uintCleanup 256 (Expr.var "__solidcore_yul_w1"))))
       (Stmt.assign (LValue.var "delay") (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))]

private theorem assignLocal_cons_w {rt r' : Runtime} {w0 w1 : Nat} {name : String} {v : Value}
    (hne1 : name ≠ "__solidcore_yul_w1") (hne0 : name ≠ "__solidcore_yul_w0")
    (hnm : rt.lookupMemoryRef? name = none) (ha : rt.assignLocal? name v = some r') :
    ({ rt with locals := [("__solidcore_yul_w1", Value.word w1),
        ("__solidcore_yul_w0", Value.word w0)] :: rt.locals }.assignLocal? name v) =
      some { r' with locals := [("__solidcore_yul_w1", Value.word w1),
        ("__solidcore_yul_w0", Value.word w0)] :: r'.locals } := by
  have h1 : ("__solidcore_yul_w1" = name) = False := eq_false (Ne.symm hne1)
  have h0 : ("__solidcore_yul_w0" = name) = False := eq_false (Ne.symm hne0)
  simp [Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
    LocalEnv.assign?, Frame.assign?, h1, h0] at ha ⊢
  cases hlu : rt.locals.lookup? name with
  | none => simp [hlu] at ha
  | some oldV =>
    cases hco : oldV.coerceLike? v with
    | none =>
      cases oldV with
      | memoryRef id => simp [Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hlu] at hnm
      | _ => simp [hlu, hco] at ha
    | some cv =>
      cases oldV with
      | memoryRef id => simp [Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hlu] at hnm
      | _ =>
        simp [hlu, hco] at ha
        cases hloc : rt.locals.assign? name cv with
        | none => simp [hloc] at ha
        | some ls => simp [hloc] at ha; subst ha; simp [hco, hloc]

/-- Helper: stepping the `then`-branch of `if (__solidcore_yul_ok)` in `canCallWithDelay`. -/
private theorem ozCanCall_then_block {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt r1 r2 : Runtime} {ret : ByteArray} {idRet : Nat} (hm : ctx.memoryAllocationLimit? = none)
    (hret : rt.lookupLocal? "__solidcore_yul_ret" = some (Value.memoryRef idRet))
    (hmem : rt.loadMemory? idRet = some (Value.bytes (byteArrayToBytes ret)))
    (hnmI : rt.lookupMemoryRef? "immediate" = none) (hnsbI : rt.lookupStorageBase? "immediate" = none)
    (hli : (rt.lookupLocal? "immediate").isSome = true)
    (haI : rt.assignLocal? "immediate" (Value.word (ozCanCallImmWord (bytesToWordBE (((scPad ret.toList 64).drop 0).take 32)))) = some r1)
    (hnmD : r1.lookupMemoryRef? "delay" = none) (hnsbD : r1.lookupStorageBase? "delay" = none)
    (hld : (r1.lookupLocal? "delay").isSome = true)
    (haD : r1.assignLocal? "delay" (Value.word (ozCanCallDelayWord (bytesToWordBE (((scPad ret.toList 64).drop 32).take 32)))) = some r2) :
    StmtEvalsA ans table ctx rt ozCanCallThenBody (.normal r2) := by
  set w0 := bytesToWordBE (((scPad ret.toList 64).drop 0).take 32); set w1 := bytesToWordBE (((scPad ret.toList 64).drop 32).take 32)
  set s0 := (rt.pushScope.declareLocal "__solidcore_yul_w0" (Value.word 0)).declareLocal "__solidcore_yul_w1" (Value.word 0)
  have hdec := eval_ozCanCall_decode (ctx := ctx) (rt := s0) hm
    (Or.inr ⟨idRet, by simp [s0, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]; exact hret, hmem⟩)
  obtain ⟨hdec0, hdec1⟩ := decode_words_eq_scPad ret; rw [hdec0, hdec1] at hdec
  set s1 : Runtime := { rt with locals := [("__solidcore_yul_w1", Value.word w1), ("__solidcore_yul_w0", Value.word w0)] :: rt.locals }
  have hat := stmtEvalsA_assignTuple (table := table) (targets := [some (LValue.var "__solidcore_yul_w0"), some (LValue.var "__solidcore_yul_w1")])
    (rt₂ := s1) (he := exprEvals_to_A ans hdec) (fun _ h => by cases h) (by
      simp [s0, s1, LValues.writeTupleWithRuntime, LValues.resolveTupleWithRuntime, LValues.writeResolvedRightToLeft, LValue.resolveWithRuntime,
        LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel, ResolvedLValue.freezeIndexedStoragePath, ResolvedLValue.asStoragePath?,
        ResolvedLValue.write, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupStorageBase?, Runtime.lookupLocal?, Runtime.assignLocal?,
        Value.coerceLike?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl)
  set s2 : Runtime := { r1 with locals := [("__solidcore_yul_w1", Value.word w1), ("__solidcore_yul_w0", Value.word w0)] :: r1.locals }
  have himm := ozCanCall_imm_assign (ans := ans) (table := table) (ctx := ctx) (rt := s1) (rt' := s2) (w0 := w0) (bytesToWordBE_lt_256 _)
    (by simp [s1, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s1, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnmI ⊢; exact hnmI)
    (by simp [s1, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnsbI ⊢; exact hnsbI)
    (by simp [s1, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hli ⊢; exact hli) (assignLocal_cons_w (by decide) (by decide) hnmI haI)
  set s3 : Runtime := { r2 with locals := [("__solidcore_yul_w1", Value.word w1), ("__solidcore_yul_w0", Value.word w0)] :: r2.locals }
  have hdel := ozCanCall_delay_branch (ans := ans) (table := table) (ctx := ctx) (rt := s2) (rt' := s3) (w1 := w1) (bytesToWordBE_lt_256 _)
    (by simp [s2, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s2, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnmD ⊢; exact hnmD)
    (by simp [s2, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnsbD ⊢; exact hnsbD)
    (by simp [s2, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hld ⊢; exact hld) (assignLocal_cons_w (by decide) (by decide) hnmD haD)
  have hv0 : StmtEvalsA ans table ctx rt.pushScope (Stmt.varDecl Ty.uint256 "__solidcore_yul_w0" none) (.normal (rt.pushScope.declareLocal "__solidcore_yul_w0" (Value.word 0))) := by
    simpa [Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rt.pushScope Ty.uint256 "__solidcore_yul_w0"
  have hv1 : StmtEvalsA ans table ctx (rt.pushScope.declareLocal "__solidcore_yul_w0" (Value.word 0)) (Stmt.varDecl Ty.uint256 "__solidcore_yul_w1" none) (.normal s0) := by
    simpa [Ty.defaultValue, s0] using stmtEvalsA_varDecl_none ans table ctx (rt.pushScope.declareLocal "__solidcore_yul_w0" (Value.word 0)) Ty.uint256 "__solidcore_yul_w1"
  simpa [ozCanCallThenBody, Result.mapRuntime, s3, Runtime.popScope] using
    stmtEvalsA_block (stmtListEvalsA_cons_normal hv0 (stmtListEvalsA_cons_normal hv1 (stmtListEvalsA_cons_normal hat (stmtListEvalsA_cons_normal himm (stmtListEvalsA_cons_normal hdel (stmtListEvalsA_nil _ _ _ _))))))

/-- Initial local frame for `AuthorityUtils.canCallWithDelay(auth, c, t, sel)`. -/
def ozCanCallFrame (auth c t sel imm delay : Nat) : List (String × Value) :=
  [("authority", Value.word auth), ("caller", Value.word c), ("target", Value.word t),
   ("selector", Value.fixedBytes 4 sel), ("immediate", Value.word imm), ("delay", Value.word delay)]

private def ozCanCallDataRt (rt : Runtime) (auth c t sel : Nat) : Runtime :=
  { (rt.allocMemory (Value.bytes (canCallPayloadBytes c t sel))).1 with
    locals := [[("data", Value.memoryRef rt.nextMemory)], [], ozCanCallFrame auth c t sel 0 0] }

private def ozCanCallPostRt (ans : Answerer) (ctx : Context) (rt : Runtime) (auth c t sel : Nat) : Runtime :=
  let payload := canCallPayloadBytes c t sel
  let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
  let rData := ozCanCallDataRt rt auth c t sel
  let rB := (rData.allocMemory (Value.bytes [])).1
  let rC := (rB.allocMemory (Value.bytes (byteArrayToBytes resp.returnData))).1
  let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
    (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
  { rC with
    state := stPost,
    locals := [[("__solidcore_low_level_return",
                  Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)]),
                ("__solidcore_yul_ret", Value.memoryRef (rt.nextMemory + 1 + 1)),
                ("__solidcore_yul_ok", Value.word (boolWord resp.success))],
               [("data", Value.memoryRef rt.nextMemory)], [], ozCanCallFrame auth c t sel 0 0],
    returnData := byteArrayToBytes resp.returnData }

private theorem ozCanCall_staticcall_decl {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {auth c t sel : Nat} :
    let payload := canCallPayloadBytes c t sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let rData := ozCanCallDataRt rt auth c t sel
    let s1 := rData.pushScope.declareLocal "__solidcore_yul_ok" (Value.word 0)
    let s2 := (s1.allocMemory (Value.bytes [])).1.declareLocal "__solidcore_yul_ret" (Value.memoryRef (rt.nextMemory + 1))
    let s3 := ({ s2 with state := adoptWorld resp.postWorld ctx s2.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).declareLocal
      "__solidcore_low_level_return"
      (Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)])
    StmtEvalsA ans table ctx s2
      (Stmt.varDecl (Ty.tuple [Ty.bool, Ty.bytesCalldata]) "__solidcore_low_level_return"
        (some (Expr.lowLevelCall SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall
          (Expr.var "authority") (Expr.var "data") (Expr.word 0) none false))) (.normal s3) := by
  intro payload resp rData s1 s2 s3
  have hmem0 : s2.loadMemory? rt.nextMemory = some (Value.bytes payload) := by
    have h0 := loadMemory?_allocMemory_same rt (Value.bytes payload)
    have hne : rt.nextMemory ≠ s1.nextMemory := by
      simp [s1, rData, ozCanCallDataRt, Runtime.declareLocal, Runtime.pushScope, nextMemory_allocMemory]
    rw [show s2.loadMemory? rt.nextMemory = (s1.allocMemory (Value.bytes [])).1.loadMemory? rt.nextMemory from
      loadMemory?_declareLocal _ _ _ _, loadMemory?_allocMemory_other s1 _ hne]; exact h0
  have hll := exprEvalsA_lowLevel_staticcall ans ctx s2 (tE := Expr.var "authority") (cE := Expr.var "data")
    (a := auth) (cv := Value.bytes payload) (cd := payload)
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        have hlk : s2.lookupLocal? "authority" = some (Value.word auth) := by
          simp [s2, s1, rData, ozCanCallDataRt, ozCanCallFrame, Runtime.declareLocal, Runtime.pushScope,
            locals_allocMemory, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
        have hnsb : s2.lookupStorageBase? "authority" = none := by simp [Runtime.lookupStorageBase?, hlk]
        simp only [Expr.evalFuel, hnsb, hlk, derefMemoryValue_word, solidcore_simps])
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        have hlk : s2.lookupLocal? "data" = some (Value.memoryRef rt.nextMemory) := by
          simp [s2, s1, rData, ozCanCallDataRt, Runtime.declareLocal, Runtime.pushScope, locals_allocMemory,
            Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
        have hnsb : s2.lookupStorageBase? "data" = none := by simp [Runtime.lookupStorageBase?, hlk]
        simp only [Expr.evalFuel, hnsb, hlk, derefMemoryValue_memoryRef s2 hmem0, solidcore_simps])
    (by simp [Value.asBytes?, payload, map_normByte_canCallPayloadBytes])
  exact stmtEvalsA_varDecl_some (table := table) (ty := Ty.tuple [Ty.bool, Ty.bytesCalldata])
    (name := "__solidcore_low_level_return")
    (coerced := Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)]) hll
    (by change (Ty.tuple [Ty.bool, Ty.bytesCalldata]).coerceValue?
          (Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)]) = _
        cases hs : resp.success <;> simp [Ty.coerceValue?, Ty.coerceTupleValues?, boolWord, wordEq,
          SolidCore.Solidity.Shared.norm, wordModulus_eq, bind, Option.bind])

/-- Helper: stepping the `staticcall` + tuple unpack inside `ozCanCallWithDelayBody`,
    followed by continuation `rest`. -/
private theorem ozCanCall_call_and_unpack {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {auth c t sel : Nat} {rest : List Stmt} {res : Result} :
    StmtListEvalsA ans table ctx (ozCanCallPostRt ans ctx rt auth c t sel) rest res →
    StmtListEvalsA ans table ctx (ozCanCallDataRt rt auth c t sel).pushScope
      (Stmt.varDecl Ty.bool "__solidcore_yul_ok" none :: Stmt.memoryVarDecl Ty.bytesCalldata "__solidcore_yul_ret" none ::
       Stmt.varDecl (Ty.tuple [Ty.bool, Ty.bytesCalldata]) "__solidcore_low_level_return"
         (some (Expr.lowLevelCall SolidCore.Solidity.Shared.Call.ExternalCallKind.staticcall (Expr.var "authority") (Expr.var "data") (Expr.word 0) none false)) ::
       Stmt.assignTuple [some (LValue.var "__solidcore_yul_ok"), some (LValue.var "__solidcore_yul_ret")] (Expr.var "__solidcore_low_level_return") :: rest)
      res := by
  intro hrest
  set payload := canCallPayloadBytes c t sel; set resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
  set rData := ozCanCallDataRt rt auth c t sel; set s1 := rData.pushScope.declareLocal "__solidcore_yul_ok" (Value.word 0)
  have hs2 : s1.declareMemoryLocal Ty.bytesCalldata "__solidcore_yul_ret" (Value.bytes []) =
      some ((s1.allocMemory (Value.bytes [])).1.declareLocal "__solidcore_yul_ret" (Value.memoryRef (rt.nextMemory + 1))) := by
    simpa [s1, rData, ozCanCallDataRt, Runtime.declareLocal, Runtime.pushScope, nextMemory_allocMemory] using declareMemoryLocal_bytes s1 "__solidcore_yul_ret" []
  set s2 := (s1.allocMemory (Value.bytes [])).1.declareLocal "__solidcore_yul_ret" (Value.memoryRef (rt.nextMemory + 1))
  set s3 := ({ s2 with state := adoptWorld resp.postWorld ctx s2.state }.recordExternalInteraction
    (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).declareLocal
    "__solidcore_low_level_return" (Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)])
  have hat := stmtEvalsA_assignTuple (table := table) (ctx := ctx) (rt := s3) (rt₁ := s3) (rt₂ := ozCanCallPostRt ans ctx rt auth c t sel)
    (targets := [some (LValue.var "__solidcore_yul_ok"), some (LValue.var "__solidcore_yul_ret")]) (e := Expr.var "__solidcore_low_level_return")
    (vs := [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)])
    (he := exprEvals_to_A ans (by
      intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
      have hlk : s3.lookupLocal? "__solidcore_low_level_return" = some (Value.tuple [Value.word (boolWord resp.success), Value.bytes (byteArrayToBytes resp.returnData)]) := by
        simp [s3, s2, s1, rData, Runtime.recordExternalInteraction, Runtime.declareLocal, Runtime.pushScope, locals_allocMemory, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
      have hnsb : s3.lookupStorageBase? "__solidcore_low_level_return" = none := by simp [Runtime.lookupStorageBase?, hlk]
      rw [Expr.evalFuel]; simp only [hnsb, hlk, Runtime.derefMemoryValue, solidcore_simps]))
    (fun _ h => by cases h) (by
      simp [s3, s2, s1, ozCanCallPostRt, rData, ozCanCallDataRt, LValues.writeTupleWithRuntime, LValues.resolveTupleWithRuntime,
        LValues.writeResolvedRightToLeft, LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
        ResolvedLValue.freezeIndexedStoragePath, ResolvedLValue.asStoragePath?, ResolvedLValue.write, Runtime.recordExternalInteraction,
        Runtime.declareLocal, Runtime.pushScope, Runtime.allocMemory, Runtime.memoryStoredValue, Runtime.lookupStorageBase?, Runtime.lookupLocal?,
        Runtime.assignLocal?, Runtime.assignLocalRaw?, Value.isMemoryObject, Value.coerceLike?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?,
        LocalEnv.assign?, Frame.assign?, SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl)
  have hvOk : StmtEvalsA ans table ctx rData.pushScope (Stmt.varDecl Ty.bool "__solidcore_yul_ok" none) (.normal s1) := by
    simpa [s1, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx rData.pushScope Ty.bool "__solidcore_yul_ok"
  have hvRet : StmtEvalsA ans table ctx s1 (Stmt.memoryVarDecl Ty.bytesCalldata "__solidcore_yul_ret" none) (.normal s2) :=
    stmtEvalsA_memoryVarDecl_none (by simpa [Ty.defaultValue] using hs2)
  exact stmtListEvalsA_cons_normal hvOk (stmtListEvalsA_cons_normal hvRet (stmtListEvalsA_cons_normal ozCanCall_staticcall_decl (stmtListEvalsA_cons_normal hat hrest)))

/-- `Stmt.memoryVarDecl ty name (some e)` when `memoryRefOrValue` returns `(none, some v, rt₁)`. -/
theorem stmtEvalsA_memoryVarDecl_val {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt' : Runtime} {ty : Ty} {name : String} {e : Expr} {v : Value}
    (hmr : runAns ans (Expr.memoryRefOrValue ctx rt e) = .ok (none, some v, rt₁))
    (hdecl : rt₁.declareMemoryLocal ty name v = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.memoryVarDecl ty name (some e)) (.normal rt') := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.memoryRefOrValue ctx rt e).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ hmr]
  simp only [hdecl]; rfl

private theorem ozCanCall_if_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {auth c t sel : Nat} (hm : ctx.memoryAllocationLimit? = none) :
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) (canCallPayloadBytes c t sel))
    let rPost := ozCanCallPostRt ans ctx rt auth c t sel
    StmtEvalsA ans table ctx rPost (Stmt.ifElse (Expr.var "__solidcore_yul_ok") ozCanCallThenBody Stmt.skip)
      (.normal { rPost with locals := [rPost.locals.head!, [("data", Value.memoryRef rt.nextMemory)], [],
        ozCanCallFrame auth c t sel (ozCanCallOutcome resp.success resp.returnData).1
          (ozCanCallOutcome resp.success resp.returnData).2] }) := by
  intro resp rPost
  have hok : ExprEvals ctx rPost (Expr.var "__solidcore_yul_ok") (Value.word (boolWord resp.success)) rPost := by
    intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by simp [Expr.orderFuel] at hf; omega⟩
    have hlk : rPost.lookupLocal? "__solidcore_yul_ok" = some (Value.word (boolWord resp.success)) := by
      simp [rPost, ozCanCallPostRt, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]; rfl
    have hnsb : rPost.lookupStorageBase? "__solidcore_yul_ok" = none := by simp [Runtime.lookupStorageBase?, hlk]
    rw [Expr.evalFuel]; simp only [hnsb, hlk, derefMemoryValue_word, solidcore_simps]
  cases hs : resp.success
  · have hok0 : ExprEvals ctx rPost (Expr.var "__solidcore_yul_ok") (Value.word 0) rPost := by
      simpa [hs, boolWord] using hok
    simpa [ozCanCallOutcome, hs, rPost, ozCanCallPostRt] using
      stmtEvalsA_ifElse_false (table := table) (exprEvals_to_A ans hok0) rfl
        (by decide) (stmtEvalsA_skip ans table ctx rPost)
  · have hok1 : ExprEvals ctx rPost (Expr.var "__solidcore_yul_ok") (Value.word 1) rPost := by
      simpa [hs, boolWord] using hok
    have hmem2 : rPost.loadMemory? (rt.nextMemory + 1 + 1) = some (Value.bytes (byteArrayToBytes resp.returnData)) := by
      simpa [rPost, ozCanCallPostRt, ozCanCallDataRt, Runtime.loadMemory?, nextMemory_allocMemory] using
        loadMemory?_allocMemory_same ((ozCanCallDataRt rt auth c t sel).allocMemory (Value.bytes [])).1
          (Value.bytes (byteArrayToBytes resp.returnData))
    set rPost1 : Runtime := { rPost with locals := [rPost.locals.head!, [("data", Value.memoryRef rt.nextMemory)], [],
      ozCanCallFrame auth c t sel (ozCanCallImmWord (bytesToWordBE (((scPad resp.returnData.toList 64).drop 0).take 32))) 0] }
    set rPost2 : Runtime := { rPost with locals := [rPost.locals.head!, [("data", Value.memoryRef rt.nextMemory)], [],
      ozCanCallFrame auth c t sel (ozCanCallImmWord (bytesToWordBE (((scPad resp.returnData.toList 64).drop 0).take 32)))
        (ozCanCallDelayWord (bytesToWordBE (((scPad resp.returnData.toList 64).drop 32).take 32)))] }
    have hthen := ozCanCall_then_block (ans := ans) (table := table) (ctx := ctx) (rt := rPost) (r1 := rPost1)
      (r2 := rPost2) (ret := resp.returnData) (idRet := rt.nextMemory + 1 + 1) hm
      (by simp [rPost, ozCanCallPostRt, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]) hmem2
      (by simp [rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost, rPost1, ozCanCallPostRt, ozCanCallFrame, Runtime.assignLocal?, Runtime.lookupLocal?,
        Value.coerceLike?, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
      (by simp [rPost1, rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost1, rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost1, rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [rPost1, rPost2, rPost, ozCanCallPostRt, ozCanCallFrame, Runtime.assignLocal?, Runtime.lookupLocal?,
        Value.coerceLike?, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
    simpa [ozCanCallOutcome, hs, rPost2, rPost, ozCanCallPostRt] using
      stmtEvalsA_ifElse_true (table := table) (exprEvals_to_A ans hok1) rfl (by decide) hthen

/-- Full body rule for OpenZeppelin 5 `AuthorityUtils.canCallWithDelay`. -/
theorem ozCanCallWithDelay_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {auth c t sel : Nat}
    (hm : ctx.memoryAllocationLimit? = none)
    (hc : c < 2 ^ 160) (ht : t < 2 ^ 160) (hsel : sel < 2 ^ 32) :
    let payload := canCallPayloadBytes c t sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    let rIn : Runtime := { rt with locals := [ozCanCallFrame auth c t sel 0 0] }
    ∃ mem' nm' nmb',
      StmtEvalsA ans table ctx rIn ozCanCallWithDelayBody
        (.normal { state := stPost,
                   locals := [ozCanCallFrame auth c t sel
                     (ozCanCallOutcome resp.success resp.returnData).1
                     (ozCanCallOutcome resp.success resp.returnData).2],
                   memory := mem', nextMemory := nm', nextMemoryByte := nmb',
                   returnData := byteArrayToBytes resp.returnData }) := by
  intro payload resp stPost rIn
  have henc := eval_ozCanCall_encode (ctx := ctx) (rt := rIn.pushScope.pushScope) hc ht hsel
    (by simp [rIn, ozCanCallFrame, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [rIn, ozCanCallFrame, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [rIn, ozCanCallFrame, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
  have hdeclData := stmtEvalsA_memoryVarDecl_val (ans := ans) (table := table) (ctx := ctx)
    (rt := rIn.pushScope.pushScope) (rt₁ := rIn.pushScope.pushScope) (rt' := ozCanCallDataRt rt auth c t sel)
    (ty := Ty.bytesCalldata) (name := "data") (v := Value.bytes payload)
    (e := Expr.encode EncodeKind.withSelector (some (Expr.word 3070268947)) []
      [Ty.address, Ty.address, Ty.fixedBytes 4] [Expr.var "caller", Expr.var "target", Expr.var "selector"])
    (by have h1 := henc _ (Nat.le_refl _); simp only [Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel, h1, solidcore_simps]; rfl)
    (by simpa [ozCanCallDataRt, rIn, Runtime.declareLocal, LocalEnv.declare, Runtime.pushScope,
      Runtime.allocMemory] using declareMemoryLocal_bytes rIn.pushScope.pushScope "data" payload)
  have hinner := stmtEvalsA_block (ozCanCall_call_and_unpack (ans := ans) (table := table)
    (ctx := ctx) (rt := rt) (auth := auth) (c := c) (t := t) (sel := sel)
    (stmtListEvalsA_cons_normal (ozCanCall_if_ok hm) (stmtListEvalsA_nil _ _ _ _)))
  have hmid := stmtEvalsA_block (stmtListEvalsA_cons_normal hdeclData (stmtListEvalsA_cons_normal hinner (stmtListEvalsA_nil _ _ _ _)))
  have hout := stmtEvalsA_block (stmtList_six_skips ans table ctx rIn.pushScope _ _ hmid)
  set rPost := ozCanCallPostRt ans ctx rt auth c t sel
  exact ⟨rPost.memory, rPost.nextMemory, rPost.nextMemoryByte,
    by simpa [ozCanCallWithDelayBody, ozCanCallThenBody, Result.mapRuntime, Runtime.popScope, rPost, ozCanCallPostRt] using hout⟩

end VeritySolidCore.Direct.Bytes
