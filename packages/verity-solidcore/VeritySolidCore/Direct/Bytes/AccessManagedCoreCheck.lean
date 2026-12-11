/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreCheck — Layer-3 SolidCore rules
  for OpenZeppelin 5 `authority()` call, `canCallWithDelay(...)` call, and
  `AccessManaged._checkCanCall(address, bytes)` (prefix + short/immediate/unauth).

  All theorems are parameterized by internal function names and ERC-7201 slot;
  zero contract-specific or protocol-specific identifiers appear.
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayCall

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- Calling `authority()` via `captureReturn [t] (internalCall [t] nAuth [])` assigns
    `Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)` to `t`. -/
theorem ozAuthority_call {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {nAuth nAM t : String} {fnAuth fnAM : InternalFunction} {amSlot : Nat}
    (hlAuth : table.lookup? nAuth = some fnAuth) (hpAuth : fnAuth.params = [])
    (hretAuth : fnAuth.returns = [{ name := "_ret0", ty := Ty.address, isStorageRef := false }])
    (hbodyAuth : fnAuth.body = ozAuthorityBody nAM)
    (hlAM : table.lookup? nAM = some fnAM) (hpAM : fnAM.params = [])
    (hretAM : fnAM.returns = [{ name := "$", ty := Ty.tuple [Ty.address, Ty.bool], isStorageRef := true }])
    (hbodyAM : fnAM.body = ozGetAMStorageBody amSlot)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (ha : rt.assignNamedValuesRef? [t] [Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)] = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn [t] (Stmt.internalCall [t] nAuth []))
      (.normal rt') := by
  have hargs : runAns ans (Expr.evalRefArgList ctx rt []) = .ok ([], rt) := rfl
  have hframe : fnAuth.initialFrame? [] = some ([] ++ fnAuth.returnDefaultBindings) := by
    simp [InternalFunction.initialFrame?, hpAuth, BindingDecl.bindArgsRef?]
  set rIn : Runtime := { rt with locals := [[] ++ fnAuth.returnDefaultBindings] }
  have hbo : StmtEvalsA ans table { ctx with checked := true } rIn fnAuth.body
      (.returned rIn [Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)]) := by
    rw [hbodyAuth]; exact ozAuthority_body hlAM hpAM hretAM hbodyAM hslot hraw
  have hlane : laneOf (rt.state.loadSlot amSlot) 0 20 < 2 ^ 160 := laneOf_lt _ 0 20
  have hfin := internalCallFinish_returned (ans := ans) (fn := fnAuth) (targets := [t])
    (saved := rt.locals) (r := rIn)
    (vs := [Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)])
    (cvs := [Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)]) (List.cons_ne_nil _ _)
    (by
      rw [hretAuth]; simp [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce,
        Ty.coerceValue?, Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel,
        bind, Except.bind])
    (internalCallAssign_ok (List.cons_ne_nil _ _) ha)
  refine stmtEvalsA_captureReturn_passthrough ?_ (fun _ _ h => nomatch h)
  exact stmtEvalsA_internalCall hargs hlAuth hframe hbo hfin

private theorem ozCanCallWithDelay_collect {fnCC : InternalFunction} {stPost : State}
    {auth c t sel imm delay nm' nmb' : Nat} {mem' : MemoryMap} {rd : List Nat}
    (hretCC : fnCC.returns =
      [{ name := "immediate", ty := Ty.bool, isStorageRef := false },
       { name := "delay", ty := Ty.uint256, isStorageRef := false }])
    (himm01 : imm = 0 ∨ imm = 1) :
    collectReturnBindingsRef fnCC.returns
      { state := stPost, locals := [ozCanCallFrame auth c t sel imm delay],
        memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd } =
      .ok [Value.word imm, Value.word delay] := by
  rw [hretCC]
  rcases himm01 with h0 | h1
  · simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, ozCanCallFrame,
      Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValueDeep,
      Runtime.derefMemoryValueWithFuel, Ty.coerceValue?, wordEq, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, h0, bind, Except.bind]
  · simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, ozCanCallFrame,
      Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValueDeep,
      Runtime.derefMemoryValueWithFuel, Ty.coerceValue?, wordEq, SolidCore.Solidity.Shared.norm,
      wordModulus_eq, h1, bind, Except.bind]

/-- Calling `AuthorityUtils.canCallWithDelay(a0, a1, a2, a3)` via `captureReturn [t0, t1]`. -/
theorem ozCanCallWithDelay_call {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {nCC a0 a1 a2 a3 t0 t1 : String} {fnCC : InternalFunction} {auth c t sel : Nat}
    (hm : ctx.memoryAllocationLimit? = none) (hlCC : table.lookup? nCC = some fnCC)
    (hpCC : fnCC.params =
      [{ name := "authority", ty := Ty.address, isStorageRef := false }, { name := "caller", ty := Ty.address, isStorageRef := false },
       { name := "target", ty := Ty.address, isStorageRef := false }, { name := "selector", ty := Ty.fixedBytes 4, isStorageRef := false }])
    (hretCC : fnCC.returns = [{ name := "immediate", ty := Ty.bool, isStorageRef := false }, { name := "delay", ty := Ty.uint256, isStorageRef := false }])
    (hbodyCC : fnCC.body = ozCanCallWithDelayBody)
    (hauth : auth < 2 ^ 160) (hc : c < 2 ^ 160) (ht : t < 2 ^ 160) (hsel : sel < 2 ^ 32)
    (ha0 : rt.lookupLocal? a0 = some (Value.word auth)) (ha1 : rt.lookupLocal? a1 = some (Value.word c))
    (ha2 : rt.lookupLocal? a2 = some (Value.word t)) (ha3 : rt.lookupLocal? a3 = some (Value.fixedBytes 4 sel)) :
    let payload := canCallPayloadBytes c t sel
    let resp := ans (scCallQuery ctx rt .staticcall (normWord auth) payload)
    let stPost := ({ rt with state := adoptWorld resp.postWorld ctx rt.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp .staticcall (normWord auth) payload 0 none))).state
    let imm := (ozCanCallOutcome resp.success resp.returnData).1
    let delay := (ozCanCallOutcome resp.success resp.returnData).2
    ∀ {rt' : Runtime},
      (∀ mem nm nmb,
        (({ state := stPost, locals := rt.locals, memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := byteArrayToBytes resp.returnData } : Runtime).assignNamedValuesRef?
          [t0, t1] [Value.word imm, Value.word delay] = some { rt' with memory := mem, nextMemory := nm, nextMemoryByte := nmb })) →
      ∃ mem' nm' nmb', StmtEvalsA ans table ctx rt
        (Stmt.captureReturn [t0, t1] (Stmt.internalCall [t0, t1] nCC [Expr.var a0, Expr.var a1, Expr.var a2, Expr.var a3]))
        (.normal { rt' with memory := mem', nextMemory := nm', nextMemoryByte := nmb' }) := by
  intro payload resp stPost imm delay rt' hassign
  have hargs : runAns ans (Expr.evalRefArgList ctx rt [Expr.var a0, Expr.var a1, Expr.var a2, Expr.var a3]) =
      .ok ([Value.word auth, Value.word c, Value.word t, Value.fixedBytes 4 sel], rt) := by
    simp [Expr.evalRefArgList, Expr.evalRefArgListFuel, Expr.evalRefArg, Expr.eval, Expr.evalFuel, Expr.listEvalFuel,
      Expr.orderFuel, Runtime.lookupStorageBase?, Runtime.lookupMemoryRef?, ha0, ha1, ha2, ha3, Runtime.derefMemoryValue,
      SolI.ofExcept, liftM, monadLift, MonadLift.monadLift, solidcore_simps]; rfl
  have hframe : fnCC.initialFrame? [Value.word auth, Value.word c, Value.word t, Value.fixedBytes 4 sel] = some (ozCanCallFrame auth c t sel 0 0) := by
    simp [InternalFunction.initialFrame?, hpCC, hretCC, BindingDecl.bindArgsRef?, BindingDecl.bindArgRef?, BindingDecl.bindArg?,
      Ty.coerceValue?, InternalFunction.returnDefaultBindings, BindingDecl.defaultBinding, Ty.defaultValue, ozCanCallFrame, bind, Option.bind]
    exact norm_of_lt (Nat.lt_trans hsel (by decide))
  obtain ⟨mem', nm', nmb', hbo⟩ := ozCanCallWithDelay_body (ans := ans) (table := table)
    (ctx := { ctx with checked := true }) (rt := rt) (auth := auth) (c := c) (t := t) (sel := sel) (by simpa using hm) hc ht hsel
  have himm01 : imm = 0 ∨ imm = 1 := by simp only [imm, ozCanCallOutcome, ozCanCallImmWord]; split <;> [split <;> simp; simp]
  refine ⟨mem', nm', nmb', stmtEvalsA_captureReturn_passthrough ?_ (fun _ _ h => nomatch h)⟩
  exact stmtEvalsA_internalCall hargs hlCC hframe (by rw [hbodyCC]; exact hbo)
    (internalCallFinish_normal (ozCanCallWithDelay_collect hretCC himm01) (internalCallAssign_ok (List.cons_ne_nil _ _) (hassign mem' nm' nmb')))

end VeritySolidCore.Direct.Bytes
