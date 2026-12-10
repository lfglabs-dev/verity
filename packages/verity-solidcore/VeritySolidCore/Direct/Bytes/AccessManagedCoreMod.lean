/-
  VeritySolidCore.Direct.Bytes.AccessManagedCoreMod — Layer-3 SolidCore rules
  for OpenZeppelin 5 `AccessManaged._checkCanCall(address, bytes)`:
  - `OzAMTable`: table lookup bundle for the 3 OpenZeppelin callees.
  - `ozCheckCanCallBody`: canonical SolidCore AST of `_checkCanCall`.
  - Prefix + Short (`< 4`), Immediate, and Unauthorized branches.
-/

import VeritySolidCore.Direct.Bytes.AccessManagedCoreCheck

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core

/-- Table-lookup witness bundle for OpenZeppelin 5 `AccessManaged` internal callees. -/
structure OzAMTable (table : FunctionTable) (amSlot : Nat)
    (nAM nAuth nCC : String) where
  fnAM : InternalFunction
  fnAuth : InternalFunction
  fnCC : InternalFunction
  hlAM : table.lookup? nAM = some fnAM
  hpAM : fnAM.params = []
  hretAM : fnAM.returns = [{ name := "$", ty := Ty.tuple [Ty.address, Ty.bool], isStorageRef := true }]
  hbodyAM : fnAM.body = ozGetAMStorageBody amSlot
  hlAuth : table.lookup? nAuth = some fnAuth
  hpAuth : fnAuth.params = []
  hretAuth : fnAuth.returns = [{ name := "_ret0", ty := Ty.address, isStorageRef := false }]
  hbodyAuth : fnAuth.body = ozAuthorityBody nAM
  hlCC : table.lookup? nCC = some fnCC
  hpCC : fnCC.params =
    [{ name := "authority", ty := Ty.address, isStorageRef := false },
     { name := "caller", ty := Ty.address, isStorageRef := false },
     { name := "target", ty := Ty.address, isStorageRef := false },
     { name := "selector", ty := Ty.fixedBytes 4, isStorageRef := false }]
  hretCC : fnCC.returns =
    [{ name := "immediate", ty := Ty.bool, isStorageRef := false },
     { name := "delay", ty := Ty.uint256, isStorageRef := false }]
  hbodyCC : fnCC.body = ozCanCallWithDelayBody

/-- Canonical OpenZeppelin 5 `AccessManaged._checkCanCall` SolidCore AST body. -/
def ozCheckCanCallBody (nAM nAuth nCC : String) : Stmt :=
  Stmt.block
    [Stmt.skip, Stmt.skip,
     Stmt.block
       [Stmt.storageAlias "_ret__getAccessManagedStorage_0" "__solidcore_uninitialized_storage_return",
        Stmt.captureReturn ["_ret__getAccessManagedStorage_0"]
          (Stmt.internalCall ["_ret__getAccessManagedStorage_0"] nAM []),
        Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0",
        Stmt.varDecl Ty.address "_sol_hoist_0" none,
        Stmt.block
          [Stmt.varDecl Ty.address "_ret_authority_0" none,
           Stmt.captureReturn ["_ret_authority_0"]
             (Stmt.internalCall ["_ret_authority_0"] nAuth []),
           Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")],
        Stmt.varDecl Ty.bool "immediate" none,
        Stmt.varDecl Ty.uint256 "delay" none,
        Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")),
        Stmt.varDecl Ty.address "_ic_arg_1" (some (Expr.var "caller")),
        Stmt.varDecl Ty.address "_ic_arg_2" (some Expr.self),
        Stmt.varDecl (Ty.fixedBytes 4) "_ic_arg_3"
          (some (Expr.castOp CastKind.fixedBytesFromBytes 4
            (Expr.slice (Expr.var "data") (some (Expr.word 0)) (some (Expr.word 4))))),
        Stmt.varDecl Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0" none,
        Stmt.varDecl Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1" none,
        Stmt.captureReturn
          ["_ret___library_AuthorityUtils_canCallWithDelay_0",
           "_ret___library_AuthorityUtils_canCallWithDelay_1"]
          (Stmt.internalCall
            ["_ret___library_AuthorityUtils_canCallWithDelay_0",
             "_ret___library_AuthorityUtils_canCallWithDelay_1"]
            nCC
            [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3"]),
        Stmt.assign (LValue.var "immediate")
          (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0"),
        Stmt.assign (LValue.var "delay")
          (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1"),
        Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.var "immediate"))
          (Stmt.block
            [Stmt.ifElse
               (Expr.binary BinaryOp.gt
                 (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay"))
                 (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))
               (Stmt.block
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
                  Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 0)])
               (Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])])
          Stmt.skip]]

/-- Entry local frame for `_checkCanCall(caller, data)`. -/
def ozCheckFrame (c : Nat) (cd : List Nat) : List (String × Value) :=
  [("caller", Value.word c), ("data", Value.bytes cd)]

/-- Inner frame after `_checkCanCall`'s prefix (before `_ic_arg_3`). -/
def ozCheckMidFrame (amSlot auth c self : Nat) : List (String × Value) :=
  [("_ic_arg_2", Value.word self), ("_ic_arg_1", Value.word c),
   ("_ic_arg_0", Value.word auth), ("delay", Value.word 0), ("immediate", Value.word 0),
   ("_sol_hoist_0", Value.word auth),
   ("$", Value.storageSlotRef amSlot ozAMStorageLayout),
   ("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)]

/-- Inner frame after `canCallWithDelay` + `immediate`/`delay` assignments. -/
def ozCheckPostFrame (amSlot auth c self sel imm delay : Nat) : List (String × Value) :=
  [("_ret___library_AuthorityUtils_canCallWithDelay_1", Value.word delay),
   ("_ret___library_AuthorityUtils_canCallWithDelay_0", Value.word imm),
   ("_ic_arg_3", Value.fixedBytes 4 sel),
   ("_ic_arg_2", Value.word self), ("_ic_arg_1", Value.word c),
   ("_ic_arg_0", Value.word auth), ("delay", Value.word delay), ("immediate", Value.word imm),
   ("_sol_hoist_0", Value.word auth),
   ("$", Value.storageSlotRef amSlot ozAMStorageLayout),
   ("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)]

/-- Helper: stepping `authority()` hoist block (`_sol_hoist_0 = authority()`). -/
private theorem assignLocal_cons_retAuth {rt rt' : Runtime} {auth : Nat}
    (hnm : rt.lookupMemoryRef? "_sol_hoist_0" = none)
    (ha : rt.assignLocal? "_sol_hoist_0" (Value.word auth) = some rt') :
    ({ rt with locals := [("_ret_authority_0", Value.word auth)] :: rt.locals }.assignLocal?
      "_sol_hoist_0" (Value.word auth)) =
      some { rt' with locals := [("_ret_authority_0", Value.word auth)] :: rt'.locals } := by
  simp [Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
    LocalEnv.assign?, Frame.assign?] at ha ⊢
  cases hlu : rt.locals.lookup? "_sol_hoist_0" with
  | none => simp [hlu] at ha
  | some oldV =>
    cases hco : oldV.coerceLike? (Value.word auth) with
    | none =>
      cases oldV with
      | memoryRef id => simp [Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hlu] at hnm
      | _ => simp [hlu, hco] at ha
    | some cv =>
      cases oldV with
      | memoryRef id => simp [Runtime.lookupMemoryRef?, Runtime.lookupLocal?, hlu] at hnm
      | _ =>
        simp [hlu, hco] at ha
        cases hloc : rt.locals.assign? "_sol_hoist_0" cv with
        | none => simp [hloc] at ha
        | some ls => simp [hloc] at ha; subst ha; simp [hco, hloc]

theorem ozCheck_hoist_authority {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot : Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hnm : rt.lookupMemoryRef? "_sol_hoist_0" = none)
    (hnsb : rt.lookupStorageBase? "_sol_hoist_0" = none)
    (hl : (rt.lookupLocal? "_sol_hoist_0").isSome = true)
    {rt' : Runtime}
    (ha : rt.assignLocal? "_sol_hoist_0" (Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)) = some rt') :
    StmtEvalsA ans table ctx rt
      (Stmt.block
        [Stmt.varDecl Ty.address "_ret_authority_0" none,
         Stmt.captureReturn ["_ret_authority_0"] (Stmt.internalCall ["_ret_authority_0"] nAuth []),
         Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")])
      (.normal rt') := by
  set auth := laneOf (rt.state.loadSlot amSlot) 0 20
  set r1 : Runtime := { rt with locals := [("_ret_authority_0", Value.word 0)] :: rt.locals }
  set r2 : Runtime := { rt with locals := [("_ret_authority_0", Value.word auth)] :: rt.locals }
  have hv : StmtEvalsA ans table ctx rt.pushScope (Stmt.varDecl Ty.address "_ret_authority_0" none) (.normal r1) := by
    simpa [r1, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare, Ty.defaultValue] using
      stmtEvalsA_varDecl_none ans table ctx rt.pushScope Ty.address "_ret_authority_0"
  have hcall : StmtEvalsA ans table ctx r1
      (Stmt.captureReturn ["_ret_authority_0"] (Stmt.internalCall ["_ret_authority_0"] nAuth [])) (.normal r2) :=
    ozAuthority_call htab.hlAuth htab.hpAuth htab.hretAuth htab.hbodyAuth
      htab.hlAM htab.hpAM htab.hretAM htab.hbodyAM hslot hraw
      (by simp [r1, r2, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
        Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, LocalEnv.lookup?,
        Frame.lookup?, LocalEnv.assign?, Frame.assign?]; rfl)
  set r3 : Runtime := { rt' with locals := [("_ret_authority_0", Value.word auth)] :: rt'.locals }
  have hass := stmtEvalsA_assign_var (ans := ans) (table := table) (ctx := ctx)
    (rt := r2) (rt' := r3) (name := "_sol_hoist_0") (e := Expr.var "_ret_authority_0") (v := Value.word auth)
    (by simp [r2, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnm ⊢; exact hnm)
    (by simp [r2, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hnsb ⊢; exact hnsb)
    (by simp [r2, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?] at hl ⊢; exact hl)
    (by simp [r2, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, r2, Runtime.lookupStorageBase?, Runtime.lookupLocal?,
          LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps])
    (assignLocal_cons_retAuth hnm ha)
  simpa [Result.mapRuntime, r3, Runtime.popScope] using stmtEvalsA_block (stmtListEvalsA_cons_normal hv
    (stmtListEvalsA_cons_normal hcall (stmtListEvalsA_cons_normal hass (stmtListEvalsA_nil _ _ _ _))))

private theorem ozCheck_prefix_args {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot auth c : Nat} {cd : List Nat} {rest : List Stmt} {res : Result} :
    let s5 : Runtime := { rt with locals :=
      [[("_sol_hoist_0", Value.word auth), ("$", Value.storageSlotRef amSlot ozAMStorageLayout),
        ("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)], [], ozCheckFrame c cd] }
    let rMid : Runtime := { rt with locals := [ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd] }
    StmtListEvalsA ans table ctx rMid rest res →
    StmtListEvalsA ans table ctx s5
      (Stmt.varDecl Ty.bool "immediate" none :: Stmt.varDecl Ty.uint256 "delay" none ::
       Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")) ::
       Stmt.varDecl Ty.address "_ic_arg_1" (some (Expr.var "caller")) ::
       Stmt.varDecl Ty.address "_ic_arg_2" (some Expr.self) :: rest) res := by
  intro s5 rMid hrest
  set s6 := s5.declareLocal "immediate" (Value.word 0)
  set s7 := s6.declareLocal "delay" (Value.word 0)
  set s8 := s7.declareLocal "_ic_arg_0" (Value.word auth)
  set s9 := s8.declareLocal "_ic_arg_1" (Value.word c)
  have hvI : StmtEvalsA ans table ctx s5 (Stmt.varDecl Ty.bool "immediate" none) (.normal s6) := by
    simpa [s6, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx s5 Ty.bool "immediate"
  have hvD : StmtEvalsA ans table ctx s6 (Stmt.varDecl Ty.uint256 "delay" none) (.normal s7) := by
    simpa [s7, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx s6 Ty.uint256 "delay"
  have ha0 : StmtEvalsA ans table ctx s7 (Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")))
      (.normal s8) := stmtEvalsA_varDecl_some (v := Value.word auth) (coerced := Value.word auth)
      (exprEvals_to_A ans (by
        intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, s7, s6, s5, Runtime.declareLocal, Runtime.lookupStorageBase?,
          Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps]))
      (by simp [Ty.coerceValue?])
  have ha1 : StmtEvalsA ans table ctx s8 (Stmt.varDecl Ty.address "_ic_arg_1" (some (Expr.var "caller")))
      (.normal s9) := stmtEvalsA_varDecl_some (v := Value.word c) (coerced := Value.word c)
      (exprEvals_to_A ans (by
        intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
        simp [Expr.evalFuel, s8, s7, s6, s5, ozCheckFrame, Runtime.declareLocal, Runtime.lookupStorageBase?,
          Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, Runtime.derefMemoryValue, solidcore_simps]))
      (by simp [Ty.coerceValue?])
  have ha2 : StmtEvalsA ans table ctx s9 (Stmt.varDecl Ty.address "_ic_arg_2" (some Expr.self)) (.normal rMid) := by
    have h := stmtEvalsA_varDecl_some (ans := ans) (table := table) (ctx := ctx) (rt := s9) (rt₁ := s9)
      (ty := Ty.address) (name := "_ic_arg_2") (e := Expr.self) (v := Value.word ctx.self) (coerced := Value.word ctx.self)
      (exprEvals_to_A ans (by intro f hf; obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩; simp [Expr.evalFuel]))
      (by simp [Ty.coerceValue?])
    simpa [rMid, ozCheckMidFrame, s9, s8, s7, s6, s5, Runtime.declareLocal, LocalEnv.declare] using h
  exact stmtListEvalsA_cons_normal hvI (stmtListEvalsA_cons_normal hvD
    (stmtListEvalsA_cons_normal ha0 (stmtListEvalsA_cons_normal ha1 (stmtListEvalsA_cons_normal ha2 hrest))))

/-- Helper: stepping the prefix of `_checkCanCall` up to `_ic_arg_3` (CPS). -/
theorem ozCheck_prefix {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String} {rest : List Stmt} {res : Result}
    (htab : OzAMTable table amSlot nAM nAuth nCC)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256) (hself : ctx.self < 2 ^ 160) :
    let auth := laneOf (rt.state.loadSlot amSlot) 0 20
    let rMid : Runtime := { rt with locals := [ozCheckMidFrame amSlot auth c ctx.self, [], ozCheckFrame c cd] }
    StmtListEvalsA ans table ctx rMid rest res →
    StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] }
      (Stmt.block [Stmt.skip, Stmt.skip, Stmt.block
        (Stmt.storageAlias "_ret__getAccessManagedStorage_0" "__solidcore_uninitialized_storage_return" ::
         Stmt.captureReturn ["_ret__getAccessManagedStorage_0"] (Stmt.internalCall ["_ret__getAccessManagedStorage_0"] nAM []) ::
         Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0" :: Stmt.varDecl Ty.address "_sol_hoist_0" none ::
         Stmt.block [Stmt.varDecl Ty.address "_ret_authority_0" none, Stmt.captureReturn ["_ret_authority_0"] (Stmt.internalCall ["_ret_authority_0"] nAuth []),
           Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")] ::
         Stmt.varDecl Ty.bool "immediate" none :: Stmt.varDecl Ty.uint256 "delay" none ::
         Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")) :: Stmt.varDecl Ty.address "_ic_arg_1" (some (Expr.var "caller")) ::
         Stmt.varDecl Ty.address "_ic_arg_2" (some Expr.self) :: rest)])
      (res.mapRuntime (fun r => r.popScope.popScope)) := by
  intro auth rMid hrest
  set rIn : Runtime := { rt with locals := [ozCheckFrame c cd] }
  set s1 := rIn.pushScope.pushScope.declareLocal "_ret__getAccessManagedStorage_0" (Value.storageRef "__solidcore_uninitialized_storage_return")
  set s2 : Runtime := { rt with locals := [[("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)], [], ozCheckFrame c cd] }
  have hget := ozGetAMStorage_call (ans := ans) (table := table) (ctx := ctx) (rt := s1) (rt' := s2) (t := "_ret__getAccessManagedStorage_0")
    htab.hlAM htab.hpAM htab.hretAM htab.hbodyAM (by simp [s1, s2, rIn, Runtime.declareLocal, Runtime.pushScope, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?, Runtime.assignStorageRefValue?, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
  have hal := stmtEvalsA_storageAliasFrom (ans := ans) (table := table) (ctx := ctx) (rt := s2) (name := "$") (src := "_ret__getAccessManagedStorage_0")
    (base := StorageBase.slot amSlot ozAMStorageLayout) (by simp [s2, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
  set s3 := s2.declareLocal "$" (StorageBase.slot amSlot ozAMStorageLayout).toRefValue; set s4 := s3.declareLocal "_sol_hoist_0" (Value.word 0)
  have hvH : StmtEvalsA ans table ctx s3 (Stmt.varDecl Ty.address "_sol_hoist_0" none) (.normal s4) := by
    simpa [s4, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx s3 Ty.address "_sol_hoist_0"
  set s5 : Runtime := { rt with locals := [[("_sol_hoist_0", Value.word auth), ("$", Value.storageSlotRef amSlot ozAMStorageLayout), ("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)], [], ozCheckFrame c cd] }
  have hhoist := ozCheck_hoist_authority (ans := ans) (table := table) (ctx := ctx) (rt := s4) (rt' := s5) htab hslot hraw
    (by simp [s4, s3, s2, Runtime.declareLocal, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, s3, s2, Runtime.declareLocal, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, s3, s2, Runtime.declareLocal, Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?])
    (by simp [s4, s3, s2, s5, Runtime.declareLocal, Runtime.assignLocal?, Runtime.lookupLocal?, Value.coerceLike?, StorageBase.toRefValue, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?]; rfl)
  have hin := stmtEvalsA_block (stmtListEvalsA_cons_normal stmtEvalsA_storageAlias (stmtListEvalsA_cons_normal hget
    (stmtListEvalsA_cons_normal hal (stmtListEvalsA_cons_normal hvH (stmtListEvalsA_cons_normal hhoist (ozCheck_prefix_args hrest))))))
  cases res with
  | normal r => simpa [Result.mapRuntime] using stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _)
      (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_normal hin (stmtListEvalsA_nil _ _ _ _))))
  | _ => simpa [Result.mapRuntime] using stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _)
      (stmtListEvalsA_cons_normal (stmtEvalsA_skip _ _ _ _) (stmtListEvalsA_cons_abrupt (ss := []) hin (fun _ h => nomatch h))))

private def ozCheckTailStmts (nAuth nCC : String) : List Stmt :=
  [Stmt.varDecl (Ty.fixedBytes 4) "_ic_arg_3"
     (some (Expr.castOp CastKind.fixedBytesFromBytes 4
       (Expr.slice (Expr.var "data") (some (Expr.word 0)) (some (Expr.word 4))))),
   Stmt.varDecl Ty.bool "_ret___library_AuthorityUtils_canCallWithDelay_0" none,
   Stmt.varDecl Ty.uint256 "_ret___library_AuthorityUtils_canCallWithDelay_1" none,
   Stmt.captureReturn ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"]
     (Stmt.internalCall ["_ret___library_AuthorityUtils_canCallWithDelay_0", "_ret___library_AuthorityUtils_canCallWithDelay_1"]
       nCC [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1", Expr.var "_ic_arg_2", Expr.var "_ic_arg_3"]),
   Stmt.assign (LValue.var "immediate") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_0"),
   Stmt.assign (LValue.var "delay") (Expr.var "_ret___library_AuthorityUtils_canCallWithDelay_1"),
   Stmt.ifElse (Expr.unary UnaryOp.logicalNot (Expr.var "immediate"))
     (Stmt.block [Stmt.ifElse
       (Expr.binary BinaryOp.gt (Expr.castOp CastKind.uintCleanup 32 (Expr.var "delay")) (Expr.castOp CastKind.uintCast 32 (Expr.word 0)))
       (Stmt.block
         [Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 1),
          Stmt.varDecl Ty.address "_sol_hoist_0" none,
          Stmt.block [Stmt.varDecl Ty.address "_ret_authority_0" none,
            Stmt.captureReturn ["_ret_authority_0"] (Stmt.internalCall ["_ret_authority_0"] nAuth []),
            Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret_authority_0")],
          Stmt.tryExternalCall SolidCore.Solidity.Shared.Call.ExternalCallKind.call (Expr.var "_sol_hoist_0")
            (Expr.encode EncodeKind.withSelector (some (Expr.word 2496124910)) []
              [Ty.address, Ty.bytesCalldata] [Expr.var "caller", Expr.var "data"])
            (Expr.word 0) none false true [] [] Stmt.skip [],
          Stmt.assign (LValue.index (LValue.var "$") (Expr.word 1)) (Expr.word 0)])
       (Stmt.block [Stmt.revert "AccessManagedUnauthorized" [Expr.var "caller"]])]) Stmt.skip]

/-- Branch 1 of `_checkCanCall`: short calldata (`cd.length < 4`) reverts empty. -/
theorem ozCheckCanCall_short {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {amSlot c : Nat} {cd : List Nat} {nAM nAuth nCC : String}
    (htab : OzAMTable table amSlot nAM nAuth nCC)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256)
    (hself : ctx.self < 2 ^ 160) (hshort : cd.length < 4) :
    StmtEvalsA ans table ctx { rt with locals := [ozCheckFrame c cd] }
      (ozCheckCanCallBody nAM nAuth nCC)
      (.reverted { rt with locals := [ozCheckFrame c cd] } RevertData.empty) := by
  have hrev := stmtEvalsA_varDecl_revert (ans := ans) (table := table) (ctx := ctx)
    (rt := { rt with locals := [ozCheckMidFrame amSlot (laneOf (rt.state.loadSlot amSlot) 0 20) c ctx.self,
      [], ozCheckFrame c cd] }) (ty := Ty.fixedBytes 4) (name := "_ic_arg_3")
    (exprEvals_slice_bytes4_short (ans := ans) (dataVar := "data") (Or.inl (by
      simp [ozCheckMidFrame, ozCheckFrame, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])) hshort)
  unfold ozCheckCanCallBody
  have h := ozCheck_prefix htab hslot hraw hself (rest := ozCheckTailStmts nAuth nCC)
    (stmtListEvalsA_cons_abrupt hrev (fun _ h => nomatch h))
  simpa [ozCheckTailStmts, Result.mapRuntime, Runtime.popScope] using h

end VeritySolidCore.Direct.Bytes
