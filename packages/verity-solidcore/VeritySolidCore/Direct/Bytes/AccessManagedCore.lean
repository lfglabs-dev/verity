import VeritySolidCore.Direct.Bytes.PackedSlotSteps
import VeritySolidCore.Direct.Bytes.AbiEncode
import VeritySolidCore.Direct.Bytes.Selector

/-!
# OpenZeppelin 5 `AccessManaged` & `Context` — SolidCore callee rules (`AccessManagedCore`)

Reusable, `Answerer`-relative (`StmtEvalsA`) SolidCore rules for OpenZeppelin 5 `Context` and
`AccessManaged` internal helpers:
- `stmtEvalsA_memoryVarDecl_none`, `stmtEvalsA_memoryVarDecl_some`, `stmtEvalsA_varDecl_revert`;
- `ozMsgData_body` & `ozMsgData_call`: `_msgData()` returning `Value.bytes ctx.calldata`;
- `ozAMStorageLayout`, `ozGetAMStorage_body`, `ozGetAMStorage_call`:
  `_getAccessManagedStorage()` returning a storage slot reference to the packed
  `(address authority, bool consumingSchedule)` struct at `amSlot`;
- `ozAuthority_body` & `ozAuthority_call`: `authority()` reading the packed `address` lane at
  byte 0 of `amSlot`;
- `exprEvals_slice_bytes4_short` & `exprEvals_slice_bytes4_ok`: `bytes4(data[0:4])` reverting on
  `cd.length < 4` and yielding `Value.fixedBytes 4 (bytesToWordBE ((cd.take 4).map normByte))` on
  `cd.length ≥ 4`.
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-! ## General `StmtEvalsA` helpers for `memoryVarDecl` and reverting `varDecl` -/

/-- `Stmt.memoryVarDecl ty name none` under any answerer. -/
theorem stmtEvalsA_memoryVarDecl_none {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {ty : Ty} {name : String}
    (hdecl : rt.declareMemoryLocal ty name ty.defaultValue = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.memoryVarDecl ty name none) (.normal rt') := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; simp only [hdecl]; rfl

/-- `Stmt.memoryVarDecl ty name (some e)` when `e` is a fresh value expression (`memoryRefOrValue`
    returns `(none, none, rt)`) that evaluates under `ans` and coerces cleanly. -/
theorem stmtEvalsA_memoryVarDecl_some {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt' : Runtime} {ty : Ty} {name : String} {e : Expr} {v : Value}
    (hmr : runAns ans (Expr.memoryRefOrValue ctx rt e) = .ok (none, none, rt))
    (he : ExprEvalsA ans ctx rt e v rt₁)
    (hdecl : rt₁.declareMemoryLocal ty name v = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.memoryVarDecl ty name (some e)) (.normal rt') := by
  refine ⟨1, fun m hm' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.memoryRefOrValue ctx rt e).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ hmr]
  change runAns ans ((Expr.eval ctx rt e).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ he.eval]
  simp only [hdecl]; rfl

/-- `Stmt.varDecl ty name (some e)` when `e` reverts with `rd`. -/
theorem stmtEvalsA_varDecl_revert {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {ty : Ty} {name : String} {e : Expr} {rd : RevertData}
    (he : runAns ans (Expr.eval ctx rt e) = .error (.revert rd)) :
    StmtEvalsA ans table ctx rt (Stmt.varDecl ty name (some e)) (.reverted rt rd) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.eval ctx rt e).caught >>= _) = _
  rw [runAns_bind, runAns_caught_revert ans _ _ he]; rfl

/-! ## OpenZeppelin `Context._msgData()` -/

/-- `_msgData()` body: `block [skip, block [returnValues [Expr.calldata]]]`. -/
def ozMsgDataBody : Stmt :=
  Stmt.block [Stmt.skip, Stmt.block [Stmt.returnValues [Expr.calldata]]]

/-- `_msgData()` body returns `[Value.bytes (ctx.calldata.map normByte)]`. -/
theorem ozMsgData_body (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtEvalsA ans table ctx rt ozMsgDataBody (.returned rt [Value.bytes (ctx.calldata.map normByte)]) := by
  have hret : StmtEvalsA ans table ctx rt.pushScope.pushScope (Stmt.returnValues [Expr.calldata])
      (.returned rt.pushScope.pushScope [Value.bytes (ctx.calldata.map normByte)]) := by
    apply stmtEvalsA_returnValues
    simp [Expr.evalReturnList, Expr.evalReturnListFuel, Expr.evalReturnValue, Expr.eval,
      Expr.evalFuel, Expr.listEvalFuel, Expr.orderFuel, solidcore_simps]; rfl
  have hin := stmtEvalsA_block (stmtListEvalsA_cons_abrupt (ss := []) hret (fun _ h => nomatch h))
  exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx rt.pushScope)
    (stmtListEvalsA_cons_abrupt (ss := []) hin (fun _ h => nomatch h)))

/-- Calling `_msgData()` via `captureReturn [t] (internalCall [t] n [])` assigns
    `Value.bytes (ctx.calldata.map normByte)` to the declared `bytes` local `t`. -/
theorem ozMsgData_call {ans : Answerer} {table : FunctionTable} {ctx : Context} {rt rt' : Runtime}
    {n t : String} {fn : InternalFunction}
    (hlook : table.lookup? n = some fn) (hp : fn.params = [])
    (hret : fn.returns = [{ name := "_ret0", ty := Ty.bytesCalldata, isStorageRef := false }])
    (hbody : fn.body = ozMsgDataBody)
    (ha : rt.assignNamedValuesRef? [t] [Value.bytes (ctx.calldata.map normByte)] = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn [t] (Stmt.internalCall [t] n []))
      (.normal rt') := by
  have hargs : runAns ans (Expr.evalRefArgList ctx rt []) = .ok ([], rt) := rfl
  have hframe : fn.initialFrame? [] = some ([] ++ fn.returnDefaultBindings) := by
    simp [InternalFunction.initialFrame?, hp, BindingDecl.bindArgsRef?]
  have hbo : StmtEvalsA ans table { ctx with checked := true }
      { rt with locals := [[] ++ fn.returnDefaultBindings] } fn.body
      (.returned { rt with locals := [[] ++ fn.returnDefaultBindings] }
        [Value.bytes (ctx.calldata.map normByte)]) := by
    rw [hbody]; exact ozMsgData_body ans table _ _
  have hfin := internalCallFinish_returned (ans := ans) (fn := fn) (targets := [t])
    (saved := rt.locals) (r := { rt with locals := [[] ++ fn.returnDefaultBindings] })
    (vs := [Value.bytes (ctx.calldata.map normByte)])
    (cvs := [Value.bytes (ctx.calldata.map normByte)]) (List.cons_ne_nil _ _)
    (by rw [hret]; simp [coerceReturnBindingsRef, coerceReturnBindingsRef.coerce, Ty.coerceValue?,
      Runtime.derefMemoryValueDeep, Runtime.derefMemoryValueWithFuel, bind, Except.bind])
    (internalCallAssign_ok (List.cons_ne_nil _ _) ha)
  refine stmtEvalsA_captureReturn_passthrough ?_ (fun _ _ h => nomatch h)
  exact stmtEvalsA_internalCall hargs hlook hframe hbo hfin

/-! ## OpenZeppelin `AccessManaged._getAccessManagedStorage()` and `authority()` -/

/-- Packed ERC-7201 layout for `AccessManagedStorage`: `(address authority, bool _consumingSchedule)`. -/
def ozAMStorageLayout : StorageLayout :=
  StorageLayout.struct
    [StorageLayout.packedScalar 0 20 false Ty.address,
     StorageLayout.packedScalar 20 1 false Ty.bool]

/-- Body of `_getAccessManagedStorage()` at ERC-7201 slot `amSlot`. -/
def ozGetAMStorageBody (amSlot : Word) : Stmt :=
  Stmt.block [Stmt.skip, Stmt.block [Stmt.storageAliasAssignSlot "$" amSlot ozAMStorageLayout]]

/-- `_getAccessManagedStorage()` body assigns `$` to `Value.storageSlotRef amSlot ozAMStorageLayout`. -/
theorem ozGetAMStorage_body (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (rt : Runtime) (amSlot : Word) {r0 : Runtime}
    (ha : rt.pushScope.pushScope.assignStorageRefValue? "$" (Value.storageSlotRef amSlot ozAMStorageLayout) =
      some r0) :
    StmtEvalsA ans table ctx rt (ozGetAMStorageBody amSlot) (.normal r0.popScope.popScope) := by
  have h1 := stmtEvalsA_storageAliasAssignSlot (ans := ans) (table := table) (ctx := ctx) ha
  have hin := stmtEvalsA_block (stmtListEvalsA_cons_normal h1 (stmtListEvalsA_nil _ _ _ _))
  exact stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx rt.pushScope)
    (stmtListEvalsA_cons_normal hin (stmtListEvalsA_nil _ _ _ _)))

/-- Calling `_getAccessManagedStorage()` assigns `Value.storageSlotRef amSlot ozAMStorageLayout`
    to the caller's storage-alias local `t`. -/
theorem ozGetAMStorage_call {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt' : Runtime} {n t : String} {fn : InternalFunction} {amSlot : Word}
    (hlook : table.lookup? n = some fn) (hp : fn.params = [])
    (hret : fn.returns = [{ name := "$", ty := Ty.tuple [Ty.address, Ty.bool], isStorageRef := true }])
    (hbody : fn.body = ozGetAMStorageBody amSlot)
    (ha : rt.assignNamedValuesRef? [t] [Value.storageSlotRef amSlot ozAMStorageLayout] = some rt') :
    StmtEvalsA ans table ctx rt (Stmt.captureReturn [t] (Stmt.internalCall [t] n []))
      (.normal rt') := by
  have hargs : runAns ans (Expr.evalRefArgList ctx rt []) = .ok ([], rt) := rfl
  have hframe : fn.initialFrame? [] =
      some [("$", Value.storageRef "__solidcore_uninitialized_storage_return")] := by
    simp [InternalFunction.initialFrame?, hp, hret, BindingDecl.bindArgsRef?,
      InternalFunction.returnDefaultBindings, BindingDecl.defaultBinding,
      uninitializedStorageReturnTarget]
  set rIn : Runtime := { rt with locals := [[("$", Value.storageRef "__solidcore_uninitialized_storage_return")]] }
  set rMid : Runtime := { rt with locals := [[], [], [("$", Value.storageSlotRef amSlot ozAMStorageLayout)]] }
  have hassign : rIn.pushScope.pushScope.assignStorageRefValue? "$"
      (Value.storageSlotRef amSlot ozAMStorageLayout) = some rMid := by
    simp [rIn, rMid, Runtime.pushScope, Runtime.assignStorageRefValue?,
      Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?]
  have hbo : StmtEvalsA ans table { ctx with checked := true } rIn fn.body
      (.normal rMid.popScope.popScope) := by
    rw [hbody]; exact ozGetAMStorage_body ans table _ rIn amSlot hassign
  have hfin := internalCallFinish_normal (ans := ans) (fn := fn) (targets := [t])
    (saved := rt.locals) (r := rMid.popScope.popScope)
    (cvs := [Value.storageSlotRef amSlot ozAMStorageLayout])
    (by rw [hret]; simp [collectReturnBindingsRef, collectReturnBindingsRef.collect, rMid,
      Runtime.popScope, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?, bind, Except.bind])
    (internalCallAssign_ok (List.cons_ne_nil _ _) ha)
  refine stmtEvalsA_captureReturn_passthrough ?_ (fun _ _ h => nomatch h)
  exact stmtEvalsA_internalCall hargs hlook hframe hbo hfin

/-- Body of `authority()` calling `_getAccessManagedStorage()` and returning `$.authority`. -/
def ozAuthorityBody (nAMStorage : String) : Stmt :=
  Stmt.block
    [Stmt.skip,
     Stmt.block
       [Stmt.storageAlias "_ret__getAccessManagedStorage_0" "__solidcore_uninitialized_storage_return",
        Stmt.captureReturn ["_ret__getAccessManagedStorage_0"]
          (Stmt.internalCall ["_ret__getAccessManagedStorage_0"] nAMStorage []),
        Stmt.storageAliasFrom "$" "_ret__getAccessManagedStorage_0",
        Stmt.returnValues [Expr.index (Expr.var "$") (Expr.word 0)]]]

private theorem ozAuthority_return_lane {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {r3 : Runtime} {amSlot : Nat}
    (hsrc : r3.lookupStorageBase? "$" = some (StorageBase.slot amSlot ozAMStorageLayout))
    (hslot : amSlot < 2 ^ 256) (hraw : r3.state.loadSlot amSlot < 2 ^ 256) :
    StmtEvalsA ans table ctx r3 (Stmt.returnValues [Expr.index (Expr.var "$") (Expr.word 0)])
      (.returned r3 [Value.word (laneOf (r3.state.loadSlot amSlot) 0 20)]) := by
  have hread := exprEvals_structPackedRead (ctx := ctx) (rt := r3) (p := "$") (cty := Ty.address)
    (ord := 0) (off := 0) (o := 0) (b := 20)
    (ls := [StorageLayout.packedScalar 0 20 false Ty.address,
      StorageLayout.packedScalar 20 1 false Ty.bool])
    hsrc hslot (by decide)
    (by simp [StorageLayouts.fieldOffsetAndLayout?, StorageLayouts.fieldOffsetAndLayoutFrom?,
      StorageLayout.cursorStep])
    (by decide) (by decide)
    (by rw [Nat.add_zero, Nat.mod_eq_of_lt hslot]; exact hraw)
    (fun w hw => by
      have hw160 : (w : Nat) < 2 ^ 160 := hw
      have hw256 : (w : Nat) < 2 ^ 256 := Nat.lt_trans hw160 (by decide)
      simp only [Ty.storageValueFromWord?, SolidCore.Solidity.Shared.Account.addressWord,
        SolidCore.Solidity.Shared.Account.addressModulus, norm_of_lt hw256, Nat.mod_eq_of_lt hw160])
  apply stmtEvalsA_returnValues
  have h1 := hread ((Expr.index (Expr.var "$") (Expr.word 0)).orderFuel + 1) (Nat.le_refl _)
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hslot] at h1
  have h2 : Expr.evalReturnList ctx r3 [Expr.index (Expr.var "$") (Expr.word 0)] =
      pure ([Value.word (laneOf (r3.state.loadSlot amSlot) 0 20)], r3) := by
    simp only [Expr.evalReturnList, Expr.evalReturnListFuel, Expr.evalReturnValue, Expr.eval,
      Expr.listEvalFuel, Expr.orderFuel, solidcore_simps]
    simp only [Expr.orderFuel] at h1; rw [h1]; rfl
  rw [h2]; rfl

/-- `authority()` body returns `Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)`. -/
theorem ozAuthority_body {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {nAMStorage : String} {fnAM : InternalFunction} {amSlot : Nat}
    (hlook : table.lookup? nAMStorage = some fnAM) (hp : fnAM.params = [])
    (hret : fnAM.returns = [{ name := "$", ty := Ty.tuple [Ty.address, Ty.bool], isStorageRef := true }])
    (hbody : fnAM.body = ozGetAMStorageBody amSlot)
    (hslot : amSlot < 2 ^ 256) (hraw : rt.state.loadSlot amSlot < 2 ^ 256) :
    StmtEvalsA ans table ctx rt (ozAuthorityBody nAMStorage)
      (.returned rt [Value.word (laneOf (rt.state.loadSlot amSlot) 0 20)]) := by
  set r1 := rt.pushScope.pushScope.declareLocal "_ret__getAccessManagedStorage_0"
    (Value.storageRef "__solidcore_uninitialized_storage_return")
  set r2 := { rt.pushScope.pushScope with
    locals := [("_ret__getAccessManagedStorage_0", Value.storageSlotRef amSlot ozAMStorageLayout)] ::
      rt.pushScope.pushScope.locals.tail! }
  have hcall : StmtEvalsA ans table ctx r1
      (Stmt.captureReturn ["_ret__getAccessManagedStorage_0"]
        (Stmt.internalCall ["_ret__getAccessManagedStorage_0"] nAMStorage [])) (.normal r2) :=
    ozGetAMStorage_call hlook hp hret hbody (by
      simp [r1, r2, Runtime.declareLocal, Runtime.pushScope, Runtime.assignNamedValuesRef?,
        Runtime.assignLocalRefAware?, Runtime.assignStorageRefValue?, Runtime.lookupLocal?,
        LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, LocalEnv.assign?, Frame.assign?])
  have halias := stmtEvalsA_storageAliasFrom (ans := ans) (table := table) (ctx := ctx) (rt := r2)
    (name := "$") (src := "_ret__getAccessManagedStorage_0") (base := StorageBase.slot amSlot ozAMStorageLayout)
    (by simp [r2, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
  set r3 := r2.declareLocal "$" (StorageBase.slot amSlot ozAMStorageLayout).toRefValue
  have hretS := ozAuthority_return_lane (ans := ans) (table := table) (ctx := ctx) (r3 := r3)
    (by simp [r3, r2, Runtime.declareLocal, Runtime.lookupStorageBase?, Runtime.lookupLocal?,
      LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, StorageBase.toRefValue, ozAMStorageLayout]) hslot hraw
  have hin := stmtEvalsA_block (stmtListEvalsA_cons_normal stmtEvalsA_storageAlias
    (stmtListEvalsA_cons_normal hcall (stmtListEvalsA_cons_normal halias
      (stmtListEvalsA_cons_abrupt (ss := []) hretS (fun _ h => nomatch h)))))
  have hout := stmtEvalsA_block (stmtListEvalsA_cons_normal (stmtEvalsA_skip ans table ctx rt.pushScope)
    (stmtListEvalsA_cons_abrupt (ss := []) hin (fun _ h => nomatch h)))
  simpa [ozAuthorityBody, Result.mapRuntime, r3, r2, Runtime.popScope, Runtime.declareLocal,
    Runtime.pushScope, LocalEnv.declare] using hout

/-! ## `bytes4(data[0:4])` slice-and-cast rules -/

private theorem evalFuel_var_bytes {ctx : Context} {rt : Runtime} {dataVar : String}
    {cd : List Nat} {k : Nat}
    (hdata : rt.lookupLocal? dataVar = some (Value.bytes cd) ∨
      ∃ id, rt.lookupLocal? dataVar = some (Value.memoryRef id) ∧
        rt.loadMemory? id = some (Value.bytes cd)) :
    Expr.evalFuel (k + 1) ctx rt (Expr.var dataVar) = pure (Value.bytes cd, rt) := by
  rcases hdata with h | ⟨id, h1, h2⟩
  · simp [Expr.evalFuel, Runtime.lookupStorageBase?, h, Runtime.derefMemoryValue, solidcore_simps]
  · simp [Expr.evalFuel, Runtime.lookupStorageBase?, h1, Runtime.derefMemoryValue, h2, solidcore_simps]

private theorem evalListFuel_slice_args {ctx : Context} {rt : Runtime} {dataVar : String}
    {cd : List Nat} {k : Nat}
    (hdata : rt.lookupLocal? dataVar = some (Value.bytes cd) ∨
      ∃ id, rt.lookupLocal? dataVar = some (Value.memoryRef id) ∧
        rt.loadMemory? id = some (Value.bytes cd)) :
    Expr.evalListFuel (k + 4) ctx rt [Expr.var dataVar, Expr.word 0, Expr.word 4] =
      pure ([Value.bytes cd, Value.word 0, Value.word 4], rt) := by
  have hv := evalFuel_var_bytes (ctx := ctx) (rt := rt) (k := k + 2) hdata
  have hw0 : Expr.evalFuel (k + 2) ctx rt (Expr.word 0) = pure (Value.word 0, rt) := by
    simp [Expr.evalFuel, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq]
  have hw4 : Expr.evalFuel (k + 1) ctx rt (Expr.word 4) = pure (Value.word 4, rt) := by
    simp [Expr.evalFuel, normWord, SolidCore.Solidity.Shared.norm, wordModulus_eq]
  simp only [Expr.evalListFuel, hv, hw0, hw4, solidcore_simps]

/-- When `data` holds `Value.bytes cd` (or a memory ref to `cd`) with `cd.length < 4`,
    `Expr.castOp .fixedBytesFromBytes 4 (Expr.slice (Expr.var data) (some 0) (some 4))` reverts empty. -/
theorem exprEvals_slice_bytes4_short {ans : Answerer} {ctx : Context} {rt : Runtime}
    {dataVar : String} {cd : List Nat}
    (hdata : rt.lookupLocal? dataVar = some (Value.bytes cd) ∨
      ∃ id, rt.lookupLocal? dataVar = some (Value.memoryRef id) ∧
        rt.loadMemory? id = some (Value.bytes cd))
    (hshort : cd.length < 4) :
    runAns ans (Expr.eval ctx rt
      (Expr.castOp CastKind.fixedBytesFromBytes 4
        (Expr.slice (Expr.var dataVar) (some (Expr.word 0)) (some (Expr.word 4))))) =
      .error (.revert RevertData.empty) := by
  have hl := evalListFuel_slice_args (ctx := ctx) (rt := rt) (k := 0) hdata
  have hslice : Expr.evalFuel 5 ctx rt
      (Expr.slice (Expr.var dataVar) (some (Expr.word 0)) (some (Expr.word 4))) =
      .done (.error (.revert RevertData.empty)) := by
    rw [Expr.evalFuel]; simp only [hl, Value.expectWord, norm_of_lt (by decide : 0 < 2 ^ 256),
      norm_of_lt (by decide : 4 < 2 ^ 256), slice_prefix4_short cd hshort, solidcore_simps]
  unfold Expr.eval
  have hof : (Expr.castOp CastKind.fixedBytesFromBytes 4
      (Expr.slice (Expr.var dataVar) (some (Expr.word 0)) (some (Expr.word 4)))).orderFuel + 1 = 6 := by
    simp [Expr.orderFuel]
  rw [hof, Expr.evalFuel]; simp only [hslice, solidcore_simps]; rfl

/-- When `data` holds `Value.bytes cd` (or a memory ref to `cd`) with `4 ≤ cd.length`,
    `Expr.castOp .fixedBytesFromBytes 4 (Expr.slice (Expr.var data) (some 0) (some 4))`
    evaluates to `Value.fixedBytes 4 (bytesToWordBE ((cd.take 4).map normByte))`. -/
theorem exprEvals_slice_bytes4_ok {ctx : Context} {rt : Runtime}
    {dataVar : String} {cd : List Nat}
    (hdata : rt.lookupLocal? dataVar = some (Value.bytes cd) ∨
      ∃ id, rt.lookupLocal? dataVar = some (Value.memoryRef id) ∧
        rt.loadMemory? id = some (Value.bytes cd))
    (hcd : 4 ≤ cd.length) :
    ExprEvals ctx rt
      (Expr.castOp CastKind.fixedBytesFromBytes 4
        (Expr.slice (Expr.var dataVar) (some (Expr.word 0)) (some (Expr.word 4))))
      (Value.fixedBytes 4 (bytesToWordBE ((cd.take 4).map normByte))) rt := by
  intro fuel hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by simp [Expr.orderFuel] at hfuel; omega⟩
  have hl := evalListFuel_slice_args (ctx := ctx) (rt := rt) (k := k) hdata
  have hslice : Expr.evalFuel (k + 5) ctx rt
      (Expr.slice (Expr.var dataVar) (some (Expr.word 0)) (some (Expr.word 4))) =
      pure (Value.bytes ((cd.map normByte).take 4), rt) := by
    rw [Expr.evalFuel]; simp only [hl, Value.expectWord, norm_of_lt (by decide : 0 < 2 ^ 256),
      norm_of_lt (by decide : 4 < 2 ^ 256), slice_prefix4 cd hcd, solidcore_simps]
  have hmap1 : ((cd.map normByte).take 4).map normByte = (cd.take 4).map normByte := by
    rw [← List.map_take, List.map_map]; apply List.map_congr_left; intro x _
    simp [normByte, SolidCore.Solidity.Shared.Account.byte]
  rw [Expr.evalFuel]; simp only [hslice, Value.asBytes?, solidcore_simps]
  have hfb' := fixedBytes4_of_prefix ((cd.take 4).map normByte) (by simp [hcd])
  rw [hmap1, hfb']
  have hmap2 : ((cd.take 4).map normByte).map normByte = (cd.take 4).map normByte := by
    rw [List.map_map]; apply List.map_congr_left; intro x _
    simp [normByte, SolidCore.Solidity.Shared.Account.byte]
  rw [hmap2]; rfl

end VeritySolidCore.Direct.Bytes
