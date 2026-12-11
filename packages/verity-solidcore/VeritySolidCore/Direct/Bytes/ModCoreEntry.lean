import VeritySolidCore.Direct.Bytes.AccessManagedCoreDelayed
import VeritySolidCore.Direct.Bytes.ScMemory
import VeritySolidCore.Direct.StmtRules

/-!
# The `restricted` entry prelude on SolidCore's side (`ModCoreEntry`)

SolidCore lowers an external function guarded by OpenZeppelin 5's `restricted` modifier to

```
block (cleanups ++ [block [block (ozModStmts nMS nMD nCheck ++ [post])]])
```

* `cleanups`: one parameter re-cleanup per ABI parameter (`skip` or `x := uintCleanup n x`);
* `ozModStmts`: hoist `_msgSender()` and `_msgData()`, then call `_checkCanCall(caller, data)`;
* `post`: the modifier placeholder `_` (the function body).

This file runs that shape generically: for any entry frame, any callee table holding the
canonical `_msgSender` / `_msgData` bodies, and any post statement, the body's result is the
post statement's result (three scopes popped) when `_checkCanCall` returns, and `_checkCanCall`'s
revert when it reverts.
-/

namespace VeritySolidCore.Direct.Bytes

open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-- The `restricted` modifier's statements in an entry body. -/
def ozModStmts (nMS nMD nCheck : String) : List Stmt :=
  [Stmt.varDecl Ty.address "_sol_hoist_0" none,
   Stmt.block
     [Stmt.varDecl Ty.address "_ret__msgSender_0" none,
      Stmt.captureReturn ["_ret__msgSender_0"]
        (Stmt.internalCall ["_ret__msgSender_0"] nMS []),
      Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret__msgSender_0")],
   Stmt.memoryVarDecl Ty.bytesCalldata "_sol_hoist_1" none,
   Stmt.block
     [Stmt.varDecl Ty.bytesCalldata "_ret__msgData_0" none,
      Stmt.captureReturn ["_ret__msgData_0"] (Stmt.internalCall ["_ret__msgData_0"] nMD []),
      Stmt.assign (LValue.var "_sol_hoist_1") (Expr.var "_ret__msgData_0")],
   Stmt.block
     [Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")),
      Stmt.varDecl Ty.bytesCalldata "_ic_arg_1" (some (Expr.var "_sol_hoist_1")),
      Stmt.captureReturn []
        (Stmt.internalCall [] nCheck [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1"])]]

/-- A `restricted` entry body: parameter cleanups, then the modifier, then `post`. -/
def ozModBody (cls : List Stmt) (nMS nMD nCheck : String) (post : Stmt) : Stmt :=
  Stmt.block (cls ++ [Stmt.block [Stmt.block (ozModStmts nMS nMD nCheck ++ [post])]])

/-- The canonical `_msgSender()` body. -/
def ozMsgSenderBody : Stmt := .block [.skip, .block [.returnValues [.caller]]]

/-- The callee table holds the canonical `_msgSender`, `_msgData` and a `_checkCanCall` of the
    canonical signature. -/
structure OzModTable (table : FunctionTable) (nMS nMD nCheck : String) where
  fnMS : InternalFunction
  fnMD : InternalFunction
  fnCheck : InternalFunction
  hlMS : table.lookup? nMS = some fnMS
  hpMS : fnMS.params = []
  hretMS : fnMS.returns = [{ name := "_ret0", ty := Ty.address, isStorageRef := false }]
  hbodyMS : fnMS.body = ozMsgSenderBody
  hlMD : table.lookup? nMD = some fnMD
  hpMD : fnMD.params = []
  hretMD : fnMD.returns = [{ name := "_ret0", ty := Ty.bytesCalldata, isStorageRef := false }]
  hbodyMD : fnMD.body = ozMsgDataBody
  hlCheck : table.lookup? nCheck = some fnCheck
  hpCheck : fnCheck.params =
    [{ name := "caller", ty := Ty.address, isStorageRef := false },
     { name := "data", ty := Ty.bytesCalldata, isStorageRef := false }]
  hretCheck : fnCheck.returns = []

/-- The locals after the two hoists (above the entry frame). -/
def ozHoistLocals (c id1 : Nat) (fr0 : Frame) : LocalEnv :=
  [[("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word c)], [], [], fr0]

/-! ## `_msgSender()` -/

theorem ozMsgSender_body (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtEvals table ctx rt ozMsgSenderBody (.returned rt [Value.word ctx.sender]) := by
  have hret : StmtEvals table ctx rt.pushScope.pushScope (Stmt.returnValues [Expr.caller])
      (.returned rt.pushScope.pushScope [Value.word ctx.sender]) :=
    stmtEvals_returnValues (exprReturnListEvals_cons (fun _ h => nomatch h)
      (exprEvals_caller ctx _) (exprReturnListEvals_nil ctx _))
  have hin := stmtEvals_block (stmtListEvals_cons_abrupt (ss := []) hret (fun _ h => nomatch h))
  have hout := stmtEvals_block (stmtListEvals_cons_normal (stmtEvals_skip table ctx rt.pushScope)
    (stmtListEvals_cons_abrupt (ss := []) hin (fun _ h => nomatch h)))
  simpa [ozMsgSenderBody, Result.mapRuntime, Runtime.popScope, Runtime.pushScope] using hout

/-- The `_msgSender()` hoist block: `_sol_hoist_0 := msg.sender`. -/
theorem ozMS_block {ans : Answerer} {table : FunctionTable} {ctx : Context} {nMS nMD nCheck : String}
    (T : OzModTable table nMS nMD nCheck) {rt : Runtime} {L : LocalEnv}
    (hL : rt.locals = [("_sol_hoist_0", Value.word 0)] :: L) :
    StmtEvalsA ans table ctx rt
      (Stmt.block [Stmt.varDecl Ty.address "_ret__msgSender_0" none,
        Stmt.captureReturn ["_ret__msgSender_0"] (Stmt.internalCall ["_ret__msgSender_0"] nMS []),
        Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret__msgSender_0")])
      (.normal { rt with locals := [("_sol_hoist_0", Value.word ctx.sender)] :: L }) := by
  set r3 := rt.pushScope.declareLocal "_ret__msgSender_0" (Value.word 0)
  have hvMS : StmtEvalsA ans table ctx rt.pushScope (Stmt.varDecl Ty.address "_ret__msgSender_0" none)
      (.normal r3) := by
    simpa [r3, Ty.defaultValue] using
      stmtEvalsA_varDecl_none ans table ctx rt.pushScope Ty.address "_ret__msgSender_0"
  set r4 : Runtime := { r3 with locals := [("_ret__msgSender_0", Value.word ctx.sender)] ::
    [("_sol_hoist_0", Value.word 0)] :: L }
  have hms : StmtEvalsA ans table ctx r3
      (Stmt.captureReturn ["_ret__msgSender_0"] (Stmt.internalCall ["_ret__msgSender_0"] nMS []))
      (.normal r4) := by
    have hframe := initialFrame?_of_bindArgsRef (fn := T.fnMS) (by rw [T.hpMS]; exact bindArgsRef?_nil)
    have hbo := stmtEvals_to_A ans (ozMsgSender_body table { ctx with checked := true }
      { r3 with locals := [[] ++ T.fnMS.returnDefaultBindings] })
    rw [← T.hbodyMS] at hbo
    have hfin := finish_returned_one (G := T.fnMS) T.hretMS (Or.inr rfl) (L := r3.locals)
      (t := "_ret__msgSender_0") (w0 := 0) (w := ctx.sender) (L' := r4.locals)
      (by simp [r3, Runtime.declareLocal, Runtime.pushScope, LocalEnv.declare, LocalEnv.lookup?,
        Frame.lookup?])
      (by simp [r4, r3, hL, Runtime.pushScope, Runtime.declareLocal, LocalEnv.declare,
        LocalEnv.assign?, Frame.assign?])
      (r := { r3 with locals := [[] ++ T.fnMS.returnDefaultBindings] })
    exact stmtEvalsA_captureReturn_passthrough
      (stmtEvalsA_internalCall rfl T.hlMS hframe hbo (by rw [hfin]; rfl)) (fun _ _ h => nomatch h)
  have ha0 : StmtEvalsA ans table ctx { r4 with locals := r4.locals }
      (Stmt.assign (LValue.var "_sol_hoist_0") (Expr.var "_ret__msgSender_0"))
      (.normal { r4 with locals := [("_ret__msgSender_0", Value.word ctx.sender)] ::
        [("_sol_hoist_0", Value.word ctx.sender)] :: L }) :=
    stmtEvalsA_assign_var (v := Value.word ctx.sender)
      (by simp [r4, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [r4, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [r4, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (by simp [r4, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
      (exprEvals_var_word (by simp [r4, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?]))
      (by simp [r4, Runtime.assignLocal?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?,
        Value.coerceLike?, LocalEnv.assign?, Frame.assign?])
  have hblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hvMS
    (stmtListEvalsA_cons_normal hms (stmtListEvalsA_cons_normal ha0 (stmtListEvalsA_nil _ _ _ _))))
  simpa [r4, r3, Result.mapRuntime, Runtime.popScope, Runtime.pushScope, Runtime.declareLocal]
    using hblk

/-! ## `_msgData()` -/

/-- Assigning a `Value.bytes` local `src` to a `Value.memoryRef` local `dst` allocates a fresh
    memory cell holding the bytes and binds `dst` to it. -/
theorem stmtEvalsA_assign_memVar_bytes {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {dst src : String} {addr : Nat} {bs : List Nat}
    (hmem : rt.lookupMemoryRef? dst = some addr)
    (hnsb : rt.lookupStorageBase? dst = none)
    (hsrc_sb : rt.lookupStorageBase? src = none)
    (hsrc_mr : rt.lookupMemoryRef? src = none)
    (hsrc : rt.lookupLocal? src = some (Value.bytes bs))
    (hl : rt.lookupLocal? dst = some (Value.memoryRef addr))
    {loc' : LocalEnv}
    (hloc : rt.locals.assign? dst (Value.memoryRef rt.nextMemory) = some loc') :
    StmtEvalsA ans table ctx rt (Stmt.assign (LValue.var dst) (Expr.var src))
      (.normal { (rt.allocMemory (Value.bytes bs)).1 with locals := loc' }) := by
  have hassign : rt.assignLocal? dst (Value.bytes bs) =
      some { (rt.allocMemory (Value.bytes bs)).1 with locals := loc' } := by
    simp [Runtime.assignLocal?, hl, Runtime.memoryStoredValue, Value.isMemoryObject,
      Runtime.assignLocalRaw?, Runtime.allocMemory, hloc]
  refine stmtEvals_to_A ans ⟨4, ?_⟩
  have hval : Expr.evalMemoryRefPreserving ctx rt (Expr.var src) = pure (Value.bytes bs, rt) := by
    simp [Expr.evalMemoryRefPreserving, Expr.memoryRefOrValue, Expr.memoryRefOrValueFuel,
      hsrc_mr, Expr.eval, Expr.evalFuel, hsrc_sb, hsrc, Runtime.derefMemoryValue, solidcore_simps]
  have hres : (LValue.var dst).resolveWithRuntime ctx rt = pure (ResolvedLValue.local dst, rt) := by
    simp [LValue.resolveWithRuntime, LValue.toExpr, Expr.resolveLValue, Expr.resolveLValueFuel,
      hnsb, hl, solidcore_simps]
  simp [Stmt.eval, hmem, hsrc_mr, hsrc_sb, LValue.wantsMemoryRefRhs, hval, hres,
    ResolvedLValue.write, hassign, solidcore_simps]

/-- The `_msgData()` hoist declaration `bytes calldata _sol_hoist_1;`. -/
theorem ozMemDecl (ans : Answerer) (table : FunctionTable) (ctx : Context) (rt : Runtime) :
    StmtEvalsA ans table ctx rt (Stmt.memoryVarDecl Ty.bytesCalldata "_sol_hoist_1" none)
      (.normal ((rt.allocMemory (Value.bytes [])).1.declareLocal "_sol_hoist_1"
        (Value.memoryRef rt.nextMemory))) :=
  stmtEvalsA_memoryVarDecl_none (by
    simp [Runtime.declareMemoryLocal, Ty.defaultValue, Ty.coerceValue?,
      Runtime.memoryStoredValue, Runtime.allocMemory, bind, Option.bind])

/-- The `_msgData()` hoist block: `_sol_hoist_1 := msg.data` (a fresh memory cell). -/
theorem ozMD_block {ans : Answerer} {table : FunctionTable} {ctx : Context} {nMS nMD nCheck : String}
    (T : OzModTable table nMS nMD nCheck) {rt : Runtime} {L : LocalEnv} {a c : Nat}
    (hL : rt.locals = [("_sol_hoist_1", Value.memoryRef a), ("_sol_hoist_0", Value.word c)] :: L) :
    ∃ rH : Runtime, StmtEvalsA ans table ctx rt
      (Stmt.block [Stmt.varDecl Ty.bytesCalldata "_ret__msgData_0" none,
        Stmt.captureReturn ["_ret__msgData_0"] (Stmt.internalCall ["_ret__msgData_0"] nMD []),
        Stmt.assign (LValue.var "_sol_hoist_1") (Expr.var "_ret__msgData_0")]) (.normal rH) ∧
      rH.state = rt.state ∧ rH.returnData = rt.returnData ∧
      rH.locals = [("_sol_hoist_1", Value.memoryRef rt.nextMemory), ("_sol_hoist_0", Value.word c)] :: L ∧
      rH.loadMemory? rt.nextMemory = some (Value.bytes (ctx.calldata.map normByte)) := by
  set cd := ctx.calldata.map normByte
  set r9 := rt.pushScope.declareLocal "_ret__msgData_0" (Value.bytes [])
  have hvMD : StmtEvalsA ans table ctx rt.pushScope
      (Stmt.varDecl Ty.bytesCalldata "_ret__msgData_0" none) (.normal r9) := by
    simpa [r9, Ty.defaultValue] using
      stmtEvalsA_varDecl_none ans table ctx rt.pushScope Ty.bytesCalldata "_ret__msgData_0"
  set r10 : Runtime := { r9 with locals := [("_ret__msgData_0", Value.bytes cd)] :: rt.locals }
  have hmd : StmtEvalsA ans table ctx r9
      (Stmt.captureReturn ["_ret__msgData_0"] (Stmt.internalCall ["_ret__msgData_0"] nMD []))
      (.normal r10) :=
    ozMsgData_call T.hlMD T.hpMD T.hretMD T.hbodyMD (by
      simp [r10, r9, Runtime.assignNamedValuesRef?, Runtime.assignLocalRefAware?,
        Runtime.assignLocal?, Runtime.lookupLocal?, Runtime.pushScope, Runtime.declareLocal,
        LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?, Value.coerceLike?, LocalEnv.assign?,
        Frame.assign?, cd])
  set loc' : LocalEnv := [("_ret__msgData_0", Value.bytes cd)] ::
    [("_sol_hoist_1", Value.memoryRef r10.nextMemory), ("_sol_hoist_0", Value.word c)] :: L
  have ha1 := stmtEvalsA_assign_memVar_bytes (ans := ans) (table := table) (ctx := ctx) (rt := r10)
    (dst := "_sol_hoist_1") (src := "_ret__msgData_0") (addr := a) (bs := cd) (loc' := loc')
    (by simp [r10, hL, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r10, hL, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r10, Runtime.lookupStorageBase?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r10, Runtime.lookupMemoryRef?, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r10, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [r10, hL, Runtime.lookupLocal?, LocalEnv.lookup?, Frame.lookup?])
    (by simp [loc', r10, hL, LocalEnv.assign?, Frame.assign?])
  have hblk := stmtEvalsA_block (stmtListEvalsA_cons_normal hvMD
    (stmtListEvalsA_cons_normal hmd (stmtListEvalsA_cons_normal ha1 (stmtListEvalsA_nil _ _ _ _))))
  refine ⟨_, hblk, rfl, rfl, by simp [loc', Runtime.popScope, Runtime.allocMemory, r10, r9,
    Runtime.declareLocal, Runtime.pushScope], ?_⟩
  simpa [Runtime.popScope, Runtime.loadMemory?, r10, r9, Runtime.declareLocal, Runtime.pushScope]
    using loadMemory?_allocMemory_same r10 (Value.bytes cd)

/-! ## `_checkCanCall(caller, data)` -/

/-- The modifier's check block runs `_checkCanCall`: the two argument temporaries, then the call. -/
def ozCCBlock (nCheck : String) : Stmt :=
  Stmt.block
    [Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")),
     Stmt.varDecl Ty.bytesCalldata "_ic_arg_1" (some (Expr.var "_sol_hoist_1")),
     Stmt.captureReturn []
       (Stmt.internalCall [] nCheck [Expr.var "_ic_arg_0", Expr.var "_ic_arg_1"])]

/-- The two argument temporaries of the check block, then any tail. -/
theorem ozCC_args {ans : Answerer} {table : FunctionTable} {ctx : Context} {rH : Runtime}
    {L : LocalEnv} {id1 c : Nat} {cd : List Nat} {tl : List Stmt} {r : Result}
    (hL : rH.locals = [("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word c)] :: L)
    (hm : rH.loadMemory? id1 = some (Value.bytes cd))
    (htl : StmtListEvalsA ans table ctx ((rH.pushScope.declareLocal "_ic_arg_0" (Value.word c)).declareLocal
      "_ic_arg_1" (Value.bytes cd)) tl r) :
    StmtListEvalsA ans table ctx rH.pushScope
      (Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0")) ::
       Stmt.varDecl Ty.bytesCalldata "_ic_arg_1" (some (Expr.var "_sol_hoist_1")) :: tl) r := by
  set r13 := rH.pushScope.declareLocal "_ic_arg_0" (Value.word c)
  have hia0 : StmtEvalsA ans table ctx rH.pushScope
      (Stmt.varDecl Ty.address "_ic_arg_0" (some (Expr.var "_sol_hoist_0"))) (.normal r13) :=
    stmtEvals_to_A ans (stmtEvals_varDecl_some (v := Value.word c)
      (exprEvals_var_word (by simp [hL, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.lookup?,
        Frame.lookup?])) (by simp [Ty.coerceValue?]))
  have hsb : r13.lookupStorageBase? "_sol_hoist_1" = none := by
    simp [r13, hL, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupStorageBase?,
      Runtime.lookupLocal?, LocalEnv.declare, LocalEnv.lookup?, Frame.lookup?]
  have hlk : r13.lookupLocal? "_sol_hoist_1" = some (Value.memoryRef id1) := by
    simp [r13, hL, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare,
      LocalEnv.lookup?, Frame.lookup?]
  have hload : r13.loadMemory? id1 = some (Value.bytes cd) := by
    simpa [r13, Runtime.declareLocal, Runtime.pushScope, Runtime.loadMemory?] using hm
  have hia1 : StmtEvalsA ans table ctx r13
      (Stmt.varDecl Ty.bytesCalldata "_ic_arg_1" (some (Expr.var "_sol_hoist_1")))
      (.normal (r13.declareLocal "_ic_arg_1" (Value.bytes cd))) := by
    refine stmtEvals_to_A ans (stmtEvals_varDecl_some (v := Value.bytes cd) ?_ (by simp [Ty.coerceValue?]))
    intro f hf
    obtain ⟨k, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by cases f with | zero => simp at hf | succ n => omega⟩
    simp [Expr.evalFuel, hsb, hlk, Runtime.derefMemoryValue, hload, solidcore_simps]
  exact stmtListEvalsA_cons_normal hia0 (stmtListEvalsA_cons_normal hia1 htl)

/-- The check block when `_checkCanCall` returns: the locals are back to the hoists. -/
theorem ozCC_block_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {rH : Runtime} {L : LocalEnv}
    {id1 c : Nat} {cd : List Nat} {stMid : State}
    (hL : rH.locals = [("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word c)] :: L)
    (hm : rH.loadMemory? id1 = some (Value.bytes cd))
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := rH.state, locals := [ozCheckFrame c cd], memory := mem, nextMemory := nm,
          nextMemoryByte := nmb, returnData := rH.returnData } T.fnCheck.body
        (.normal { state := stMid, locals := [ozCheckFrame c cd], memory := mem',
                   nextMemory := nm', nextMemoryByte := nmb', returnData := rd' })) :
    ∃ rMid : Runtime, StmtEvalsA ans table ctx rH (ozCCBlock nCheck) (.normal rMid) ∧
      rMid.state = stMid ∧ rMid.locals = rH.locals := by
  set r14 := (rH.pushScope.declareLocal "_ic_arg_0" (Value.word c)).declareLocal "_ic_arg_1"
    (Value.bytes cd)
  obtain ⟨mem', nm', nmb', rd', hcc⟩ := hcheck r14.memory r14.nextMemory r14.nextMemoryByte
  have hcall := stmtEvalsA_captureReturn_passthrough (names := [])
    (ozCheckCanCall_call_normal (cVar := "_ic_arg_0") (dVar := "_ic_arg_1") (rt := r14) (c := c) (cd := cd)
      T.hlCheck T.hpCheck T.hretCheck
      (by simp [r14, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare,
        LocalEnv.lookup?, Frame.lookup?])
      (by simp [r14, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare,
        LocalEnv.lookup?, Frame.lookup?])
      (by simpa [r14, Runtime.declareLocal, Runtime.pushScope] using hcc))
    (fun _ _ h => nomatch h)
  have hlist := ozCC_args (ans := ans) (table := table) (ctx := ctx) hL hm
    (stmtListEvalsA_singleton hcall)
  refine ⟨_, stmtEvalsA_block hlist, rfl, ?_⟩
  simp [r14, Runtime.popScope, Runtime.declareLocal, Runtime.pushScope, LocalEnv.declare]

/-- The check block when `_checkCanCall` reverts. -/
theorem ozCC_block_reverted {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {rH : Runtime} {L : LocalEnv}
    {id1 c : Nat} {cd : List Nat} {stRev : State} {rd : RevertData}
    (hL : rH.locals = [("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word c)] :: L)
    (hm : rH.loadMemory? id1 = some (Value.bytes cd))
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := rH.state, locals := [ozCheckFrame c cd], memory := mem, nextMemory := nm,
          nextMemoryByte := nmb, returnData := rH.returnData } T.fnCheck.body
        (.reverted { state := stRev, locals := [ozCheckFrame c cd], memory := mem',
                     nextMemory := nm', nextMemoryByte := nmb', returnData := rd' } rd)) :
    ∃ rR : Runtime, StmtEvalsA ans table ctx rH (ozCCBlock nCheck) (.reverted rR rd) ∧
      rR.state = stRev := by
  set r14 := (rH.pushScope.declareLocal "_ic_arg_0" (Value.word c)).declareLocal "_ic_arg_1"
    (Value.bytes cd)
  obtain ⟨mem', nm', nmb', rd', hcc⟩ := hcheck r14.memory r14.nextMemory r14.nextMemoryByte
  have hcall := stmtEvalsA_captureReturn_passthrough (names := [])
    (ozCheckCanCall_call_reverted (cVar := "_ic_arg_0") (dVar := "_ic_arg_1") (rt := r14) (c := c)
      (cd := cd) T.hlCheck T.hpCheck T.hretCheck
      (by simp [r14, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare,
        LocalEnv.lookup?, Frame.lookup?])
      (by simp [r14, Runtime.declareLocal, Runtime.pushScope, Runtime.lookupLocal?, LocalEnv.declare,
        LocalEnv.lookup?, Frame.lookup?])
      (by simpa [r14, Runtime.declareLocal, Runtime.pushScope] using hcc))
    (fun _ _ h => nomatch h)
  have hlist := ozCC_args (ans := ans) (table := table) (ctx := ctx) hL hm
    (stmtListEvalsA_singleton hcall)
  exact ⟨_, stmtEvalsA_block hlist, rfl⟩

/-! ## The whole entry body -/

/-- Statements that each leave the runtime unchanged, then a tail. -/
theorem stmtListEvalsA_cleanups {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt : Runtime} {rest : List Stmt} {r : Result} :
    ∀ {cls : List Stmt}, (∀ s ∈ cls, StmtEvalsA ans table ctx rt s (.normal rt)) →
      StmtListEvalsA ans table ctx rt rest r → StmtListEvalsA ans table ctx rt (cls ++ rest) r
  | [], _, h => h
  | c :: cls, hc, h => stmtListEvalsA_cons_normal (hc c (List.mem_cons_self ..))
      (stmtListEvalsA_cleanups (fun s hs => hc s (List.mem_cons_of_mem _ hs)) h)

/-- The two hoists from the modifier's scope: `_sol_hoist_0 := msg.sender`, `_sol_hoist_1 := msg.data`. -/
theorem ozMod_hoists {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {r0 : Runtime} {L : LocalEnv}
    (hL : r0.locals = [] :: L) :
    ∃ rH : Runtime, rH.state = r0.state ∧ rH.returnData = r0.returnData ∧
      (∃ id1, rH.locals = [("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word ctx.sender)] :: L ∧
        rH.loadMemory? id1 = some (Value.bytes (ctx.calldata.map normByte))) ∧
      ∀ (tl : List Stmt) (r : Result), StmtListEvalsA ans table ctx rH tl r →
        StmtListEvalsA ans table ctx r0 ((ozModStmts nMS nMD nCheck).take 4 ++ tl) r := by
  set r1 := r0.declareLocal "_sol_hoist_0" (Value.word 0)
  have hv0 : StmtEvalsA ans table ctx r0 (Stmt.varDecl Ty.address "_sol_hoist_0" none) (.normal r1) := by
    simpa [r1, Ty.defaultValue] using stmtEvalsA_varDecl_none ans table ctx r0 Ty.address "_sol_hoist_0"
  have hms := ozMS_block (ans := ans) (ctx := ctx) T (rt := r1) (L := L)
    (by simp [r1, hL, Runtime.declareLocal, LocalEnv.declare])
  set r6 : Runtime := { r1 with locals := [("_sol_hoist_0", Value.word ctx.sender)] :: L }
  have hmd0 := ozMemDecl ans table ctx r6
  obtain ⟨rH, hmd, hst, hrd, hloc, hmem⟩ := ozMD_block (ans := ans) (ctx := ctx) T
    (rt := (r6.allocMemory (Value.bytes [])).1.declareLocal "_sol_hoist_1" (Value.memoryRef r6.nextMemory))
    (L := L) (a := r6.nextMemory) (c := ctx.sender)
    (by simp [r6, Runtime.allocMemory, Runtime.declareLocal, LocalEnv.declare])
  refine ⟨rH, by rw [hst]; rfl, by rw [hrd]; rfl, ⟨_, hloc, hmem⟩, fun tl r htl => ?_⟩
  exact stmtListEvalsA_cons_normal hv0 (stmtListEvalsA_cons_normal hms
    (stmtListEvalsA_cons_normal hmd0 (stmtListEvalsA_cons_normal hmd htl)))

/-- The modifier's statements then `post`, when `_checkCanCall` returns. -/
theorem ozModStmts_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {r0 : Runtime} {L : LocalEnv}
    {post : Stmt} {stMid : State} (hL : r0.locals = [] :: L)
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := r0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := r0.returnData }
        T.fnCheck.body
        (.normal { state := stMid, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                   memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' }))
    {r : Result}
    (hpost : ∀ rMid : Runtime, rMid.state = stMid →
      (∃ id1, rMid.locals = [("_sol_hoist_1", Value.memoryRef id1), ("_sol_hoist_0", Value.word ctx.sender)] :: L) →
      StmtEvalsA ans table ctx rMid post r) :
    StmtListEvalsA ans table ctx r0 (ozModStmts nMS nMD nCheck ++ [post]) r := by
  have hsplit : ozModStmts nMS nMD nCheck ++ [post] =
      (ozModStmts nMS nMD nCheck).take 4 ++ [ozCCBlock nCheck, post] := rfl
  rw [hsplit]
  obtain ⟨rH, hst, hrd, ⟨id1, hloc, hmem⟩, hk⟩ := ozMod_hoists (ans := ans) (ctx := ctx) T hL
  rw [← hst, ← hrd] at hcheck
  obtain ⟨rMid, hcc, hmid, hlocM⟩ := ozCC_block_normal T hloc hmem hcheck
  exact hk _ _ (stmtListEvalsA_cons_normal hcc
    (stmtListEvalsA_singleton (hpost rMid hmid ⟨id1, hlocM.trans hloc⟩)))

/-- The modifier's statements then `post`, when `_checkCanCall` reverts. -/
theorem ozModStmts_reverted {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {r0 : Runtime} {L : LocalEnv}
    {post : Stmt} {stRev : State} {rd : RevertData} (hL : r0.locals = [] :: L)
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := r0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := r0.returnData }
        T.fnCheck.body
        (.reverted { state := stRev, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                     memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' } rd)) :
    ∃ rR : Runtime, rR.state = stRev ∧
      StmtListEvalsA ans table ctx r0 (ozModStmts nMS nMD nCheck ++ [post]) (.reverted rR rd) := by
  have hsplit : ozModStmts nMS nMD nCheck ++ [post] =
      (ozModStmts nMS nMD nCheck).take 4 ++ [ozCCBlock nCheck, post] := rfl
  rw [hsplit]
  obtain ⟨rH, hst, hrd, ⟨id1, hloc, hmem⟩, hk⟩ := ozMod_hoists (ans := ans) (ctx := ctx) T hL
  rw [← hst, ← hrd] at hcheck
  obtain ⟨rR, hcc, hR⟩ := ozCC_block_reverted T hloc hmem hcheck
  exact ⟨rR, hR, hk _ _ (stmtListEvalsA_cons_abrupt hcc (fun _ h => nomatch h))⟩

/-- Three nested scopes popped. -/
def popScope3 (r : Result) : Result :=
  ((r.mapRuntime Runtime.popScope).mapRuntime Runtime.popScope).mapRuntime Runtime.popScope

/-- **The `restricted` entry body when `_checkCanCall` returns**: the result is `post`'s, from a
    runtime with the modifier's state and the two hoists above the entry frame. -/
theorem ozModBody_normal {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {rt0 : Runtime} {fr0 : Frame}
    {cls : List Stmt} {post : Stmt} {stMid : State} (hL : rt0.locals = [fr0])
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx rt0.pushScope s (.normal rt0.pushScope))
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := rt0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rt0.returnData }
        T.fnCheck.body
        (.normal { state := stMid, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                   memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' }))
    {r : Result}
    (hpost : ∀ rMid : Runtime, rMid.state = stMid → (∃ id1, rMid.locals = ozHoistLocals ctx.sender id1 fr0) →
      StmtEvalsA ans table ctx rMid post r) :
    StmtEvalsA ans table ctx rt0 (ozModBody cls nMS nMD nCheck post) (popScope3 r) := by
  have hin := ozModStmts_normal (r0 := rt0.pushScope.pushScope.pushScope) (L := [[], [], fr0])
    (post := post) T (by simp [Runtime.pushScope, hL]) hcheck
    (fun rMid hm ⟨id1, hl⟩ => hpost rMid hm ⟨id1, by simpa [ozHoistLocals] using hl⟩)
  have hb1 := stmtEvalsA_block hin
  have hb2 := stmtEvalsA_block (stmtListEvalsA_singleton hb1)
  exact stmtEvalsA_block (stmtListEvalsA_cleanups hcls (stmtListEvalsA_singleton hb2))

/-- **The `restricted` entry body when `_checkCanCall` reverts**: the body reverts with the same
    data, in `_checkCanCall`'s state. -/
theorem ozModBody_reverted {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {rt0 : Runtime} {fr0 : Frame}
    {cls : List Stmt} {post : Stmt} {stRev : State} {rd : RevertData} (hL : rt0.locals = [fr0])
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx rt0.pushScope s (.normal rt0.pushScope))
    (hcheck : ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
      StmtEvalsA ans table { ctx with checked := true }
        { state := rt0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
          memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rt0.returnData }
        T.fnCheck.body
        (.reverted { state := stRev, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                     memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' } rd)) :
    ∃ rR : Runtime, rR.state = stRev ∧
      StmtEvalsA ans table ctx rt0 (ozModBody cls nMS nMD nCheck post) (.reverted rR rd) := by
  obtain ⟨rR, hst, hin⟩ := ozModStmts_reverted (r0 := rt0.pushScope.pushScope.pushScope)
    (L := [[], [], fr0]) (post := post) T (by simp [Runtime.pushScope, hL]) hcheck
  have hb1 := stmtEvalsA_block hin
  have hb2 := stmtEvalsA_block (stmtListEvalsA_singleton hb1)
  exact ⟨rR.popScope.popScope.popScope, hst,
    stmtEvalsA_block (stmtListEvalsA_cleanups hcls (stmtListEvalsA_singleton hb2))⟩

end VeritySolidCore.Direct.Bytes
