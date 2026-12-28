import VeritySolidCore.Direct.Bytes.ExtCodeAndErrors

/-!
# Answerer-relative statement call, revert, return, and entry rules (`StmtCallRulesA`)

Provides `StmtEvalsA` rules for:
- `Stmt.tryExternalCall` (empty-code `checkTargetCode` revert, void & typed live-code dispatch
  on `a.success = true`, and revert-data bubbling on `a.success = false`).
- `StorageMap.WF` and `WorldRel` preservation across `adoptWorld`, `storeSlot`, and
  `snapshotWorld`.
- `Stmt.revertBytes`, `Stmt.revert` (custom error), and `Stmt.returnValues` (empty and general,
  including returning `Value.bytes`).
- Entry-level `callAns` wrappers (`callAns_of_stmtEvalsA`, `callAns_of_rejectedValue`)
  and `ResultAgreesA`.
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (Query ExternalRequest OpenWorld CallResponse)

/-! ## Pure expression bridge, `RevertData.fromRawBytes`, and `StorageMap.WF` -/

/-- Any pure `ExprEvals` implies `Expr.evalWithRuntimeByContext = .ok (v, rt')`. -/
theorem exprEvals_to_evalWithRuntime {ctx : Context} {rt rt' : Runtime} {e : Expr} {v : Value}
    (h : ExprEvals ctx rt e v rt') :
    e.evalWithRuntimeByContext ctx rt = .ok (v, rt') := by
  unfold Expr.evalWithRuntimeByContext Expr.eval
  rw [h _ (Nat.lt_succ_self _)]
  rfl

/-- `ABI.Contract.encodeRevertData?` on `RevertData.fromRawBytes bs` always returns
    `some (bs.map normByte)` (whether `bs` is empty or non-empty). -/
theorem encodeRevertData_fromRawBytes (P : Contract) (bs : List Byte) :
    ABI.Contract.encodeRevertData? P (RevertData.fromRawBytes bs) = some (bs.map normByte) := by
  unfold RevertData.fromRawBytes
  cases bs with
  | nil => rfl
  | cons b bs =>
      simp only [List.map_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte,
        ABI.Contract.encodeRevertData?, ABI.normalizeBytes,
        SolidCore.Solidity.Shared.External.normalizeBytes]
      rfl

/-- Helper: `u256ToWord u` is always normalized (`norm (u256ToWord u) = u256ToWord u`). -/
private theorem norm_u256ToWord (u : EvmYul.UInt256) :
    SolidCore.Solidity.Shared.norm (u256ToWord u) = u256ToWord u := by
  apply VeritySolidCore.Core.norm_of_lt
  have h := u.toBitVec.isLt
  simpa [u256ToWord, EvmYul.UInt256.toNat] using h

/-- `storageToWordMap T` always satisfies `StorageMap.WF`. -/
theorem storageMapWF_storageToWordMap (T : EvmYul.Storage) :
    StorageMap.WF (storageToWordMap T) := by
  have hfold : ∀ (l : List (EvmYul.UInt256 × EvmYul.UInt256)) (m : StorageMap),
      StorageMap.WF m →
      StorageMap.WF (l.foldl (fun acc kv =>
        StorageMap.insertLoop acc (u256ToWord kv.1) (u256ToWord kv.2)) m) := by
    intro l
    induction l with
    | nil => intro m hm; exact hm
    | cons kv l ih =>
        intro m hm
        apply ih
        intro q hq
        rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hq
        simp only [StorageMap.insertLoop, Std.HashMap.getElem?_insert] at hq
        split at hq
        · rename_i heq
          have hk : q.1 = SolidCore.Solidity.Shared.norm (u256ToWord kv.1) :=
            (beq_iff_eq.mp heq).symm
          have hv : q.2 = SolidCore.Solidity.Shared.norm (u256ToWord kv.2) :=
            (Option.some.inj hq).symm
          rw [hk, hv]
          simp only [norm_u256ToWord, and_self]
        · exact hm q (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hq)
  unfold storageToWordMap
  exact hfold T.toList {} (fun q hq => by simp at hq)

/-- `adoptWorld` always produces a well-formed `storage` map. -/
theorem storageMapWF_adoptWorld (ow : OpenWorld) (ctx : Context) (cs : State) :
    StorageMap.WF (adoptWorld ow ctx cs).storage :=
  storageMapWF_storageToWordMap _

/-- `adoptWorld` always produces a well-formed `transient` map. -/
theorem transientMapWF_adoptWorld (ow : OpenWorld) (ctx : Context) (cs : State) :
    StorageMap.WF (adoptWorld ow ctx cs).transient :=
  storageMapWF_storageToWordMap _

/-- `State.storeSlot` preserves `StorageMap.WF`. -/
theorem storageMapWF_storeSlot {cs : State} (hWF : StorageMap.WF cs.storage) (slot val : Word) :
    StorageMap.WF (cs.storeSlot slot val).storage := by
  intro p hp
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
  simp only [State.storeSlot, StorageMap.insertLoop, Std.HashMap.getElem?_insert] at hp
  split at hp
  · rename_i heq
    have hk : p.1 = SolidCore.Solidity.Shared.norm slot := (beq_iff_eq.mp heq).symm
    have hv : p.2 = SolidCore.Solidity.Shared.norm val := (Option.some.inj hp).symm
    rw [hk, hv]
    exact ⟨VeritySolidCore.Core.norm_of_lt (VeritySolidCore.Core.norm_lt slot),
           VeritySolidCore.Core.norm_of_lt (VeritySolidCore.Core.norm_lt val)⟩
  · exact hWF p (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hp)

/-- Combined `StorageAgrees` and `StorageMap.WF` after `adoptWorld`. -/
theorem storageAgrees_and_wf_adoptWorld {w : Verity.ContractState} {ow : OpenWorld}
    {ctx : Context} {cs : State} (hrel : WorldRel ctx.self w ow) :
    StorageAgrees w (adoptWorld ow ctx cs) ∧ StorageMap.WF (adoptWorld ow ctx cs).storage :=
  ⟨storageAgrees_adoptWorld hrel, storageMapWF_adoptWorld ow ctx cs⟩

/-- Re-establishing `WorldRel` on `snapshotWorld ctx cs` after local storage mutations on top
    of an adopted `OpenWorld` `ow` whose account code matches `w`. -/
theorem worldRel_snapshotWorld_adopted {w : Verity.ContractState} {ow : OpenWorld}
    {ctx : Context} {cs : State}
    (henv : cs.envWorld? = some ow) (hmut : cs.worldMutatedSinceAdoption = true)
    (hS : StorageAgrees w cs) (hWF : StorageMap.WF cs.storage)
    (hcode : ∀ a : Nat, a < 2 ^ 160 →
      (((ow.accounts.get? (wordToAddress a)).getD default).codeBytes.data.toList.map UInt8.toNat) =
        (w.accountWorld (Verity.Core.Address.ofNat a)).code.map Fin.val) :
    WorldRel ctx.self w (snapshotWorld ctx cs) := by
  refine ⟨worldRel_snapshotWorld_self hS (Or.inr hmut) hWF, ?_⟩
  intro a ha
  simp only [snapshotWorld, henv, hmut, ↓reduceIte]
  by_cases heq : wordToAddress a = wordToAddress ctx.self
  · rw [heq, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
    simp only [Option.getD_some, snapshotSelfAccount, State.envAccount?, henv, Option.bind_some]
    cases hget : ow.accounts.get? (wordToAddress ctx.self) with
    | none =>
        have hc := hcode a ha
        rw [heq, hget] at hc
        have h0 : List.map Fin.val (w.accountWorld (Verity.Core.Address.ofNat a)).code = [] := by
          rw [← hc]; rfl
        simpa using h0
    | some acct =>
        have hc := hcode a ha
        rw [heq, hget] at hc
        simpa using hc
  · rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    have hne : compare (wordToAddress ctx.self) (wordToAddress a) ≠ Ordering.eq := by
      intro hc; exact heq (Std.LawfulEqCmp.eq_of_compare hc).symm
    simp only [hne, if_false, ← Std.TreeMap.get?_eq_getElem?]
    exact hcode a ha

/-! ## `Stmt.tryExternalCall` rules under `ans` -/

/-- Helper: `selfDispatchCall` reduces to `emitLowLevelCall` when not self-dispatched. -/
private theorem selfDispatchCall_eq_emit (ctx : Context) (cs : State)
    (kind : LowLevelCallKind) (target : Word) (cd : List Byte) (val : Word) (gas? : Option Word)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false) :
    selfDispatchCall ctx cs kind target cd val gas? =
      emitLowLevelCall ctx cs kind target cd val gas? := by
  unfold selfDispatchCall
  rcases hns with h | h <;> simp [h]

/-- `decodeCallResponse` keeps the response status. -/
@[simp] theorem decodeCallResponse_success (resp : CallResponse) (kind : LowLevelCallKind)
    (target : Word) (cd : List Byte) (val : Word) (gas? : Option Word) :
    (decodeCallResponse resp kind target cd val gas?).success = resp.success := rfl

/-- `decodeCallResponse` keeps the response bytes. -/
@[simp] theorem decodeCallResponse_output (resp : CallResponse) (kind : LowLevelCallKind)
    (target : Word) (cd : List Byte) (val : Word) (gas? : Option Word) :
    (decodeCallResponse resp kind target cd val gas?).output = byteArrayToBytes resp.returnData :=
  rfl

/-- Helper: `norm 0 = 0`. -/
private theorem norm_zero' : SolidCore.Solidity.Shared.norm 0 = 0 := by decide

/-- Helper: the self-dispatch / empty-code guard of `Stmt.tryExternalCall` is `false`. -/
private theorem tryCall_guard_false {ctx : Context} {rt₃ : Runtime} {kind : LowLevelCallKind}
    {target : Word} {checkCode : Bool}
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true) :
    ((selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) &&
      ctx.construction || !(selfDispatchKindOk kind && wordEq target ctx.self &&
        ctx.selfDispatch?.isSome) && checkCode && !(rt₃.state.envAccountHasCode ctx target)) =
      false := by
  have hsd : (selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) =
      false := by rcases hns with h | h <;> simp [h]
  rcases hcode with hc | hc <;> simp [hsd, hc]

/-- `Stmt.tryExternalCall` reverts with `RevertData.empty` when `checkTargetCode = true`,
    the call is not self-dispatched, and `envAccountHasCode` is `false`. -/
theorem stmtEvalsA_tryExternalCall_noCode {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : Expr} {target val : Word} {cv : Value} {cd : List Byte}
    {returns : List BindingDecl} {cleanups : List AbiCleanup} {successBody : Stmt}
    {catches : List TryCatchClause}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word val, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hno : rt₃.state.envAccountHasCode ctx target = false) :
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false true
        returns cleanups successBody catches)
      (.reverted rt₃ RevertData.empty) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  have hsd : (selfDispatchKindOk kind && wordEq target ctx.self && ctx.selfDispatch?.isSome) =
      false := by rcases hns with h | h <;> simp [h]
  simp only [hT, hV, hC, hcd, Value.expectWord, htn, norm_zero', hsd, hno, Bool.false_and, Bool.not_false,
    Bool.true_and, Bool.or_true, if_true]
  rfl

/-- `Stmt.tryExternalCall` (void, `returns = []`, `successBody = Stmt.skip`) when code check passes
    and `ans` returns `success = true`. -/
theorem stmtEvalsA_tryExternalCall_void_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : Expr} {target val : Word} {cv : Value} {cd : List Byte}
    {checkCode : Bool} {catches : List TryCatchClause}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word val, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true)
    (hval : val = 0)
    (hsucc : (ans (scCallQuery ctx rt₃ kind target cd)).success = true) :
    let resp := ans (scCallQuery ctx rt₃ kind target cd)
    let rt' := ({ rt₃ with state := adoptWorld resp.postWorld ctx rt₃.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp kind target cd 0 none)))
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false checkCode
        [] [] Stmt.skip catches)
      (.normal rt') := by
  subst hval
  refine ⟨2, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Stmt.eval]
  have hguard := tryCall_guard_false (kind := kind) hns hcode
  simp only [hT, hV, hC, hcd, Value.expectWord, htn, norm_zero', hguard, Bool.false_eq_true, if_false,
    selfDispatchCall_eq_emit ctx rt₃.state kind target cd 0 none hns, emitLowLevelCall]
  change runAns ans (EvmCompiler.Simulation.Interaction.request
    (scCallQuery ctx rt₃ kind target cd) _ >>= _) = _
  rw [runAns_bind]; simp only [runAns]
  simp only [decodeCallResponse, hsucc, if_true, List.map_nil, abiDecodeValuesExcept?,
    abiDecodeValuesWithCleanupsAtExcept?, Ty.listAbiHeadWords?, abiDecodeValuesWithCleanupsAux?,
    AbiCleanups.acceptOrUnspecified, BindingDecl.bindArgs?, bind, Except.bind, pure, Except.pure,
    Stmt.eval, Result.mapRuntime, Runtime.withFrame, Runtime.popScope]
  rfl

/-- `Stmt.tryExternalCall` (typed returns + arbitrary `successBody`) when code check passes,
    `ans` returns `success = true`, and decoding + cleanups + binding succeed. -/
theorem stmtEvalsA_tryExternalCall_typed_ok {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : Expr} {target : Word} {cv : Value} {cd : List Byte}
    {checkCode : Bool} {returns : List BindingDecl} {cleanups : List AbiCleanup}
    {successBody : Stmt} {catches : List TryCatchClause} {decoded : List Value}
    {frame : Frame} {r : Result}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word 0, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true)
    (hsucc : (ans (scCallQuery ctx rt₃ kind target cd)).success = true)
    (hdec : abiDecodeValuesExcept? (returns.map BindingDecl.ty)
      ((byteArrayToBytes (ans (scCallQuery ctx rt₃ kind target cd)).returnData).map normByte) =
      .ok decoded)
    (hcl : AbiCleanups.acceptOrUnspecified cleanups decoded = true)
    (hbind : BindingDecl.bindArgs? returns decoded = some frame)
    (hbody : StmtEvalsA ans table ctx
      (({ rt₃ with state := (adoptWorld (ans (scCallQuery ctx rt₃ kind target cd)).postWorld
          ctx rt₃.state) }.recordExternalInteraction
        (ExternalInteraction.lowLevelCall
          (decodeCallResponse (ans (scCallQuery ctx rt₃ kind target cd)) kind target cd 0 none))).withFrame
        frame)
      successBody r) :
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false checkCode
        returns cleanups successBody catches)
      (r.mapRuntime Runtime.popScope) := by
  obtain ⟨n, hn⟩ := hbody
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  have hguard := tryCall_guard_false (kind := kind) hns hcode
  simp only [hT, hV, hC, hcd, Value.expectWord, htn, norm_zero', hguard, Bool.false_eq_true, if_false,
    selfDispatchCall_eq_emit ctx rt₃.state kind target cd 0 none hns, emitLowLevelCall]
  change runAns ans (EvmCompiler.Simulation.Interaction.request
    (scCallQuery ctx rt₃ kind target cd) _ >>= _) = _
  rw [runAns_bind]; simp only [runAns]
  simp only [decodeCallResponse, hsucc, if_true, hdec, hcl,
    hbind]
  change runAns ans (Stmt.eval k table ctx _ successBody >>= _) = _
  simp only [decodeCallResponse, hsucc] at hn
  rw [runAns_bind, hn k (by omega)]
  rfl

/-- Helper: no clause matches against an empty catch-clause list. -/
theorem findMatch?_nil (raw : List Byte) : TryCatchClause.findMatch? raw [] = none := by
  unfold TryCatchClause.findMatch?
  cases revertClassify raw <;> rfl

/-- `Stmt.tryExternalCall` (with empty `catchClauses`) bubbles raw revert bytes when code check
    passes and `ans` returns `success = false`. -/
theorem stmtEvalsA_tryExternalCall_revert {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ rt₂ rt₃ : Runtime} {kind : LowLevelCallKind}
    {targetExpr calldataExpr valueExpr : Expr} {target : Word} {cv : Value} {cd : List Byte}
    {checkCode : Bool} {returns : List BindingDecl} {cleanups : List AbiCleanup}
    {successBody : Stmt}
    (hT : targetExpr.evalWithRuntimeByContext ctx rt = .ok (Value.word target, rt₁))
    (hV : valueExpr.evalWithRuntimeByContext ctx rt₁ = .ok (Value.word 0, rt₂))
    (hC : calldataExpr.evalWithRuntimeByContext ctx rt₂ = .ok (cv, rt₃))
    (hcd : cv.asBytes? = some cd) (htn : SolidCore.Solidity.Shared.norm target = target)
    (hns : ctx.selfDispatch? = none ∨ wordEq target ctx.self = false)
    (hcode : checkCode = false ∨ rt₃.state.envAccountHasCode ctx target = true)
    (hfail : (ans (scCallQuery ctx rt₃ kind target cd)).success = false) :
    let resp := ans (scCallQuery ctx rt₃ kind target cd)
    let rt' := ({ rt₃ with state := adoptWorld resp.postWorld ctx rt₃.state }.recordExternalInteraction
      (ExternalInteraction.lowLevelCall (decodeCallResponse resp kind target cd 0 none)))
    StmtEvalsA ans table ctx rt
      (Stmt.tryExternalCall kind targetExpr calldataExpr valueExpr none false checkCode
        returns cleanups successBody [])
      (.reverted rt' (RevertData.fromRawBytes ((byteArrayToBytes resp.returnData).map normByte))) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  have hguard := tryCall_guard_false (kind := kind) hns hcode
  simp only [hT, hV, hC, hcd, Value.expectWord, htn, norm_zero', hguard, Bool.false_eq_true, if_false,
    selfDispatchCall_eq_emit ctx rt₃.state kind target cd 0 none hns, emitLowLevelCall]
  change runAns ans (EvmCompiler.Simulation.Interaction.request
    (scCallQuery ctx rt₃ kind target cd) _ >>= _) = _
  rw [runAns_bind]; simp only [runAns]
  simp only [decodeCallResponse, hfail, Bool.false_eq_true, if_false, findMatch?_nil]
  rfl

/-! ## `Stmt.revertBytes`, `Stmt.revert`, and `Stmt.returnValues` rules under `ans` -/

/-- `Stmt.revertBytes` with an `ExprEvalsA` byte expression. -/
theorem stmtEvalsA_revertBytes {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {e : Expr} {v mv : Value} {bs : List Byte}
    (he : ExprEvalsA ans ctx rt e v rt₁)
    (hm : rt₁.materializeForValueUseList ctx [v] = .ok [mv])
    (hbs : mv.asBytes? = some bs) :
    StmtEvalsA ans table ctx rt (Stmt.revertBytes e) (.reverted rt₁ (RevertData.raw bs)) := by
  refine ⟨1, fun m hm' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.eval ctx rt e).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ he.eval]
  simp only [hm, hbs]; rfl

/-- `Stmt.revert name exprs` (custom error) when arguments evaluate and coerce cleanly. -/
theorem stmtEvalsA_revert_custom {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {name : String} {exprs : List Expr} {vs mvs cvs : List Value}
    {decl : ErrorDecl}
    (he : runAns ans (Expr.evalList ctx rt exprs) = .ok (vs, rt₁))
    (hm : rt₁.materializeForValueUseList ctx vs = .ok mvs)
    (hd : ctx.errorDecl? name = some decl)
    (hc : Ty.coerceTupleValues? decl.fields mvs = some cvs) :
    StmtEvalsA ans table ctx rt (Stmt.revert name exprs)
      (.reverted rt₁ (RevertData.custom name cvs)) := by
  refine ⟨1, fun m hm' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.evalList ctx rt exprs).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ he]
  simp only [hm, hd, hc]; rfl

/-- `Stmt.returnValues []` under any answerer. -/
theorem stmtEvalsA_returnValues_nil (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (rt : Runtime) :
    StmtEvalsA ans table ctx rt (Stmt.returnValues []) (.returned rt []) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]; rfl

/-- `Stmt.returnValues exprs` (general, including returning a single `Value.bytes` expression). -/
theorem stmtEvalsA_returnValues {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {rt rt₁ : Runtime} {exprs : List Expr} {vs : List Value}
    (he : runAns ans (Expr.evalReturnList ctx rt exprs) = .ok (vs, rt₁)) :
    StmtEvalsA ans table ctx rt (Stmt.returnValues exprs) (.returned rt₁ vs) := by
  refine ⟨1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Stmt.eval]
  change runAns ans ((Expr.evalReturnList ctx rt exprs).caught >>= _) = _
  rw [runAns_bind, runAns_caught_ok ans _ _ he]
  rfl

/-! ## Entry-level `callAns` wrappers -/

/-- General answerer-relative result agreement (status, return/revert bytes, post-storage,
    and `StorageMap.WF`). -/
def ResultAgreesA (P : Contract)
    (fr : Compiler.CompilationModel.SolidityImport.Transactions.FrameResult) : Option CallResult → Prop
  | some (.returned cs' []) =>
      fr.success = true ∧ fr.data = [] ∧ StorageAgrees fr.world cs' ∧ StorageMap.WF cs'.storage
  | some (.reverted cs' rd) =>
      fr.success = false ∧
      ABI.Contract.encodeRevertData? P rd = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs' ∧ StorageMap.WF cs'.storage
  | _ => False

/-- Helper: `runAns` commutes with `Functor.map` on `SolI`. -/
theorem runAns_map {α β : Type} (ans : Answerer) (f : α → β) (t : SolI α) :
    runAns ans (f <$> t) = (runAns ans t).map f := by
  induction t with
  | done r => cases r <;> rfl
  | request q k ih =>
      change runAns ans (EvmCompiler.Simulation.Interaction.request q (fun x => f <$> k x)) = _
      simp only [runAns]
      exact ih (ans q)

/-- Entry wrapper: connects `StmtEvalsA` on `cfn.body` to `callAns`. -/
theorem callAns_of_stmtEvalsA {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {cfn : FunctionDef} {cs : State} {args : List Value} {frame : Frame} {r : Result}
    (hval : cfn.acceptsValue ctx.value = true)
    (hframe : cfn.initialFrame? args = some frame)
    (hbody : StmtEvalsA ans table ctx
      { state := { cs with
          selfBalance := SolidCore.Solidity.Shared.addWord
            (SolidCore.Solidity.Shared.Account.balanceAt ctx.accountBalances ctx.self) ctx.value
          worldMutatedSinceAdoption := true }
        locals := [frame] }
      cfn.body r) :
    ∃ n, ∀ m, n ≤ m → callAns m ans table ctx cfn cs args = some (cfn.callBodyResult cs r) := by
  obtain ⟨n, hn⟩ := hbody
  refine ⟨n, fun m hm => ?_⟩
  simp only [callAns, FunctionDef.call, FunctionDef.evalBodyEntry, hval, if_true, hframe,
    Option.map_some, Option.bind_some]
  rw [runAns_map, hn m hm]
  rfl

/-- Entry wrapper when `msg.value` is rejected (`cfn.acceptsValue ctx.value = false`). -/
theorem callAns_of_rejectedValue {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {cfn : FunctionDef} {cs : State} {args : List Value}
    (hval : cfn.acceptsValue ctx.value = false) :
    ∀ m, callAns m ans table ctx cfn cs args = some (.reverted cs RevertData.empty) := by
  intro m
  simp only [callAns, FunctionDef.call, FunctionDef.evalBodyEntry, hval, Bool.false_eq_true,
    if_false, Option.map_some, Option.bind_some]
  rfl

end VeritySolidCore.Direct.Bytes
