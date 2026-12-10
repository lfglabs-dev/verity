import VeritySolidCore.Direct.NamedEntry
import VeritySolidCore.Direct.Bytes.ModCoreEntry
import VeritySolidCore.Direct.Bytes.ExecuteBodyEntry

/-!
# Lifting the request-free body checker after a modifier (`LiftPostBody`)

The direct body checker (`chkStmt` / `chkList`, `CertStmtSound`) proves request-free
`StmtOK` judgments: from any `SRel`-related pair of states, SolidCore's statement evaluates
(`StmtEvals`, no external request) and its outcome is `OutRel`-related to the model slice's.

After an `AccessManaged`-style modifier the two sides meet again at a *mid* pair of states
(the model state after the modifier slice, SolidCore's runtime after `_checkCanCall`). This
file

* builds the entry `SRel` at that mid pair (`midSRel`): the parameters are still linked, the
  storage agrees, the model has emitted no event yet, and SolidCore's immutables and log series
  at the mid point are taken as the relation's entry values;
* turns the post-modifier body's `StmtOK` judgment, followed by the model's trailing `stop`,
  into the external-environment entry agreement `ResultAgreesE` (status, return/revert bytes,
  and `StorageAgrees`) of the whole call, through the three scopes the modifier wraps around
  the body (`postBody_agrees`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-- External-environment result agreement: status, return/revert bytes, and post-storage
    (`StorageAgrees`). -/
def ResultAgreesE (P : Contract) (retTys : List Ty)
    (fr : Compiler.CompilationModel.SolidityImport.Transactions.FrameResult) :
    Option CallResult → Prop
  | some (.returned cs' vs) =>
      fr.success = true ∧
      ABI.encodeValues? retTys vs = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs'
  | some (.reverted cs' rd) =>
      fr.success = false ∧
      ABI.Contract.encodeRevertData? P rd = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs'
  | _ => False

theorem popScope3_runtime_state (r : Result) :
    (popScope3 r).runtime.state = r.runtime.state := by
  cases r <;> rfl

/-- The fall-through result of the post-modifier body, three scopes up. -/
theorem callBodyResult_popScope3_normal {cfn : FunctionDef} {cs : State} {rt : Runtime}
    (hret : cfn.returns = []) :
    cfn.callBodyResult cs (popScope3 (.normal rt)) = .returned rt.state [] := by
  simp [popScope3, Result.mapRuntime, FunctionDef.callBodyResult, FunctionDef.collectReturns,
    hret, collectReturnBindings, collectReturnBindings.collect, Runtime.popScope]

/-- An empty `return;` of the post-modifier body, three scopes up. -/
theorem callBodyResult_popScope3_returned {cfn : FunctionDef} {cs : State} {rt : Runtime}
    (hret : cfn.returns = []) :
    cfn.callBodyResult cs (popScope3 (.returned rt [])) = .returned rt.state [] := by
  simp [popScope3, Result.mapRuntime, FunctionDef.callBodyResult, FunctionDef.collectReturns,
    hret, collectReturnBindings, collectReturnBindings.collect, Runtime.popScope]

/-- A revert of the post-modifier body, three scopes up. -/
theorem callBodyResult_popScope3_reverted {cfn : FunctionDef} {cs : State} {rt : Runtime}
    {rd : RevertData} :
    cfn.callBodyResult cs (popScope3 (.reverted rt rd)) = .reverted cs rd.untagFixedBytes := rfl

/-- **The post-modifier body agrees.** A `StmtOK` judgment for the body (entry mode, void),
    from an `SRel`-related mid pair, gives SolidCore's evaluation of the body and the
    `ResultAgreesE` of the whole call: the model runs the body then `stop`; SolidCore's body
    result is popped out of the modifier's three scopes. -/
theorem postBody_agrees {X : DCtx} {S S' : DScope} {ft : Bool} {ms : List MStmt} {post : SolidCore.Solidity.Source.Stmt}
    {cfn : FunctionDef} {cs : State} {world : Verity.ContractState} {dM : DenoteState}
    {rM : Runtime}
    (hok : StmtOK X S S' ft false (.entry []) ms post) (hR : SRel X S dM dM rM)
    (hret : cfn.returns = []) (hS0 : StorageAgrees world cs) :
    ∃ r, StmtEvals X.table X.ctx rM post r ∧ ∃ fr,
      finishFrame (beginTransaction world)
        (execStmtList X.oracle X.fields dM (ms ++ [.stop])) = .ok fr ∧
      ResultAgreesE X.P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))) := by
  obtain ⟨r, hr, ho⟩ := hok dM dM rM hR
  refine ⟨r, hr, ?_⟩
  rw [execStmtList_append]
  generalize execStmtList X.oracle X.fields dM ms = o at ho
  cases o <;> cases r <;> simp only [OutRel] at ho
  case «continue».normal d' rt' =>
    refine ⟨⟨true, [], d'.world⟩, ?_, ?_⟩
    · show finishFrame _ (execStmtList X.oracle X.fields d' [.stop]) = _
      rw [execStmtList_singleton, exec_stop]; rfl
    · rw [callBodyResult_popScope3_normal hret, hret]
      exact ⟨rfl, rfl, ho.2.1.storage⟩
  case stop.returned d' rt' vs =>
    obtain ⟨hstop, mws, cws, hmw, rfl, hm, hsto, _⟩ := ho
    cases mws <;> cases cws <;> simp only [WordsMatch] at hm
    refine ⟨⟨true, [], d'.world⟩, by simp [finishFrame, hstop, hmw], ?_⟩
    rw [List.map_nil, callBodyResult_popScope3_returned hret, hret]
    exact ⟨rfl, rfl, hsto⟩
  case revertWithData.reverted bytes rt' rd =>
    refine ⟨_, rfl, ?_⟩
    rw [callBodyResult_popScope3_reverted]
    exact ⟨rfl, ho, storageAgrees_begin hS0⟩

/-! ## The `SRel` at the mid pair -/

/-- The mid-point facts the modifier leaves for the body: storage agrees (and is
    well formed on SolidCore's side), the model has emitted no event, its error table and the
    linked parameters are unchanged, and the caller/self words are those of SolidCore's context. -/
structure MidOK (ctx : Context) (errs : List ErrorDef) (ls : List LocalLink) (dM : DenoteState)
    (sM : State) (fr0 : Frame) : Prop where
  storage : StorageAgrees dM.world sM
  wf : StorageMap.WF sM.storage
  events : dM.world.events = []
  errors : dM.errors = errs
  params : ∀ l ∈ ls, Frame.lookup? fr0 l.c = some (l.val (lookupValue dM.bindings l.m)) ∧
    lookupValue dM.bindings l.m < 2 ^ l.bits
  sender : ctx.sender = dM.world.sender.val
  self : ctx.self = dM.world.thisAddress.val

/-- The body's `DCtx` at the mid point: SolidCore's immutables and log series there are the
    relation's entry values; no immutable is read. -/
def midCtx (oracle : DenoteOracle) (fields : List Field) (errs : List ErrorDef) (P : Contract)
    (ctx : Context) (table : FunctionTable) (evs : List EventDef) (sM : State)
    (ut : Bool := false) (cb : Bool := false) : DCtx :=
  ⟨oracle, fields, errs, P, ctx, table, sM.immutables, [], evs, sM.events, ut, cb⟩

/-- Looking a parameter up through the modifier's hoist frames. -/
theorem lookup_hoistLocals {c id1 : Nat} {fr0 : Frame} {x : String} {v : Value}
    (h0 : x ≠ "_sol_hoist_0") (h1 : x ≠ "_sol_hoist_1") (hx : Frame.lookup? fr0 x = some v) :
    LocalEnv.lookup? (ozHoistLocals c id1 fr0) x = some v := by
  simp [ozHoistLocals, LocalEnv.lookup?, Frame.lookup?, Ne.symm h0, Ne.symm h1, hx]

/-- **The entry `SRel` at the mid pair.** -/
theorem midSRel {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {ctx : Context} {table : FunctionTable} {evs : List EventDef}
    {ls : List LocalLink} {dM : DenoteState} {rM : Runtime} {fr0 : Frame} {id1 : Nat}
    {ut cb : Bool}
    (hM : MidOK ctx errs ls dM rM.state fr0)
    (hloc : rM.locals = ozHoistLocals ctx.sender id1 fr0)
    (hnames : ∀ l ∈ ls, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1")
    (hT : ut = true → ctx.blockEnv.timestamp = dM.world.blockTimestamp.val := by intro h; cases h)
    (hCB : cb = true → CleanBoolSlots dM.world := by intro h; cases h)
    (sa : List Nat := []) (hSA : ∀ s ∈ sa, SmallArraySlot dM.world s := by intro _ h; cases h) :
    SRel (midCtx oracle fields errs P ctx table evs rM.state ut cb) { locals := ls, smallArr := sa } dM dM rM := by
  refine ⟨hM.storage, fun l hl => ?_, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), EnvFixed.refl dM, ⟨hM.sender, hM.self, hT⟩, hM.errors,
    by simp [hloc, ozHoistLocals], (fun _ h => by cases h), (fun _ h => by cases h),
    ⟨rfl, fun _ h => by cases h⟩, ?_, (fun _ h => by cases h), hCB, hSA⟩
  · obtain ⟨h1, h2⟩ := hM.params l hl
    obtain ⟨n0, n1⟩ := hnames l hl
    exact ⟨by simp only [Runtime.lookupLocal?, hloc]; exact lookup_hoistLocals n0 n1 h1, h2⟩
  · unfold LogsRel; rw [hM.events]; exact logsAgree_nil _ _ _

end VeritySolidCore.Direct.Bytes
