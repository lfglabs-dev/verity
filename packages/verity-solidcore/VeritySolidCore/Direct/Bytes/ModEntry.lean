import VeritySolidCore.Direct.Bytes.LiftPostRet
import VeritySolidCore.Direct.Bytes.CallTransport

/-!
# The `restricted` entry, end to end (`ModEntry`)

A function guarded by OpenZeppelin 5's `restricted` modifier is, on the model side,

```
prologue ++ modifier slice ++ body ++ [stop]
```

and on SolidCore's side `ozModBody cls nMS nMD nCheck post` (`ModCoreEntry`). This file states
what the modifier must give on both sides (`ModAgrees`: both revert with agreeing data, or both
continue to a mid pair satisfying `MidOK`) and composes it with the post-modifier body's
request-free judgment (`LiftPostBody.postBody_agrees`) into the external-environment direct
statement `DirectAgreesE`: for an answerer `ans`, Verity's frame runner and SolidCore's call
under `ans` agree on status, return/revert bytes, and post-storage (`restricted_agrees`).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open Compiler.Proofs.SolidityImport.SolAST.Proofs.ControlFlow
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct

/-- **The answerer-relative direct statement.** Verity's frame runner succeeds, and at every
    large fuel SolidCore's call under the answerer `ans` agrees with it (`ResultAgreesE`). -/
def DirectAgreesE (oracle : DenoteOracle) (fields : List Field) (errors : List ErrorDef)
    (body : List MStmt) (P : Contract) (table : FunctionTable) (cfn : FunctionDef)
    (world : Verity.ContractState) (bindings : Env) (bc : ByteCallEnvironment)
    (imm : String → Verity.Core.Uint256) (ctx : Context) (cs : State) (args : List Value)
    (ans : Answerer) : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errors bc imm = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ResultAgreesE P (cfn.returns.map (·.ty)) fr (callAns m ans table ctx cfn cs args)

/-- `_checkCanCall`'s body returns, from the entry state to `sM`, for every memory layout. -/
def CheckNormal (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (chk : SolidCore.Solidity.Source.Stmt) (rt0 : Runtime) (sM : State) : Prop :=
  ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
    StmtEvalsA ans table { ctx with checked := true }
      { state := rt0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rt0.returnData }
      chk
      (.normal { state := sM, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                 memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' })

/-- `_checkCanCall`'s body reverts with `rd`, for every memory layout. -/
def CheckReverts (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (chk : SolidCore.Solidity.Source.Stmt) (rt0 : Runtime) (sR : State) (rd : RevertData) :
    Prop :=
  ∀ (mem : MemoryMap) (nm nmb : Nat), ∃ mem' nm' nmb' rd',
    StmtEvalsA ans table { ctx with checked := true }
      { state := rt0.state, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
        memory := mem, nextMemory := nm, nextMemoryByte := nmb, returnData := rt0.returnData }
      chk
      (.reverted { state := sR, locals := [ozCheckFrame ctx.sender (ctx.calldata.map normByte)],
                   memory := mem', nextMemory := nm', nextMemoryByte := nmb', returnData := rd' }
        rd)

/-- Environment-relative post-modifier invariants needed to continue with `StCA` external calls. -/
structure MidExtOK (ctx : Context) (d1 dM : DenoteState) (sM : State) : Prop where
  wr : WorldRel ctx.self dM.world (snapshotWorld ctx sM)
  envSome : sM.envWorld?.isSome = true
  adv : dM.byteCallAdversary = d1.byteCallAdversary
  gasEq : dM.byteCallGas = d1.byteCallGas
  coh : Compiler.CompilationModel.PhysicalMemory.Coherent dM.world
  fmp : 128 ≤ (dM.world.memory 64).val ∧ (dM.world.memory 64).val ≤ yulMemoryCallRangeLimit
  codeStep : ∀ A : ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey,
    d1.byteCallAdversary = some A →
    (∀ req W, (∀ b, (W.accountWorld b).code.length < 2 ^ 256) →
      ∀ a, (((A.respond req W).commit W).accountWorld a).code.length < 2 ^ 256) →
    (∀ b, (d1.world.accountWorld b).code.length < 2 ^ 256) →
    ∀ a, (dM.world.accountWorld a).code.length < 2 ^ 256

/-- **What the modifier gives.** From the model state `d1` after the entry prologue and
    SolidCore's entry runtime `rt0`: either the model slice reverts with bytes that SolidCore's
    `_checkCanCall` revert datum encodes to, or the slice continues to a mid state `dM`
    and `_checkCanCall` returns in a state `sM` with `MidOK` and `MidExtOK`. -/
def ModAgrees (oracle : DenoteOracle) (fields : List Field) (errs : List ErrorDef) (P : Contract)
    (ans : Answerer) (table : FunctionTable) (ctx : Context) (chk : SolidCore.Solidity.Source.Stmt)
    (sl : List MStmt) (ls : List LocalLink) (d1 : DenoteState) (rt0 : Runtime) (fr0 : Frame) :
    Prop :=
  (∃ bs rd sR, execStmtList oracle fields d1 sl = .revertWithData bs ∧
    ABI.Contract.encodeRevertData? P rd.untagFixedBytes = some (bs.map UInt8.toNat) ∧
    CheckReverts ans table ctx chk rt0 sR rd) ∨
  (∃ dM sM, execStmtList oracle fields d1 sl = .continue dM ∧ MidOK ctx errs ls dM sM fr0 ∧
    MidExtOK ctx d1 dM sM ∧ dM.world.blockTimestamp = d1.world.blockTimestamp ∧
    CheckNormal ans table ctx chk rt0 sM)

/-- `ozModBody_normal` with the mid runtime exposed: the post statement may evaluate to a
    result that depends on SolidCore's mid runtime. -/
theorem ozModBody_normal_ex {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck) {rt0 : Runtime} {fr0 : Frame}
    {cls : List SolidCore.Solidity.Source.Stmt} {post : SolidCore.Solidity.Source.Stmt}
    {stMid : State} (hL : rt0.locals = [fr0])
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx rt0.pushScope s (.normal rt0.pushScope))
    (hcheck : CheckNormal ans table ctx T.fnCheck.body rt0 stMid) :
    ∃ rMid : Runtime, rMid.state = stMid ∧
      (∃ id1, rMid.locals = ozHoistLocals ctx.sender id1 fr0) ∧
      ∀ r, StmtEvalsA ans table ctx rMid post r →
        StmtEvalsA ans table ctx rt0 (ozModBody cls nMS nMD nCheck post) (popScope3 r) := by
  have hL3 : (rt0.pushScope.pushScope.pushScope).locals = [] :: [[], [], fr0] := by
    simp [Runtime.pushScope, hL]
  obtain ⟨rH, hst, hrd, ⟨id1, hloc, hmem⟩, hk⟩ := ozMod_hoists (ans := ans) (ctx := ctx) T hL3
  obtain ⟨rMid, hcc, hmid, hlocM⟩ := ozCC_block_normal T hloc hmem
    (by rw [hst, hrd]; exact hcheck)
  refine ⟨rMid, hmid, ⟨id1, by rw [hlocM, hloc]; rfl⟩, fun r hr => ?_⟩
  have hsplit : ozModStmts nMS nMD nCheck ++ [post] =
      (ozModStmts nMS nMD nCheck).take 4 ++ [ozCCBlock nCheck, post] := rfl
  have hin : StmtListEvalsA ans table ctx rt0.pushScope.pushScope.pushScope
      (ozModStmts nMS nMD nCheck ++ [post]) r := by
    rw [hsplit]; exact hk _ _ (stmtListEvalsA_cons_normal hcc (stmtListEvalsA_singleton hr))
  have hb1 := stmtEvalsA_block hin
  have hb2 := stmtEvalsA_block (stmtListEvalsA_singleton hb1)
  exact stmtEvalsA_block (stmtListEvalsA_cleanups hcls (stmtListEvalsA_singleton hb2))

/-! ## Parameter re-cleanups -/

/-- A parameter re-cleanup SolidCore emits before the modifier: `skip`, or
    `x := uintCleanup n x` of a parameter linked at width `≤ n`. -/
def cleanOKB (ls : List LocalLink) : SolidCore.Solidity.Source.Stmt → Bool
  | .skip => true
  | .assign (.var x) (.castOp .uintCleanup n (.var y)) =>
      x == y && decide (0 < n) && decide (n ≤ 256) &&
        ls.any (fun l => l.c == x && !l.fb32 && decide (l.bits ≤ n))
  | _ => false

/-- An accepted re-cleanup leaves the runtime unchanged, on any runtime that links the
    parameters. -/
theorem cleanOKB_noop {ans : Answerer} {table : FunctionTable} {ctx : Context}
    {ls : List LocalLink} {rt : Runtime} {bs : Env}
    (hloc : ∀ l ∈ ls, rt.lookupLocal? l.c = some (l.val (lookupValue bs l.m)) ∧
      lookupValue bs l.m < 2 ^ l.bits) :
    ∀ {s : SolidCore.Solidity.Source.Stmt}, cleanOKB ls s = true →
      StmtEvalsA ans table ctx rt s (.normal rt)
  | .skip, _ => stmtEvalsA_skip ans table ctx rt
  | .assign (.var x) (.castOp .uintCleanup n (.var y)), h => by
      simp only [cleanOKB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨rfl, h0⟩, hn⟩, l, hl, ⟨⟨hc, hfb⟩, hb⟩⟩ := h
      obtain ⟨hlk, hv⟩ := hloc l hl
      simp only [LocalLink.val, hfb, Bool.false_eq_true, ↓reduceIte, hc] at hlk
      exact stmtEvals_to_A ans (stmtEvals_selfCleanupN h0 hn (pow_mono_lt hv hb) hlk)

/-! ## The composition -/

/-- **The `restricted` entry agrees.** The prologue runs, the modifier agrees (`ModAgrees`),
    and the post-modifier body has a request-free judgment from the mid pair: the whole
    function agrees under the answerer. -/
theorem restricted_agrees {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {table : FunctionTable} {ctx : Context} {evs : List EventDef}
    {ans : Answerer} {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck)
    {pro sl ms : List MStmt} {cls : List SolidCore.Solidity.Source.Stmt}
    {post : SolidCore.Solidity.Source.Stmt} {cfn : FunctionDef} {ls : List LocalLink}
    {S' : DScope} {ft : Bool} {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State}
    {args : List Value} {frame : Frame} {d1 : DenoteState} {ut : Bool} {sa : List Nat}
    (hpro : execStmtList oracle fields (initState errs world bindings bc imm) pro = .continue d1)
    (hbody : cfn.body = ozModBody cls nMS nMD nCheck post)
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx (entryRuntime ctx cs frame).pushScope s
      (.normal (entryRuntime ctx cs frame).pushScope))
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hret : cfn.returns = [])
    (hmod : ModAgrees oracle fields errs P ans table ctx T.fnCheck.body sl ls d1
      (entryRuntime ctx cs frame) frame)
    (hok : ∀ sM : State,
      StmtOK (midCtx oracle fields errs P ctx table evs sM ut) { locals := ls, smallArr := sa } S' ft false
        (.entry []) ms post)
    (hnames : ∀ l ∈ ls, l.c ≠ "_sol_hoist_0" ∧ l.c ≠ "_sol_hoist_1")
    (hS : StorageAgrees world cs)
    (hT : ut = true → ctx.blockEnv.timestamp = d1.world.blockTimestamp.val := by intro h; cases h)
    (hSA : ∀ dM, execStmtList oracle fields d1 sl = .continue dM →
      ∀ s ∈ sa, SmallArraySlot dM.world s := by intro _ _ _ h; cases h) :
    DirectAgreesE oracle fields errs (pro ++ (sl ++ (ms ++ [.stop]))) P table cfn world bindings
      bc imm ctx cs args ans := by
  rcases hmod with ⟨bs, rd, sR, hsl, henc, hchk⟩ | ⟨dM, sM, hsl, hM, _, hts, hchk⟩
  · obtain ⟨rR, _, hsc⟩ := ozModBody_reverted T (post := post) rfl hcls hchk
    refine ⟨⟨false, bs, beginTransaction world⟩, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_revert hsl]
      rfl
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hsc)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact ⟨rfl, henc, storageAgrees_begin hS⟩⟩
  · obtain ⟨rM, hst, ⟨id1, hloc⟩, hk⟩ := ozModBody_normal_ex T (post := post) (cls := cls) rfl
      hcls hchk
    subst hst
    have hR := midSRel (oracle := oracle) (fields := fields) (P := P) (table := table)
      (evs := evs) (ut := ut) (cb := false) hM hloc hnames (fun ht => by rw [hts]; exact hT ht)
      (fun h => by cases h) sa (hSA dM hsl)
    obtain ⟨r, hr, fr, hfin, hres⟩ := postBody_agrees (hok rM.state) hR hret hS
    refine ⟨fr, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_continue _ hsl]
      exact hfin
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hk r (stmtEvals_to_A ans hr))
      exact ⟨n, fun m hm => by rw [hn m hm]; exact hres⟩

/-- **Generic `restricted` entry composition** (void, named returns, or captured `returnValues`). -/
theorem restricted_agrees_post {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {table : FunctionTable} {ctx : Context}
    {ans : Answerer} {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck)
    {pro sl tail : List MStmt} {cls : List SolidCore.Solidity.Source.Stmt}
    {post : SolidCore.Solidity.Source.Stmt} {cfn : FunctionDef} {ls : List LocalLink}
    {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State}
    {args : List Value} {frame : Frame} {d1 : DenoteState}
    (hpro : execStmtList oracle fields (initState errs world bindings bc imm) pro = .continue d1)
    (hbody : cfn.body = ozModBody cls nMS nMD nCheck post)
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx (entryRuntime ctx cs frame).pushScope s
      (.normal (entryRuntime ctx cs frame).pushScope))
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hmod : ModAgrees oracle fields errs P ans table ctx T.fnCheck.body sl ls d1
      (entryRuntime ctx cs frame) frame)
    (hpost : ∀ dM rM id1, execStmtList oracle fields d1 sl = .continue dM →
      MidOK ctx errs ls dM rM.state frame →
      dM.world.blockTimestamp = d1.world.blockTimestamp →
      rM.locals = ozHoistLocals ctx.sender id1 frame →
      ∃ r, StmtEvals table ctx rM post r ∧ ∃ fr,
        finishFrame (beginTransaction world) (execStmtList oracle fields dM tail) = .ok fr ∧
        ResultAgreesE P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))))
    (hS : StorageAgrees world cs) :
    DirectAgreesE oracle fields errs (pro ++ (sl ++ tail)) P table cfn world bindings
      bc imm ctx cs args ans := by
  rcases hmod with ⟨bs, rd, sR, hsl, henc, hchk⟩ | ⟨dM, sM, hsl, hM, _, hts, hchk⟩
  · obtain ⟨rR, _, hsc⟩ := ozModBody_reverted T (post := post) rfl hcls hchk
    refine ⟨⟨false, bs, beginTransaction world⟩, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_revert hsl]
      rfl
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hsc)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact ⟨rfl, henc, storageAgrees_begin hS⟩⟩
  · obtain ⟨rM, hst, ⟨id1, hloc⟩, hk⟩ := ozModBody_normal_ex T (post := post) (cls := cls) rfl
      hcls hchk
    subst hst
    obtain ⟨r, hr, fr, hfin, hres⟩ := hpost dM rM id1 hsl hM hts hloc
    refine ⟨fr, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_continue _ hsl]
      exact hfin
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hk r (stmtEvals_to_A ans hr))
      exact ⟨n, fun m hm => by rw [hn m hm]; exact hres⟩

/-- **Environment-relative `restricted` entry composition**: like `restricted_agrees_post`,
    but the post-modifier body may perform external calls under `ans` (`StmtEvalsA`) and
    receives `MidExtOK` at the mid pair. -/
theorem restricted_agrees_postE {oracle : DenoteOracle} {fields : List Field} {errs : List ErrorDef}
    {P : Contract} {table : FunctionTable} {ctx : Context}
    {ans : Answerer} {nMS nMD nCheck : String} (T : OzModTable table nMS nMD nCheck)
    {pro sl tail : List MStmt} {cls : List SolidCore.Solidity.Source.Stmt}
    {post : SolidCore.Solidity.Source.Stmt} {cfn : FunctionDef} {ls : List LocalLink}
    {world : Verity.ContractState} {bindings : Env}
    {bc : ByteCallEnvironment} {imm : String → Verity.Core.Uint256} {cs : State}
    {args : List Value} {frame : Frame} {d1 : DenoteState}
    (hpro : execStmtList oracle fields (initState errs world bindings bc imm) pro = .continue d1)
    (hbody : cfn.body = ozModBody cls nMS nMD nCheck post)
    (hcls : ∀ s ∈ cls, StmtEvalsA ans table ctx (entryRuntime ctx cs frame).pushScope s
      (.normal (entryRuntime ctx cs frame).pushScope))
    (hAcc : cfn.acceptsValue ctx.value = true) (hFrame : cfn.initialFrame? args = some frame)
    (hmod : ModAgrees oracle fields errs P ans table ctx T.fnCheck.body sl ls d1
      (entryRuntime ctx cs frame) frame)
    (hpost : ∀ dM rM id1, execStmtList oracle fields d1 sl = .continue dM →
      MidOK ctx errs ls dM rM.state frame → MidExtOK ctx d1 dM rM.state →
      dM.world.blockTimestamp = d1.world.blockTimestamp →
      rM.locals = ozHoistLocals ctx.sender id1 frame →
      ∃ r, StmtEvalsA ans table ctx rM post r ∧ ∃ fr,
        finishFrame (beginTransaction world) (execStmtList oracle fields dM tail) = .ok fr ∧
        ResultAgreesE P (cfn.returns.map (·.ty)) fr (some (cfn.callBodyResult cs (popScope3 r))))
    (hS : StorageAgrees world cs) :
    DirectAgreesE oracle fields errs (pro ++ (sl ++ tail)) P table cfn world bindings
      bc imm ctx cs args ans := by
  rcases hmod with ⟨bs, rd, sR, hsl, henc, hchk⟩ | ⟨dM, sM, hsl, hM, hExt, hts, hchk⟩
  · obtain ⟨rR, _, hsc⟩ := ozModBody_reverted T (post := post) rfl hcls hchk
    refine ⟨⟨false, bs, beginTransaction world⟩, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_revert hsl]
      rfl
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hsc)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact ⟨rfl, henc, storageAgrees_begin hS⟩⟩
  · obtain ⟨rM, hst, ⟨id1, hloc⟩, hk⟩ := ozModBody_normal_ex T (post := post) (cls := cls) rfl
      hcls hchk
    subst hst
    obtain ⟨r, hr, fr, hfin, hres⟩ := hpost dM rM id1 hsl hM hExt hts hloc
    refine ⟨fr, ?_, ?_⟩
    · rw [executeBody_eq, execStmtList_append_continue _ hpro, execStmtList_append_continue _ hsl]
      exact hfin
    · obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hAcc hFrame (hbody ▸ hk r hr)
      exact ⟨n, fun m hm => by rw [hn m hm]; exact hres⟩

end VeritySolidCore.Direct.Bytes
