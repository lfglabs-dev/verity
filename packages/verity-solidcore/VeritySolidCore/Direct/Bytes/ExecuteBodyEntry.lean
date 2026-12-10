import VeritySolidCore.Direct.Bytes.InternalCallBytesA
import VeritySolidCore.Direct.Bytes.FreePtrAlloc
import VeritySolidCore.Direct.Bytes.CalldataCopy

/-!
# Model `executeBody` entry unfolding and top-level `ResultAgreesA` wrappers (`ExecuteBodyEntry`)

Unfolds `Compiler.CompilationModel.SolidityImport.Transactions.executeBody` to `execStmtList` on
its initial `DenoteState`, discharges the entry selector/world/calldata/environment/world-relation
invariants (`st.selector = st.world.selector`, `beginTransaction` preservation), and provides
clean top-level wrappers pairing `executeBody` with `callAns_of_stmtEvalsA` to yield
`ResultAgreesA`.

Note on gas: `executeByteYulMemoryCall` checks only that `byteCallGas = some gas` and that memory
ranges fit within `yulMemoryCallRangeLimit = 2 ^ 32` (no numeric gas lower bound is checked).
-/

namespace VeritySolidCore.Direct.Bytes

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open SolidCore.Solidity.Source
open VeritySolidCore.Core VeritySolidCore.Direct
open EvmCompiler.Simulation (OpenWorld)

/-! ## Initial `DenoteState` built by `executeBody` -/

/-- The initial `DenoteState` constructed by `executeBody`. -/
def entryState (world : Verity.ContractState) (bindings : Env) (errors : List ErrorDef)
    (byteCalls : ByteCallEnvironment) (imm : String → Verity.Core.Uint256) : DenoteState :=
  let initial := beginTransaction world
  { world := initial
    bindings := bindings
    errors := errors
    immutable := imm
    selector := initial.selector
    byteCallAdversary := byteCalls.adversary
    byteCallGas := byteCalls.gas }

/-- `executeBody` unfolds directly to `finishFrame` over `execStmtList` on `entryState`. -/
theorem executeBody_eq_finishFrame (oracle : DenoteOracle) (fields : List Field)
    (world : Verity.ContractState) (bindings : Env) (body : List Compiler.CompilationModel.Stmt)
    (errors : List ErrorDef) (byteCalls : ByteCallEnvironment)
    (imm : String → Verity.Core.Uint256) :
    executeBody oracle fields world bindings body errors byteCalls imm =
      finishFrame (beginTransaction world)
        (execStmtList oracle fields (entryState world bindings errors byteCalls imm) body) :=
  rfl

/-- R0 discharge: the initial `DenoteState` built by `executeBody` has `selector = world.selector`. -/
theorem entryState_selector (world : Verity.ContractState) (bindings : Env)
    (errors : List ErrorDef) (byteCalls : ByteCallEnvironment)
    (imm : String → Verity.Core.Uint256) :
    (entryState world bindings errors byteCalls imm).selector =
      (entryState world bindings errors byteCalls imm).world.selector :=
  rfl

/-- `beginTransaction` preserves `CalldataAgrees`. -/
theorem calldataAgrees_beginTransaction {world : Verity.ContractState} {ctx : Context}
    (h : CalldataAgrees world ctx) :
    CalldataAgrees (beginTransaction world) ctx :=
  ⟨h.size, h.bytes, h.zeroPast, h.small⟩

/-- `beginTransaction` preserves `EnvAgrees`. -/
theorem envAgrees_beginTransaction {world : Verity.ContractState} {ctx : Context}
    (h : EnvAgrees world ctx) :
    EnvAgrees (beginTransaction world) ctx :=
  ⟨h.sender, h.value, h.self, h.checked⟩

/-- `beginTransaction` preserves `WorldRel`. -/
theorem worldRel_beginTransaction {self : Nat} {world : Verity.ContractState} {ow : OpenWorld}
    (h : WorldRel self world ow) :
    WorldRel self (beginTransaction world) ow := by
  obtain ⟨hs, hc⟩ := h
  exact ⟨hs, hc⟩

/-- `beginTransaction` preserves `CodeChannelAgrees`. -/
theorem codeChannelAgrees_beginTransaction {world : Verity.ContractState}
    (h : CodeChannelAgrees world) :
    CodeChannelAgrees (beginTransaction world) :=
  h

/-! ## `execStmtList` terminal outcomes and `executeBody` results -/

/-- `Stmt.stop` sets `observedStop := true` and terminates with `.stop`. -/
theorem execStmt_stop (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    execStmt oracle fields st .stop = .stop { st with observedStop := true } :=
  rfl

/-- A singleton `[Stmt.stop]` list stops with `observedStop := true`. -/
theorem execStmtList_stop_nil (oracle : DenoteOracle) (fields : List Field) (st : DenoteState) :
    execStmtList oracle fields st [.stop] = .stop { st with observedStop := true } :=
  rfl

/-- A statement returning `.revertWithData bs` aborts the remainder of a statement list. -/
theorem execStmtList_cons_revert {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {s : Compiler.CompilationModel.Stmt} {ss : List Compiler.CompilationModel.Stmt}
    {bs : List UInt8} (hs : execStmt oracle fields st s = .revertWithData bs) :
    execStmtList oracle fields st (s :: ss) = .revertWithData bs := by
  simp [execStmtList, hs]

/-- If `ss₁` reverts with `bs`, then `ss₁ ++ ss₂` reverts with `bs`. -/
theorem execStmtList_append_revert {oracle : DenoteOracle} {fields : List Field} {st : DenoteState}
    {ss₁ ss₂ : List Compiler.CompilationModel.Stmt} {bs : List UInt8}
    (h : execStmtList oracle fields st ss₁ = .revertWithData bs) :
    execStmtList oracle fields st (ss₁ ++ ss₂) = .revertWithData bs := by
  induction ss₁ generalizing st with
  | nil => simp [execStmtList] at h
  | cons s rest ih =>
      simp only [List.cons_append, execStmtList] at h ⊢
      cases hs : execStmt oracle fields st s with
      | «continue» st' => rw [hs] at h; exact ih h
      | «stop» _ => rw [hs] at h; cases h
      | «return» _ _ => rw [hs] at h; cases h
      | revert => rw [hs] at h; cases h
      | revertWithData bs' => rw [hs] at h; exact h

/-- `executeBody` succeeds with empty return bytes when `execStmtList` stops with `observedStop`. -/
theorem executeBody_of_stop {oracle : DenoteOracle} {fields : List Field}
    {world : Verity.ContractState} {bindings : Env} {body : List Compiler.CompilationModel.Stmt}
    {errors : List ErrorDef} {byteCalls : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {final : DenoteState}
    (hex : execStmtList oracle fields (entryState world bindings errors byteCalls imm) body =
      .stop final)
    (hstop : final.observedStop = true) :
    executeBody oracle fields world bindings body errors byteCalls imm =
      .ok ⟨true, [], final.world⟩ := by
  rw [executeBody_eq_finishFrame, hex]
  simp [finishFrame, hstop]

/-- `executeBody` succeeds with `wordBytes value` when `execStmtList` returns `value`. -/
theorem executeBody_of_return {oracle : DenoteOracle} {fields : List Field}
    {world : Verity.ContractState} {bindings : Env} {body : List Compiler.CompilationModel.Stmt}
    {errors : List ErrorDef} {byteCalls : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {val : Nat} {final : DenoteState}
    (hex : execStmtList oracle fields (entryState world bindings errors byteCalls imm) body =
      .return val final) :
    executeBody oracle fields world bindings body errors byteCalls imm =
      .ok ⟨true, wordBytes val, final.world⟩ := by
  rw [executeBody_eq_finishFrame, hex]; rfl

/-- `executeBody` rolls back to `beginTransaction world` with exact bytes on `.revertWithData`. -/
theorem executeBody_of_revertWithData {oracle : DenoteOracle} {fields : List Field}
    {world : Verity.ContractState} {bindings : Env} {body : List Compiler.CompilationModel.Stmt}
    {errors : List ErrorDef} {byteCalls : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {bs : List UInt8}
    (hex : execStmtList oracle fields (entryState world bindings errors byteCalls imm) body =
      .revertWithData bs) :
    executeBody oracle fields world bindings body errors byteCalls imm =
      .ok ⟨false, bs, beginTransaction world⟩ := by
  rw [executeBody_eq_finishFrame, hex]; rfl

/-! ## Top-level composition wrappers (`executeBody` + `callAns_of_stmtEvalsA` → `ResultAgreesA`) -/

/-- Entry runtime built by `FunctionDef.evalBodyEntry`. -/
def entryRuntime (ctx : Context) (cs : State) (frame : Frame) : Runtime :=
  { state := { cs with
      selfBalance := SolidCore.Solidity.Shared.addWord
        (SolidCore.Solidity.Shared.Account.balanceAt ctx.accountBalances ctx.self) ctx.value
      worldMutatedSinceAdoption := true }
    locals := [frame] }

/-- Top-level void-return agreement: model stops with `observedStop = true` and SolidCore finishes
    normally with `cfn.returns = []`, matching storage and `StorageMap.WF`. -/
theorem resultAgreesA_of_stop_normal {oracle : DenoteOracle} {fields : List Field}
    {errors : List ErrorDef} {body : List Compiler.CompilationModel.Stmt}
    {P : Contract} {cfn : FunctionDef} {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {imm : String → Verity.Core.Uint256}
    {ctx : Context} {cs : State} {args : List Value} {frame : Frame}
    {ans : Answerer} {final : DenoteState} {r : Runtime}
    (hval : cfn.acceptsValue ctx.value = true)
    (hframe : cfn.initialFrame? args = some frame)
    (hret : cfn.returns = [])
    (hmod : execStmtList oracle fields (entryState world bindings errors byteCalls imm) body =
      .stop final)
    (hstop : final.observedStop = true)
    (hsc : StmtEvalsA ans P.table ctx (entryRuntime ctx cs frame) cfn.body (.normal r))
    (hS : StorageAgrees final.world r.state)
    (hWF : StorageMap.WF r.state.storage) :
    ∃ fr, executeBody oracle fields world bindings body errors byteCalls imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m → ResultAgreesA P fr (callAns m ans P.table ctx cfn cs args) := by
  refine ⟨⟨true, [], final.world⟩, executeBody_of_stop hmod hstop, ?_⟩
  obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hval hframe hsc
  refine ⟨n, fun m hm => ?_⟩
  rw [hn m hm]
  have hcb : cfn.callBodyResult cs (.normal r) = .returned r.state [] := by
    simp [FunctionDef.callBodyResult, FunctionDef.collectReturns, hret, collectReturnBindings,
      collectReturnBindings.collect]
  rw [hcb]
  exact ⟨rfl, rfl, hS, hWF⟩

/-- Top-level revert agreement: model reverts with `bs` and SolidCore reverts with `rd` whose
    encoded bytes equal `bs.map UInt8.toNat`, preserving initial storage agreement and `WF`. -/
theorem resultAgreesA_of_revert {oracle : DenoteOracle} {fields : List Field}
    {errors : List ErrorDef} {body : List Compiler.CompilationModel.Stmt}
    {P : Contract} {cfn : FunctionDef} {world : Verity.ContractState} {bindings : Env}
    {byteCalls : ByteCallEnvironment} {imm : String → Verity.Core.Uint256}
    {ctx : Context} {cs : State} {args : List Value} {frame : Frame}
    {ans : Answerer} {bs : List UInt8} {r : Runtime} {rd : RevertData}
    (hval : cfn.acceptsValue ctx.value = true)
    (hframe : cfn.initialFrame? args = some frame)
    (hmod : execStmtList oracle fields (entryState world bindings errors byteCalls imm) body =
      .revertWithData bs)
    (hsc : StmtEvalsA ans P.table ctx (entryRuntime ctx cs frame) cfn.body (.reverted r rd))
    (hEnc : ABI.Contract.encodeRevertData? P rd.untagFixedBytes = some (bs.map UInt8.toNat))
    (hS : StorageAgrees world cs)
    (hWF : StorageMap.WF cs.storage) :
    ∃ fr, executeBody oracle fields world bindings body errors byteCalls imm = .ok fr ∧
      ∃ n, ∀ m, n ≤ m → ResultAgreesA P fr (callAns m ans P.table ctx cfn cs args) := by
  refine ⟨⟨false, bs, beginTransaction world⟩, executeBody_of_revertWithData hmod, ?_⟩
  obtain ⟨n, hn⟩ := callAns_of_stmtEvalsA hval hframe hsc
  refine ⟨n, fun m hm => ?_⟩
  rw [hn m hm]
  have hcb : cfn.callBodyResult cs (.reverted r rd) = .reverted cs rd.untagFixedBytes := rfl
  rw [hcb]
  exact ⟨rfl, hEnc, storageAgrees_begin hS, hWF⟩

end VeritySolidCore.Direct.Bytes
