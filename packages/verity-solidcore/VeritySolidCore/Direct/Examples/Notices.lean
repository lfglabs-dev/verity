import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.EventEncoding
import VeritySolidCore.Direct.Examples.ImportedNoticesCore
import Contracts.SolidityImportSmoke.SolAstCert.Notices

/-!
# Events and exits, by the direct checker

`Contracts/SolidityImportSmoke/SolAstCert/Notices.sol`, imported by the real `solidity_import`
macro (`noticesImp.model`); the SolidCore functions are SolidCore's lowering
(`ImportedNoticesCore`, `#guard`-checked against its front end). Every certificate is produced
by the untrusted generator `genFn` and checked by `decide +kernel`.

* `move(to, amount)`: `emit Moved(msg.sender, to, amount)`: two indexed `address` topics (the
  model masks `msg.sender` and `to`; SolidCore emits `caller` and the parameter).
* `flag(epoch)`: `emit Flagged(epoch > 5, epoch)`: a `bool` from a comparison and a `uint64`,
  both non-indexed (data words).
* `tag(t, value)`: `emit Tagged(t, value)` with an indexed `uint8`.
* `add(amount)`: a checked storage write (`Panic(0x11)` on overflow) then an event; on revert
  both sides drop the logs (rollback).
* `approve(spender, value)`: the shape of the ERC-20 `_approve(owner, spender, value, true)`:
  a `bool` callee parameter, a custom error with a literal argument, a nested-mapping write
  through an ERC-7201 root, a conditional event.
* `nothing()`: `revert()`; `needs(a)`: `require(a > 1, "too small")`; `never()`:
  `revert("nope")`; `sure(a)`: `assert(a != 3)` (`Panic(0x01)`).
-/

namespace VeritySolidCore.Direct.Examples.Notices

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedNoticesCore
open Contracts.SolidityImportSmoke.SolAstCert.Notices

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((noticesImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields noticesImp.model) noticesImp.model.errors core
  core.table noticesImp.model.events true none

/-- The generated certificate of a function. -/
def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)

theorem move_gen : chkFn st (cert "move") (body "move") (coreFn "move") = true := by
  decide +kernel
theorem flag_gen : chkFn st (cert "flag") (body "flag") (coreFn "flag") = true := by
  decide +kernel
theorem tag_gen : chkFn st (cert "tag") (body "tag") (coreFn "tag") = true := by
  decide +kernel
theorem add_gen : chkFn st (cert "add") (body "add") (coreFn "add") = true := by
  decide +kernel
theorem nothing_gen : chkFn st (cert "nothing") (body "nothing") (coreFn "nothing") = true := by
  decide +kernel
theorem needs_gen : chkFn st (cert "needs") (body "needs") (coreFn "needs") = true := by
  decide +kernel
theorem never_gen : chkFn st (cert "never") (body "never") (coreFn "never") = true := by
  decide +kernel
theorem sure_gen : chkFn st (cert "sure") (body "sure") (coreFn "sure") = true := by
  decide +kernel
/-- `approve(spender, value)`: a `bool` callee parameter from the literal `true`, a custom error
    with a literal argument, a nested-mapping write and a conditional event. -/
theorem approve_gen :
    chkFn st (cert "approve") (body "approve") (coreFn "approve") = true := by
  decide +kernel

/-! ## The `Moved` event: declarations and the Keccak fact -/

/-- SolidCore's topic of `Moved(address,address,uint256)`, as its front end computed it. -/
def movedTopic : Nat :=
  25495841508495438250197387673225894058854127757101326396379670462747434945

/-- SolidCore's declaration of `Moved`. -/
def movedDecl : SolidCore.Solidity.Source.EventDecl :=
  { name := "Moved", indexedCount := 2, topic? := some movedTopic,
    fields := [{ ty := .address, indexed := true }, { ty := .address, indexed := true },
      { ty := .uint256, indexed := false }] }

theorem moved_core : core.eventDecls.find? (·.name == "Moved") = some movedDecl := rfl

/-- The model's declaration of `Moved`. -/
def movedDef : EventDef := (st.evs.find? (·.name == "Moved")).getD ⟨"", []⟩

theorem moved_model : st.evs.find? (·.name == "Moved") = some movedDef := rfl
theorem moved_bits : evFieldsBits movedDef.params movedDecl.fields = some [160, 160, 256] := by
  decide +kernel
theorem moved_sig : eventSignature movedDef = "Moved(address,address,uint256)" := by
  decide +kernel

/-- `EventOK` for `Moved`, from the context's event table and the Keccak fact. -/
theorem moved_ok {oracle : DenoteOracle} {ctx : Context} (hEvD : ctx.eventDecls = core.eventDecls)
    (hTopic : EventTopicAgrees oracle "Moved(address,address,uint256)" movedTopic) :
    EventOK (DCtx.mk oracle st.fields st.errs st.P ctx st.table {} [] st.evs [] false false) "Moved"
      [160, 160, 256] := by
  refine eventOK_of_decl (decl := movedDecl) (t := movedTopic) ?_ moved_model moved_bits rfl
    (moved_sig ▸ hTopic)
  show ctx.eventDecls.find? _ = _
  rw [hEvD]; exact moved_core

theorem move_params :
    (cert "move").params.map (fun l => (l.m, l.bits)) = [("to", 160), ("amount", 256)] := by
  decide +kernel
theorem move_events : (cert "move").assume.events = [("Moved", [160, 160, 256])] := by
  decide +kernel
theorem move_noErrors : (cert "move").assume.errors.isEmpty = true := by decide +kernel
theorem move_noReverts : (cert "move").assume.reverts = false := by decide +kernel
theorem move_noImms : (cert "move").assume.imms.isEmpty = true := by decide +kernel

/-- **`move(to, amount)`**, direct: both sides succeed, leave storage unchanged and emit the
    same log (topic 0 the event's Keccak, then `msg.sender` and `to`; data `amount`). -/
theorem notices_move_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {t a : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hb : lookupValue bindings "to" = t) (ht : t < 2 ^ 160)
    (hb' : lookupValue bindings "amount" = a) (ha : a < 2 ^ 256)
    (hcd : world.calldata[0]? = some t ∧ world.calldata[1]? = some a)
    (hEvD : ctx.eventDecls = core.eventDecls)
    (hTopic : EventTopicAgrees oracle "Moved(address,address,uint256)" movedTopic) :
    DirectAgrees oracle (effectiveFields noticesImp.model) noticesImp.model.errors
      noticesImp.model.events (body "move")
      core core.table (coreFn "move") world bindings bc imm ctx cs [Value.word t, Value.word a] :=
  directCert_sound (ws := [t, a]) move_gen hS hEnv hV0 hL
    (move_params ▸ ⟨hb, ht, hb', ha, trivial⟩)
    (fun i hi => by
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · exact hcd.1
      · exact hcd.2)
    (fun h => absurd h (by decide +kernel)) (forall_mem_of_isEmpty move_noErrors)
    (fun h => absurd h (by rw [move_noReverts]; decide)) (forall_mem_of_isEmpty move_noImms)
    (by rw [move_events]; intro e he; rw [List.mem_singleton] at he; subst he
        exact moved_ok hEvD hTopic)

/-! ## Mutants: the checker rejects them -/

open Compiler.CompilationModel (Expr Stmt) in
/-- The model emits `Moved(to, msg.sender, amount)`: the two topics swapped. -/
theorem mutant_swapped_args_rejected :
    chkFn st (cert "move") ((body "move").set 3 (.emit "Moved"
      [.localVar "_verity_slice_tmp_1", .localVar "_verity_slice_tmp_0", .param "amount"]))
      (coreFn "move") = false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- The model emits another event (`Tagged`) with the same arguments. -/
theorem mutant_other_event_rejected :
    chkFn st (cert "move") ((body "move").set 3 (.emit "Tagged"
      [.localVar "_verity_slice_tmp_0", .localVar "_verity_slice_tmp_1", .param "amount"]))
      (coreFn "move") = false := by
  decide +kernel

/-- A model declaration of `Moved` whose second topic is a data word instead (so the log's
    topics and data differ): the declarations' agreement fails, so `EventOK` cannot be
    discharged from them. -/
theorem mutant_topic_kind_rejected :
    evFieldsBits (movedDef.params.set 1 ⟨"to", .address, .unindexed⟩) movedDecl.fields = none := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- `add`: the model emits the event before the storage write (which can revert). -/
theorem mutant_event_before_write_rejected :
    chkFn st (cert "add") ([0, 1, 2, 3, 5, 6, 7, 4, 8].filterMap ((body "add")[·]?))
      (coreFn "add") = false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- `needs`: the model's message differs. -/
theorem mutant_message_rejected :
    chkFn st (cert "needs") ((body "needs").set 1
      (.require (.localVar "_verity_slice_tmp_0") "too big")) (coreFn "needs") = false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- `sure`: the model panics with `0x11` instead of `0x01`. -/
theorem mutant_assert_code_rejected :
    chkFn st (cert "sure") ((body "sure").set 1
      (.ite (.localVar "_verity_slice_tmp_0") [] [.panicCode (.literal 17)])) (coreFn "sure") =
      false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- `approve`: the model's inlined callee takes `emitEvent = false` (no event). -/
theorem mutant_no_event_rejected :
    chkFn st (cert "approve") ((body "approve").map fun s => match s with
      | .ite (.literal 1) t e => .ite (.literal 0) t e
      | s => s) (coreFn "approve") = false := by
  decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- `nothing`: the model reverts with `Error("")` instead of no bytes. -/
theorem mutant_empty_revert_rejected :
    chkFn st (cert "nothing") [.require (.literal 0) ""] (coreFn "nothing") = false := by
  decide +kernel

end VeritySolidCore.Direct.Examples.Notices
