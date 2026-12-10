import VeritySolidCore.Direct.Gen
import VeritySolidCore.Direct.Examples.ImportedLedgerCore
import Contracts.SolidityImportSmoke.SolAstCert.Ledger
import VeritySolidCore.Direct.EventEncoding
import VeritySolidCore.Direct.ErrorLemmas
import VeritySolidCore.Examples.KeccakOracle

/-!
# The imported ledger, by the direct checker

`Contracts/SolidityImportSmoke/SolAstCert/Ledger.sol`. The model is `ledgerImp.model` (the
`solidity_import` macro); the SolidCore functions are SolidCore's lowering
(`ImportedLedgerCore`, `#guard`-checked against its front end). Each certificate is produced
by the untrusted generator `genFn` and checked by `decide +kernel`; `directCert_sound` turns
it into `DirectAgrees`.

* `balanceOf(who)`: a local declared from an internal call's result
  (`uint256 b = _balance(who)`); SolidCore keeps `_balance` as a framed call (argument
  temporary, return slot, hoist), the model inlines it. The callee reads a mapping through
  an ERC-7201 root.
* `mine()`: the same call with `msg.sender` as argument.
* `canSpend(who, amount)`: `_balance(who) >= amount` (the hoisted operands, `>=`, and the
  model's boolean canonicalisation `!!`).
* `check(amount)`: `if (amount == 0) revert NullAmount();` (`==`, the model's
  `requireError(0, …)` against SolidCore's `revert`).
* `mint(amount)`: `$.supply += amount; $.balances[msg.sender] += amount;` (compound
  assignment through the ERC-7201 pointer to a struct member and to a mapping entry; the
  model recomputes the slot before the write, reusing the key temporary).
* `setEpoch(e)`: a write to the packed `uint64` lane `epoch`: the model's read, clear mask and
  or against SolidCore's lane replacement; the model binds `e` before the getter (a model-only
  `let` of a linked value).
-/

namespace VeritySolidCore.Direct.Examples.Ledger

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open SolidCore.Solidity.Source (Context State Value)
open VeritySolidCore.Direct VeritySolidCore.Direct.Examples.ImportedLedgerCore
open Contracts.SolidityImportSmoke.SolAstCert.Ledger

/-- The model body of a function. -/
def body (n : String) : List MStmt :=
  ((ledgerImp.model.functions.find? (·.name == n)).map (·.body)).getD []

def st : DStatic := DStatic.mk (effectiveFields ledgerImp.model) ledgerImp.model.errors core
  core.table ledgerImp.model.events true none

/-- The generated certificate of a function. -/
def cert (n : String) : DFnCert := genFn st (body n) (coreFn n)

theorem balanceOf_gen : chkFn st (cert "balanceOf") (body "balanceOf") (coreFn "balanceOf") = true := by
  decide +kernel

theorem mine_gen : chkFn st (cert "mine") (body "mine") (coreFn "mine") = true := by
  decide +kernel

theorem canSpend_gen :
    chkFn st (cert "canSpend") (body "canSpend") (coreFn "canSpend") = true := by
  decide +kernel

theorem check_gen : chkFn st (cert "check") (body "check") (coreFn "check") = true := by
  decide +kernel

theorem mint_gen : chkFn st (cert "mint") (body "mint") (coreFn "mint") = true := by
  decide +kernel

/-- `send(to, amount)`: the internal callee `_move` writes two mapping entries (checked `-` and
    `+=`) and emits `Moved(from, to, amount)` with two indexed address topics. -/
theorem send_gen : chkFn st (cert "send") (body "send") (coreFn "send") = true := by
  decide +kernel

theorem setEpoch_gen :
    chkFn st (cert "setEpoch") (body "setEpoch") (coreFn "setEpoch") = true := by
  decide +kernel

/-! ## End to end: `mint(amount)` -/

theorem mint_params : (cert "mint").params.map (fun l => (l.m, l.bits)) = [("amount", 256)] := by
  decide +kernel

theorem mint_errors : (cert "mint").assume.errors = [] := by decide +kernel

/-- **`mint(amount)`**, direct: for every caller, storage and `amount`, the model's frame
    result is SolidCore's (both compound additions, their overflow panics, the final
    storage). -/
theorem ledger_mint_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {a : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hb : lookupValue bindings "amount" = a) (ha : a < 2 ^ 256)
    (hcd : world.calldata[0]? = some a) (hK : MappingKeccakAgrees oracle) :
    DirectAgrees oracle (effectiveFields ledgerImp.model) ledgerImp.model.errors
      ledgerImp.model.events (body "mint")
      core core.table (coreFn "mint") world bindings bc imm ctx cs [Value.word a] :=
  directCert_sound (ws := [a]) mint_gen hS hEnv hV0 hL (mint_params ▸ ⟨hb, ha, trivial⟩)
    (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; exact hcd)
    (fun _ => hK) (by rw [mint_errors]; exact nofun) (fun h => absurd h (by decide +kernel))
    (forall_mem_of_isEmpty (by decide +kernel)) (forall_mem_of_isEmpty (by decide +kernel))

/-! ## End to end: `send(to, amount)` (storage writes and an event) -/

theorem send_params :
    (cert "send").params.map (fun l => (l.m, l.bits)) = [("to", 160), ("amount", 256)] := by
  decide +kernel
theorem send_errors : (cert "send").assume.errors = [("Insufficient", [256, 256])] := by
  decide +kernel
theorem send_events : (cert "send").assume.events = [("Moved", [160, 160, 256])] := by
  decide +kernel
theorem send_reverts : (cert "send").assume.reverts = true := by decide +kernel
theorem send_imms : (cert "send").assume.imms.isEmpty = true := by decide +kernel

/-- SolidCore's topic of `Moved(address,address,uint256)`, as its front end computed it. -/
def movedTopic : Nat :=
  25495841508495438250197387673225894058854127757101326396379670462747434945

theorem insufficient_model :
    st.errs.filter (·.name == "Insufficient") =
      [⟨"Insufficient", List.replicate 2 .uint256⟩] := rfl

/-- SolidCore's declaration of `Insufficient`. -/
def insufficientDecl : SolidCore.Solidity.Source.ErrorDecl :=
  ⟨"Insufficient", 3898738688, [.uint256, .uint256]⟩

theorem insufficient_core :
    SolidCore.Solidity.Source.ABI.Contract.findErrorDecl? core "Insufficient" =
      some insufficientDecl := rfl

theorem insufficient_sig :
    u256Sig "Insufficient" 2 = "Insufficient(uint256,uint256)" := by decide +kernel

/-- SolidCore's declaration of `Moved`. -/
def movedDecl : SolidCore.Solidity.Source.EventDecl :=
  { name := "Moved", indexedCount := 2,
    topic? := some 25495841508495438250197387673225894058854127757101326396379670462747434945,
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

/-- The Keccak facts, checked by evaluation for the real Keccak oracle. -/
def topicAgreesB (sig : String) (t : Nat) : Bool :=
  oracleBytesHash VeritySolidCore.Examples.KeccakOracle.keccakOracle sig.toUTF8.data.toList == t

#guard topicAgreesB "Moved(address,address,uint256)" movedTopic
#guard !topicAgreesB "Moved(address,uint256,uint256)" movedTopic
#guard VeritySolidCore.Examples.KeccakOracle.selectorAgrees "Insufficient(uint256,uint256)"
  3898738688

/-- **`send(to, amount)`**, direct: for every caller, storage, `to` and `amount`, the model and
    SolidCore agree on status, bytes (`Insufficient` and the overflow panic included), final
    storage and the emitted `Moved` log (topics: the event's Keccak, `msg.sender`, `to`;
    data: `amount`). The hypotheses: the two storages and environments agree, the arguments,
    the mapping Keccak, the context's error and event tables are the contract's, and the two
    Keccak facts of the error and event signatures. -/
theorem ledger_send_direct {oracle : DenoteOracle} {ctx : Context}
    {world : Verity.ContractState} {bindings : Env} {bc : ByteCallEnvironment}
    {imm : String → Verity.Core.Uint256} {cs : State} {t a : Nat}
    (hS : StorageAgrees world cs) (hEnv : EnvAgrees world ctx) (hV0 : world.msgValue.val = 0)
    (hL : ctx.storageFields = core.storageFields)
    (hb : lookupValue bindings "to" = t) (ht : t < 2 ^ 160)
    (hb' : lookupValue bindings "amount" = a) (ha : a < 2 ^ 256)
    (hcd : world.calldata[0]? = some t ∧ world.calldata[1]? = some a)
    (hK : MappingKeccakAgrees oracle)
    (hErr : ctx.errorDecls = core.errorDecls) (hEvD : ctx.eventDecls = core.eventDecls)
    (hSel : VeritySolidCore.Bridge.ErrorSelectorAgrees oracle "Insufficient(uint256,uint256)"
      3898738688)
    (hTopic : EventTopicAgrees oracle "Moved(address,address,uint256)" movedTopic) :
    DirectAgrees oracle (effectiveFields ledgerImp.model) ledgerImp.model.errors
      ledgerImp.model.events (body "send")
      core core.table (coreFn "send") world bindings bc imm ctx cs [Value.word t, Value.word a] :=
  directCert_sound (ws := [t, a]) send_gen hS hEnv hV0 hL
    (send_params ▸ ⟨hb, ht, hb', ha, trivial⟩)
    (fun i hi => by
      have : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases this with rfl | rfl
      · exact hcd.1
      · exact hcd.2)
    (fun _ => hK)
    (by
      rw [send_errors]; intro e he; rw [List.mem_singleton] at he; subst he
      exact errorAgrees_uint256s (n := 2) insufficient_model insufficient_core rfl rfl
        (insufficient_sig ▸ hSel))
    (fun _ => hErr) (forall_mem_of_isEmpty send_imms)
    (by
      rw [send_events]; intro e he; rw [List.mem_singleton] at he; subst he
      refine eventOK_of_decl (decl := movedDecl) (t := movedTopic) ?_ moved_model moved_bits rfl
        (moved_sig ▸ hTopic)
      show ctx.eventDecls.find? _ = _
      rw [hEvD]; exact moved_core)

/-! ## Mutants: the checker rejects them -/

open Compiler.CompilationModel (Expr Stmt) in
/-- Local variables and internal calls: the inlined callee reads the wrong struct member. -/
theorem mutant_callee_member_rejected :
    chkFn st (cert "balanceOf") ((body "balanceOf").set 5
      (.mstore (.literal 32) (.add (.localVar "raw_slot") (.literal 2)))) (coreFn "balanceOf") =
      false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Environment words: the model passes `address(this)` where SolidCore passes `msg.sender`. -/
theorem mutant_env_rejected :
    chkFn st (cert "mine") ((body "mine").set 2 (.letVar "_verity_slice_tmp_0" .contractAddress))
      (coreFn "mine") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Comparisons: `<=` in the model against SolidCore's `>=`. -/
theorem mutant_cmp_rejected :
    chkFn st (cert "canSpend") ((body "canSpend").set 9 (.letVar "_verity_slice_tmp_4"
      (.logicalNot (.logicalNot (.le (.localVar "_verity_slice_tmp_3") (.param "amount"))))))
      (coreFn "canSpend") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Control: the model reverts on `amount == 1`. -/
theorem mutant_revert_cond_rejected :
    chkFn st (cert "check") ((body "check").set 0
      (.letVar "_verity_slice_tmp_0" (.eq (.param "amount") (.literal 1)))) (coreFn "check") =
      false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Storage writes: the model writes the new supply to the wrong member. -/
theorem mutant_store_member_rejected :
    chkFn st (cert "mint") ((body "mint").set 6 (.setStorageArrayElement "_verity_raw_storage"
      (.add (.localVar "raw_slot") (.literal 2)) (.localVar "_verity_slice_tmp_2")))
      (coreFn "mint") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Compound assignment: the model adds without its overflow check. -/
theorem mutant_unchecked_compound_rejected :
    chkFn st (cert "mint") ((body "mint").set 5 (.assignVar "_verity_slice_tmp_2"
      (.add (.localVar "_verity_slice_tmp_1") (.localVar "_verity_slice_tmp_0"))))
      (coreFn "mint") = false := by decide +kernel

open Compiler.CompilationModel (Expr Stmt) in
/-- Packed writes: the model keeps a byte of the `epoch` lane (a clear mask one byte short). -/
theorem mutant_packed_clear_rejected :
    chkFn st (cert "setEpoch") ((body "setEpoch").set 4 (.setStorageArrayElement
      "_verity_raw_storage" (.add (.localVar "raw_slot") (.literal 2))
      (.bitOr (.bitAnd (.localVar "_verity_slice_tmp_1")
        (.literal (2 ^ 256 - 2 ^ 56)))
        (.bitAnd (.localVar "_verity_slice_tmp_0") (.literal 18446744073709551615)))))
      (coreFn "setEpoch") = false := by decide +kernel

end VeritySolidCore.Direct.Examples.Ledger
