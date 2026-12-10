import Compiler.SolidityImport.Transactions
import VeritySolidCore.Core.EntrySteps
import VeritySolidCore.Core.AbiSteps
import VeritySolidCore.StmtSim
import Compiler.CompilationModel.AbiHelpers

/-!
# The direct statement: Verity model ↔ SolidCore, no intermediate semantics

The direct route relates Verity's frame runner `executeBody` on an imported
`CompilationModel` body to SolidCore's entry `FunctionDef.call?` on the function SolidCore's
own front end lowers from the same source. Nothing in between: the Verity world and the
SolidCore state are related directly (`StorageAgrees`, `EnvAgrees`), and so are the results
(`ResultAgrees`): same status, the model's exact bytes are SolidCore's ABI encoding of its
returned values or of its revert datum, and the final persistent storages agree slot by slot.

`DirectAgrees` is the conclusion of every top-level theorem, whichever route proves it:
the direct certificate checker (`Direct/Sound.lean`) or the two-link composition
(`Direct/Derive.lean`).

Logs are related (`LogsAgree`: SolidCore's series after its entry series is the EVM view of
the model's, `modelLog?`). Not related yet (explicit TODOs): transient storage
(`beginTransaction` clears Verity's, `call?` does not touch SolidCore's, so a function that
touches it needs `TransientClear cs`, which the derivation from the two-link route assumes);
dynamic ABI parameters and returns (only word-typed values are related).
-/

namespace VeritySolidCore.Direct

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport.Transactions
open SolidCore.Solidity.Source

/-- Persistent storage agrees slot by slot (Verity's `.slot` channel vs SolidCore's word map). -/
def StorageAgrees (world : Verity.ContractState) (cs : State) : Prop :=
  ∀ s : Nat, s < 2 ^ 256 → cs.loadSlot s = (world.storageWords (.slot s)).val

/-- SolidCore's transient storage is clear at transaction entry (Verity's
    `beginTransaction` clears its own). Only the two-link derivation needs it. -/
def TransientClear (cs : State) : Prop :=
  ∀ s : Nat, s < 2 ^ 256 → cs.loadTransientSlot s = 0

/-- The call environment agrees (checked arithmetic is the default at entry). -/
structure EnvAgrees (world : Verity.ContractState) (ctx : Context) : Prop where
  sender : ctx.sender = world.sender.val
  value : ctx.value = world.msgValue.val
  self : ctx.self = world.thisAddress.val
  checked : ctx.checked = true

/-- The block timestamp agrees (`block.timestamp`). -/
def TimeAgrees (world : Verity.ContractState) (ctx : Context) : Prop :=
  ctx.blockEnv.timestamp = world.blockTimestamp.val

/-! ## Logs

The model's denotation records an event as its name and the raw argument words (Denote's
event-less `emit`). The EVM log the compiled contract emits is computed from the model's event
declaration exactly as the compiler does: topic 0 is the Keccak of the declared signature
(through the model's Keccak oracle, as for error selectors), then the indexed words; the data
is the non-indexed words, 32 bytes each; every word is cleaned at its declared type
(`normalizeEventValue`). Only value types are supported (`uintN`, `address`, `bool`): any other
parameter type, an undeclared event, or a record with explicit topics has no view, so it relates
to no SolidCore log (fails closed). The Verity event declaration has no `anonymous` flag: the
compiled contract always emits topic 0, so an anonymous SolidCore event relates to no model
event either. -/

/-- The word a value-typed event parameter contributes (the compiler's cleaning). -/
def eventWord? : ParamType → Nat → Option Nat
  | .uint256, v => some (wordNormalize v)
  | .uint8, v => some (wordNormalize v &&& (2 ^ 8 - 1))
  | .uint16, v => some (wordNormalize v &&& (2 ^ 16 - 1))
  | .uintN n, v => if 0 < n ∧ n ≤ 256 then some (wordNormalize v &&& (2 ^ n - 1)) else none
  | .address, v => some (wordNormalize v &&& (2 ^ 160 - 1))
  | .bool, v => some (if wordNormalize v = 0 then 0 else 1)
  | _, _ => none

/-- Split the cleaned argument words into topics and data words, in declaration order. -/
def splitLog? : List EventParam → List Nat → Option (List Nat × List Nat)
  | [], [] => some ([], [])
  | p :: ps, v :: vs => do
      let w ← eventWord? p.ty v
      let (ts, ds) ← splitLog? ps vs
      if p.kind == .indexed then some (w :: ts, ds) else some (ts, w :: ds)
  | _, _ => none

/-- **The EVM log of a model event**: its topics and its data bytes. -/
def modelLog? (oracle : DenoteOracle) (evs : List EventDef) (e : Verity.Event) :
    Option (List Nat × List Nat) :=
  match evs.find? (·.name == e.name), e.indexedArgs with
  | some d, [] => do
      let (ts, ds) ← splitLog? d.params (e.args.map (·.val))
      some (oracleBytesHash oracle (eventSignature d).toUTF8.data.toList :: ts,
        ds.flatMap fun w => (wordBytes w).map UInt8.toNat)
  | _, _ => none

/-- One model event and one SolidCore event are the same EVM log. -/
def LogAgrees (oracle : DenoteOracle) (evs : List EventDef) (e : Verity.Event)
    (ce : Event) : Prop :=
  modelLog? oracle evs e = some (ce.topics, ce.dataBytes)

/-- **The log series agree**: SolidCore's series is its entry series `ev0` followed by the EVM
    logs of the model's series (which starts empty: `beginTransaction`), one for one, in order. -/
def LogsAgree (oracle : DenoteOracle) (evs : List EventDef) (ev0 : List Event)
    (mes : List Verity.Event) (ces : List Event) : Prop :=
  ∃ new, ces = ev0 ++ new ∧ List.Forall₂ (LogAgrees oracle evs) mes new

theorem logsAgree_nil (oracle : DenoteOracle) (evs : List EventDef) (ev0 : List Event) :
    LogsAgree oracle evs ev0 [] ev0 := ⟨[], by simp, .nil⟩

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → R a b →
      List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])
  | [], [], .nil, h => .cons h .nil
  | _ :: _, _ :: _, .cons h₁ h₂, h => .cons h₁ (forall₂_snoc h₂ h)

theorem LogsAgree.snoc {oracle : DenoteOracle} {evs : List EventDef} {ev0 : List Event}
    {mes : List Verity.Event} {ces : List Event} {e : Verity.Event} {ce : Event}
    (h : LogsAgree oracle evs ev0 mes ces) (he : LogAgrees oracle evs e ce) :
    LogsAgree oracle evs ev0 (mes ++ [e]) (ces ++ [ce]) := by
  obtain ⟨new, rfl, h2⟩ := h
  exact ⟨new ++ [ce], by simp, forall₂_snoc h2 he⟩

/-- The direct result relation: same status, SolidCore's ABI encoding of its returned values
    (at the declared return types) or of its revert datum is the Verity frame's byte string,
    the final persistent storages agree, and so do the log series. On revert both sides roll
    back storage and logs: `executeBody` returns `beginTransaction world` (no events),
    `call?` the entry `State` (its entry series `ev0`, `call?_reverted_state`); the log
    conjunct is then `LogsAgree … [] ev0`. -/
def ResultAgrees (P : Contract) (retTys : List Ty) (oracle : DenoteOracle)
    (evs : List EventDef) (ev0 : List Event) (fr : FrameResult) : Option CallResult → Prop
  | some (.returned cs' vs) => fr.success = true ∧
      ABI.encodeValues? retTys vs = some (fr.data.map UInt8.toNat) ∧ StorageAgrees fr.world cs' ∧
      LogsAgree oracle evs ev0 fr.world.events cs'.events
  | some (.reverted cs' rd) => fr.success = false ∧
      ABI.Contract.encodeRevertData? P rd = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs' ∧ LogsAgree oracle evs ev0 fr.world.events cs'.events
  | none => False

/-- **The direct statement** for one entry point: the model body runs to a frame result, and
    for all large enough fuel SolidCore's call of `cfn` on `args` agrees with it: status,
    bytes, storage and logs (`evs`: the model's event declarations; SolidCore's entry state
    `cs` carries the logs emitted before the call). -/
def DirectAgrees (oracle : DenoteOracle) (fields : List Field) (errors : List ErrorDef)
    (evs : List EventDef)
    (body : List Compiler.CompilationModel.Stmt) (P : Contract) (table : FunctionTable)
    (cfn : FunctionDef)
    (world : Verity.ContractState) (bindings : Env) (byteCalls : ByteCallEnvironment)
    (immutables : String → Verity.Core.Uint256) (ctx : Context) (cs : State)
    (args : List Value) : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errors byteCalls immutables = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
      (cfn.call? m table ctx cs args)

/-- The result relation without logs (the statement of the previous steps). The two-link
    route relates no events, so its derivation (`Derive.lean`) concludes this form. -/
def ResultAgreesNL (P : Contract) (retTys : List Ty) (fr : FrameResult) : Option CallResult → Prop
  | some (.returned cs' vs) => fr.success = true ∧
      ABI.encodeValues? retTys vs = some (fr.data.map UInt8.toNat) ∧ StorageAgrees fr.world cs'
  | some (.reverted cs' rd) => fr.success = false ∧
      ABI.Contract.encodeRevertData? P rd = some (fr.data.map UInt8.toNat) ∧
      StorageAgrees fr.world cs'
  | none => False

/-- `DirectAgrees` without the log conjunct (the statement of the previous steps). -/
def DirectAgreesNL (oracle : DenoteOracle) (fields : List Field) (errors : List ErrorDef)
    (body : List Compiler.CompilationModel.Stmt) (P : Contract) (table : FunctionTable)
    (cfn : FunctionDef)
    (world : Verity.ContractState) (bindings : Env) (byteCalls : ByteCallEnvironment)
    (immutables : String → Verity.Core.Uint256) (ctx : Context) (cs : State)
    (args : List Value) : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errors byteCalls immutables = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ResultAgreesNL P (cfn.returns.map (·.ty)) fr (cfn.call? m table ctx cs args)

theorem ResultAgrees.noLogs {P : Contract} {retTys : List Ty} {oracle : DenoteOracle}
    {evs : List EventDef} {ev0 : List Event} {fr : FrameResult} :
    ∀ {r : Option CallResult}, ResultAgrees P retTys oracle evs ev0 fr r →
      ResultAgreesNL P retTys fr r
  | some (.returned _ _), h => ⟨h.1, h.2.1, h.2.2.1⟩
  | some (.reverted _ _), h => ⟨h.1, h.2.1, h.2.2.1⟩
  | none, h => h

/-- **Old results follow**: the new statement implies the previous one. -/
theorem DirectAgrees.noLogs {oracle fields errors evs body P table cfn world bindings byteCalls
    immutables ctx cs args}
    (h : DirectAgrees oracle fields errors evs body P table cfn world bindings byteCalls immutables
      ctx cs args) :
    DirectAgreesNL oracle fields errors body P table cfn world bindings byteCalls immutables ctx cs
      args := by
  obtain ⟨fr, hfr, n, hn⟩ := h
  exact ⟨fr, hfr, n, fun m hm => (hn m hm).noLogs⟩

/-! ## Environments (toward external calls, `DIRECT_DESIGN.md` §9e)

`call?` folds SolidCore's interaction tree with the empty responder. A function that makes
external calls needs the tree folded against an environment: `runAns ans` answers every query
with `ans`. The answer may depend on the query's whole `OpenWorld` snapshot (every account, the
log series), so a function of the query is a general EVM environment. -/

/-- A SolidCore environment: an answer to every query. -/
abbrev Answerer := (q : EvmCompiler.Simulation.Query) → EvmCompiler.Simulation.Answer q

/-- Fold an interaction tree against an environment (structural on the tree). -/
def runAns {α : Type} (ans : Answerer) : SolI α → Except SolidityFailure α
  | .done r => r
  | .request q k => runAns ans (k (ans q))

/-- The fold commutes with the interaction monad's bind: answering a sequenced tree is answering
    its prefix, then the continuation at the prefix's result. -/
theorem runAns_bind {α β : Type} (ans : Answerer) (k : α → SolI β) :
    ∀ t : SolI α, runAns ans (t >>= k) =
      match runAns ans t with
      | .ok a => runAns ans (k a)
      | .error e => .error e
  | .done (.ok a) => rfl
  | .done (.error e) => rfl
  | .request q k' => by
      show runAns ans (EvmCompiler.Simulation.Interaction.request q fun x => k' x >>= k) = _
      rw [runAns, runAns]
      exact runAns_bind ans k (k' (ans q))

/-- SolidCore's call of `cfn` under the environment `ans`. -/
def callAns (fuel : Nat) (ans : Answerer) (table : FunctionTable) (ctx : Context)
    (cfn : FunctionDef) (cs : State) (args : List Value) : Option CallResult :=
  (cfn.call fuel table ctx cs args).bind fun t => match runAns ans t with
    | .ok r => some r
    | .error _ => none

/-- **The direct statement with a request-free SolidCore call**: for all large fuel the call
    tree is a leaf (no external request on any path) whose result agrees with the model's.
    It implies `DirectAgrees` and its form under every environment (`DirectAgreesEnv`). -/
def DirectAgreesT (oracle : DenoteOracle) (fields : List Field) (errors : List ErrorDef)
    (evs : List EventDef) (body : List Compiler.CompilationModel.Stmt) (P : Contract)
    (table : FunctionTable) (cfn : FunctionDef) (world : Verity.ContractState) (bindings : Env)
    (byteCalls : ByteCallEnvironment) (immutables : String → Verity.Core.Uint256) (ctx : Context)
    (cs : State) (args : List Value) : Prop :=
  ∃ fr, executeBody oracle fields world bindings body errors byteCalls immutables = .ok fr ∧
    ∃ n, ∀ m, n ≤ m → ∃ r, cfn.call m table ctx cs args = some (pure r) ∧
      ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr (some r)

/-- **The direct statement under every SolidCore environment.** -/
def DirectAgreesEnv (oracle : DenoteOracle) (fields : List Field) (errors : List ErrorDef)
    (evs : List EventDef) (body : List Compiler.CompilationModel.Stmt) (P : Contract)
    (table : FunctionTable) (cfn : FunctionDef) (world : Verity.ContractState) (bindings : Env)
    (byteCalls : ByteCallEnvironment) (immutables : String → Verity.Core.Uint256) (ctx : Context)
    (cs : State) (args : List Value) : Prop :=
  ∀ ans : Answerer,
    ∃ fr, executeBody oracle fields world bindings body errors byteCalls immutables = .ok fr ∧
      ∃ n, ∀ m, n ≤ m → ResultAgrees P (cfn.returns.map (·.ty)) oracle evs cs.events fr
        (callAns m ans table ctx cfn cs args)

theorem DirectAgreesT.direct {oracle fields errors evs body P table cfn world bindings byteCalls
    immutables ctx cs args}
    (h : DirectAgreesT oracle fields errors evs body P table cfn world bindings byteCalls
      immutables ctx cs args) :
    DirectAgrees oracle fields errors evs body P table cfn world bindings byteCalls immutables
      ctx cs args := by
  obtain ⟨fr, hfr, n, hn⟩ := h
  refine ⟨fr, hfr, n, fun m hm => ?_⟩
  obtain ⟨r, hc, hr⟩ := hn m hm
  simp only [FunctionDef.call?, hc, Option.bind_some]
  exact hr

/-- A request-free certified call agrees under **every** environment: the environment is
    never consulted. -/
theorem DirectAgreesT.env {oracle fields errors evs body P table cfn world bindings byteCalls
    immutables ctx cs args}
    (h : DirectAgreesT oracle fields errors evs body P table cfn world bindings byteCalls
      immutables ctx cs args) :
    DirectAgreesEnv oracle fields errors evs body P table cfn world bindings byteCalls immutables
      ctx cs args := by
  intro ans
  obtain ⟨fr, hfr, n, hn⟩ := h
  refine ⟨fr, hfr, n, fun m hm => ?_⟩
  obtain ⟨r, hc, hr⟩ := hn m hm
  simp only [callAns, hc, Option.bind_some]
  exact hr

/-- Keccak fact for a mapping slot computed in scratch memory by the imported model
    (`mstore(0,key); mstore(32,base); keccak256(0,64)`): it depends on the two words only and
    is SolidCore's pure-Keccak `mappingStorageSlot`. Merges Verity's `KeccakLocal` /
    `MappingSlotConsistent` and the bridge's `MappingSlotAgrees` into one predicate;
    `keccakMemory_mappingKeccakAgrees` below shows it is satisfiable. -/
def MappingKeccakAgrees (oracle : DenoteOracle) : Prop :=
  ∀ (mem : Nat → Verity.Core.Uint256) (key base : Nat), key < 2 ^ 256 → base < 2 ^ 256 →
    (mem 0).val = key → (mem 32).val = base →
    oracle.keccakMemorySlice mem 0 64 = mappingStorageSlot base key

/-- Keccak fact for `abi.encode(w₀, …, wₖ₋₁)` allocated at `p` in physical memory:
    when `mem (p + 32 * i) = wᵢ` for each `i < ws.length`, `oracle.keccakMemorySlice mem p (32 * ws.length)`
    equals SolidCore's `keccakWord (ws.flatMap (wordToBytesBE 32))`. -/
def WordEncodeKeccakAgrees (oracle : DenoteOracle) : Prop :=
  ∀ (mem : Nat → Verity.Core.Uint256) (p : Nat) (ws : List Nat),
    (∀ w ∈ ws, w < 2 ^ 256) →
    (∀ i (h : i < ws.length), (mem (p + 32 * i)).val = ws[i]) →
    oracle.keccakMemorySlice mem p (32 * ws.length) =
      SolidCore.Solidity.Source.keccakWord (ws.flatMap (SolidCore.Solidity.Source.wordToBytesBE 32))

/-- The arguments: each parameter's binding is the word passed to SolidCore, in range of its
    width. Implied by `EntryPointInvariants.DecodedCall` for word-typed parameters (decoding
    cleans every scalar); stated per parameter to keep the direct statement self-contained. -/
def ArgsBound (bindings : Env) : List (String × Nat) → List Nat → Prop
  | [], [] => True
  | (x, bits) :: ps, w :: ws => lookupValue bindings x = w ∧ w < 2 ^ bits ∧ ArgsBound bindings ps ws
  | _, _ => False

/-- Calldata carries the argument words after the selector (what the importer's entry
    prologue reads with `calldataload(4 + 32 i)`). Implied by `DecodedCall` for a standard
    head-only ABI encoding. -/
def CalldataWords (world : Verity.ContractState) (ws : List Nat) : Prop :=
  ∀ i (h : i < ws.length), world.calldata[i]? = some ws[i]

theorem storageAgrees_begin {world : Verity.ContractState} {cs : State}
    (h : StorageAgrees world cs) : StorageAgrees (beginTransaction world) cs := by
  intro s hs; rw [h s hs]; rfl

/-! ## Satisfiability witnesses -/

/-- The oracle whose two-word scratch Keccak is SolidCore's mapping slot. -/
def mappingOracle : DenoteOracle where
  mappingSlot base key := mappingStorageSlot base key
  keccakMemorySlice m off sz :=
    if off = 0 ∧ sz = 64 then mappingStorageSlot (m 32).val (m 0).val else 0

theorem mappingStorageSlot_lt (b k : Nat) : mappingStorageSlot b k < 2 ^ 256 :=
  VeritySolidCore.Core.norm_lt _

theorem mappingOracle_mappingKeccakAgrees : MappingKeccakAgrees mappingOracle := by
  intro mem key base _ _ hk hb
  simp only [mappingOracle, and_self, if_true, hk, hb]

/-- A function without parameters has no argument obligation. -/
theorem argsBound_nil (bindings : Env) : ArgsBound bindings [] [] := trivial

end VeritySolidCore.Direct
