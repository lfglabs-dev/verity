import Verity.Core.Model.Denote

/-! # Raw transaction dispatch

The compiler-free entry that turns a transaction's *physical* calldata bytes into one of the
contract's source entrypoints.

Selection is by bytes, not by a caller-supplied name: four or more bytes own an ordinary selector
match, anything shorter can only reach the fallback, and a contract with no fallback rejects short
or unknown input with an exact empty revert. Decoding is by physical ABI head: a scalar parameter is
bound only when its complete 32-byte word is present, so a 31-byte argument is *absent* rather than a
padded word, and a full word followed by a trailing byte is valid.

A payload the contract cannot route is an `Except`-valued setup result (no fallback), kept distinct
from a `DenoteResult` that reverts, so a harness cannot mistake a modelling gap for a Solidity
revert.
-/

namespace Compiler.CompilationModel.Denote

open Compiler.CompilationModel

/-- What a physical payload selects: an ordinary function (with the selector that matched) or the
contract's fallback. -/
inductive RawSelection where
  | ordinary (selector : Nat) (fn : FunctionSpec)
  | fallback (fn : FunctionSpec)
  deriving Repr

/-- A contract's source dispatch surface: ordinary entries keyed by their selector, plus at most one
fallback selected by declaration kind. `receive` is deliberately absent — it is unsupported and is
refused at import rather than silently folded into the fallback. -/
structure SourceDispatch where
  /-- Ordinary external functions with their four-byte selectors, in source order. -/
  entries : List (Nat × FunctionSpec)
  /-- The `fallback()` declaration, if the contract has one. -/
  fallback : Option FunctionSpec := none

namespace SourceDispatch

/-- The ordinary function owning a selector, if any. -/
def lookup (d : SourceDispatch) (selector : Nat) : Option FunctionSpec :=
  (d.entries.find? (fun entry => entry.1 == selector)).map (fun entry => entry.2)

/-- Every selector the contract exposes. -/
def selectors (d : SourceDispatch) : List Nat := d.entries.map (fun entry => entry.1)

/-- The four-byte selector word of a payload, as a number. -/
def selectorOf (bytes : List UInt8) : Nat :=
  ((bytes.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0) % 2 ^ 32

/-- Physical selection. Four or more bytes name an ordinary selector; a match owns the call whether
or not its arguments decode. Anything shorter — and any unmatched selector — can only reach the
fallback, and a contract without one rejects the call. -/
def selectRaw (d : SourceDispatch) (bytes : List UInt8) : Except String RawSelection :=
  if bytes.length < 4 then
    match d.fallback with
    | some fn => .ok (.fallback fn)
    | none => .error "source calldata is shorter than four bytes and the contract has no fallback"
  else
    match d.lookup (selectorOf bytes) with
    | some fn => .ok (.ordinary (selectorOf bytes) fn)
    | none =>
        match d.fallback with
        | some fn => .ok (.fallback fn)
        | none => .error "source selector matches no function and the contract has no fallback"

theorem selectRaw_short_fallback (d : SourceDispatch) (bytes : List UInt8) (fn : FunctionSpec)
    (hlen : bytes.length < 4) (hfb : d.fallback = some fn) :
    d.selectRaw bytes = .ok (.fallback fn) := by
  simp [selectRaw, hlen, hfb]

theorem selectRaw_short_no_fallback (d : SourceDispatch) (bytes : List UInt8)
    (hlen : bytes.length < 4) (hfb : d.fallback = none) :
    ∃ msg, d.selectRaw bytes = .error msg := by
  refine ⟨"source calldata is shorter than four bytes and the contract has no fallback", ?_⟩
  simp [selectRaw, hlen, hfb]

theorem selectRaw_matched (d : SourceDispatch) (bytes : List UInt8) (fn : FunctionSpec)
    (hlen : ¬ bytes.length < 4) (hlookup : d.lookup (selectorOf bytes) = some fn) :
    d.selectRaw bytes = .ok (.ordinary (selectorOf bytes) fn) := by
  simp [selectRaw, hlen, hlookup]

theorem selectRaw_unmatched_no_fallback (d : SourceDispatch) (bytes : List UInt8)
    (hlen : ¬ bytes.length < 4) (hlookup : d.lookup (selectorOf bytes) = none)
    (hfb : d.fallback = none) :
    ∃ msg, d.selectRaw bytes = .error msg := by
  refine ⟨"source selector matches no function and the contract has no fallback", ?_⟩
  simp [selectRaw, hlen, hlookup, hfb]

theorem selectRaw_unmatched_fallback (d : SourceDispatch) (bytes : List UInt8)
    (fn : FunctionSpec) (hlen : ¬ bytes.length < 4)
    (hlookup : d.lookup (selectorOf bytes) = none) (hfb : d.fallback = some fn) :
    d.selectRaw bytes = .ok (.fallback fn) := by
  simp [selectRaw, hlen, hlookup, hfb]

end SourceDispatch

/-- Static scalar types occupy exactly one ABI word. -/
def isStaticScalar : ParamType → Bool
  | .uint256 | .int256 | .uint8 | .uint16 | .uintN _ | .intN _ | .bytesN _ | .address
  | .bool | .bytes32 => true
  | .newtypeOf _ base => isStaticScalar base
  | _ => false

/-- Walk a scalar-parameter head, taking each parameter's own 32 bytes from the payload. -/
def rawArgumentWords.go : List Param → Nat → List UInt8 → Option (List Nat)
  | [], _, _ => some []
  | p :: ps, off, bytes =>
      if isStaticScalar p.ty then
        if off + 32 ≤ bytes.length then
          match rawArgumentWords.go ps (off + 32) bytes with
          | none => none
          | some rest => some (bytesToWordBigEndian ((bytes.drop off).take 32) :: rest)
        else none
      else none

/-- The physical ABI head of a scalar-parameter list. A parameter whose word is not completely
present makes the whole head absent — a 31-byte argument is not a padded word. -/
def rawArgumentWords (params : List Param) (bytes : List UInt8) : Option (List Nat) :=
  rawArgumentWords.go params 4 bytes

/-- The outcome of decoding a raw payload against an ordinary entrypoint. -/
inductive RawDecode where
  /-- The physical head is complete and binds. -/
  | ok (bindings : Env)
  /-- A real EVM ABI failure: the head is short, so the call reverts with `0x`. -/
  | incomplete
  /-- Not a shape the raw path supports (explicit prelude, dynamic or composite parameters). This is
  a setup error, never a fabricated Solidity revert. -/
  | unsupported (reason : String)
  deriving Repr

/-- Decode an ordinary call from the physical payload. A function whose body decodes its own
arguments from the word view (`.explicitPrelude`), or whose parameters are not static scalars, is
refused rather than read from the intentionally empty word view. -/
def decodeRaw (selector : Nat) (fn : FunctionSpec) (bytes : List UInt8) : RawDecode :=
  if fn.abiDecoding != .standard then
    .unsupported s!"{fn.name}: explicit ABI prelude decodes from the word view"
  else if fn.params.any (fun p => !isStaticScalar p.ty) then
    .unsupported s!"{fn.name}: non-scalar parameter on the raw path"
  else
    match rawArgumentWords fn.params bytes with
    | none => .incomplete
    | some words =>
        match bindExternalParams selector fn.params words with
        | none => .incomplete
        | some bindings => .ok bindings

/-- Bind an ordinary function's parameters from the physical payload, for callers that have already
established the shape is supported. -/
def bindRaw (selector : Nat) (fn : FunctionSpec) (bytes : List UInt8) : Option Env :=
  (rawArgumentWords fn.params bytes).bind fun words => bindExternalParams selector fn.params words

theorem rawArgumentWords_nil (bytes : List UInt8) : rawArgumentWords [] bytes = some [] := rfl

theorem rawArgumentWords_absent (p : Param) (ps : List Param) (bytes : List UInt8) (off : Nat)
    (hscalar : isStaticScalar p.ty = true) (hlen : bytes.length < off + 32) :
    rawArgumentWords.go (p :: ps) off bytes = none := by
  simp [rawArgumentWords.go, hscalar, Nat.not_le.mpr hlen]

/-- A head whose first word is not completely present yields no bindings at all: the call cannot
be decoded, so it must revert rather than read a padded word. -/
theorem bindRaw_incomplete (selector : Nat) (p : Param) (ps : List Param)
    (bytes : List UInt8) (hscalar : isStaticScalar p.ty = true)
    (hlen : bytes.length < 4 + 32) :
    bindRaw selector { name := "", params := p :: ps, returnType := none, body := [] } bytes =
      none := by
  have hgo : rawArgumentWords.go (p :: ps) 4 bytes = none :=
    rawArgumentWords_absent p ps bytes 4 hscalar hlen
  simp [bindRaw, rawArgumentWords, hgo]

/-- A parameter that is not a static scalar is refused on the raw path rather than read from the
intentionally empty word view. -/
theorem rawArgumentWords_dynamic (p : Param) (ps : List Param) (bytes : List UInt8) (off : Nat)
    (hscalar : isStaticScalar p.ty = false) :
    rawArgumentWords.go (p :: ps) off bytes = none := by
  simp [rawArgumentWords.go, hscalar]

/-- The EVM's empty revert: a call the contract rejects without a reason string. -/
def emptyRevert (oracle : DenoteOracle) (spec : CompilationModel)
    (world : Verity.ContractState) : DenoteResult :=
  { (revertedResult oracle spec world) with revertData := some [] }

/-- The frame a raw transaction runs in: transaction environment already installed, then the
payload's own bytes. -/
def rawFrame (world : Verity.ContractState) (bindings : Env) (selector : Nat)
    (bytes : List UInt8) (errors : List ErrorDef)
    (immutables : String → Verity.Core.Uint256)
    (byteCalls : ByteCallEnvironment) : DenoteState :=
  withRawFrame
    { world := world
      bindings := bindings
      selector := selector
      errors := errors
      immutable := immutables
      byteCallAdversary := byteCalls.adversary
      byteCallGas := byteCalls.gas
      selfDelegate := byteCalls.selfDelegate } bytes

/-- Credit the transaction's `msg.value` to the executing account as its frame is entered, which is
what the EVM does before the body runs. A zero value leaves the world untouched; a credit that would
carry either balance past `2^256` fails closed instead of wrapping. -/
def creditIncomingValue (world : Verity.ContractState) (value : Nat) :
    Except String Verity.ContractState :=
  if value = 0 then .ok world
  else if 2 ^ 256 ≤ world.selfBalance.val + value ||
      2 ^ 256 ≤ (world.accountWorld world.thisAddress).balance.val + value then
    .error "incoming transaction value overflows uint256 balance"
  else
    .ok { world with
      selfBalance := world.selfBalance + Verity.Core.Uint256.ofNat value
      accountWorld := Verity.Core.AccountWorld.write world.accountWorld world.thisAddress
        { (world.accountWorld world.thisAddress) with
          balance := (world.accountWorld world.thisAddress).balance
            + Verity.Core.Uint256.ofNat value } }

/-- `denoteSelected` with the two worlds kept apart: the body runs on `execWorld` (the transaction
frame with `msg.value` already credited), and a revert restores `rollbackWorld` — the frame as it
was entered — rather than the executed one, so an outer revert never leaves the credit behind. -/
def denoteSelectedWithWorld (oracle : DenoteOracle) (spec : CompilationModel) (fn : FunctionSpec)
    (bindings : Env) (selector : Nat) (bytes : List UInt8)
    (rollbackWorld execWorld : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256)
    (byteCalls : ByteCallEnvironment) : DenoteResult × Verity.ContractState :=
  match execStmtList oracle (effectiveFields spec)
      (rawFrame execWorld bindings selector bytes spec.errors immutables byteCalls) fn.body with
  | .continue st => (successResult oracle spec st.world none, st.world)
  | .stop st => (successResult oracle spec st.world none
      (returnWords := st.observedReturnWords.getD [])
      (returnData := st.observedReturnBytes), st.world)
  | .return value st => (successResult oracle spec st.world (some value), st.world)
  | .revert => (revertedResult oracle spec rollbackWorld, rollbackWorld)
  | .revertWithData data =>
      ({ (revertedResult oracle spec rollbackWorld) with revertData := some data }, rollbackWorld)

/-- Execute a selected entrypoint on a frame entered through the transaction's own bytes. -/
def denoteSelected (oracle : DenoteOracle) (spec : CompilationModel) (fn : FunctionSpec)
    (bindings : Env) (selector : Nat) (bytes : List UInt8)
    (world : Verity.ContractState) (immutables : String → Verity.Core.Uint256)
    (byteCalls : ByteCallEnvironment) : DenoteResult :=
  (denoteSelectedWithWorld oracle spec fn bindings selector bytes world world immutables byteCalls).1

/-- What a raw payload is going to do, decided before anything executes: revert without running a
body, or run one entrypoint with the bindings the physical head produced. -/
inductive RawPlan where
  /-- A verified EVM rejection: the call reverts with exactly `0x` and no body runs. -/
  | revert (result : DenoteResult)
  /-- Execute `fn` with `bindings` on a frame entered through the payload's own bytes. -/
  | execute (fn : FunctionSpec) (bindings : Env) (selector : Nat)

/-- Does this statement, one nested in it (branches, loops, unsafe blocks, match arms), or any of
their expressions call an internal function? -/
def stmtHasInternalCall (stmt : Stmt) : Bool :=
  stmt.anyDeep fun
    | .internalCall _ _ | .internalCallAssign _ _ _ => true
    | node => node.directMetadata.subexpressions.any (·.anyDeep fun
        | .internalCall _ _ => true
        | _ => false)

/-- Run `fn` in raw mode. `rawFrame` installs no internal-call handler, so a model with outlined
helpers is refused, and so is a body with an internal call whose callee the model does not even
declare: such calls would revert in the model alone. -/
def executeRaw (spec : CompilationModel) (fn : FunctionSpec) (bindings : Env) (selector : Nat) :
    Except String RawPlan :=
  if spec.functions.any (·.isInternal) then
    .error "raw mode does not run a model with outlined internal helpers"
  else if fn.body.any stmtHasInternalCall then
    .error s!"{fn.name}: raw mode does not run a body with internal calls"
  else .ok (.execute fn bindings selector)

/-- Decide what a raw payload does: select by bytes, refuse a value a non-payable entrypoint cannot
accept, decode the physical head. Shape problems the raw path does not model are `Except` errors and
must never be presented as Solidity reverts. -/
def planRaw (oracle : DenoteOracle) (spec : CompilationModel) (d : SourceDispatch)
    (bytes : List UInt8) (tx : DenoteTransaction)
    (initialWorld : Verity.ContractState) : Except String RawPlan :=
  let worldWithTx := withTransactionContext initialWorld tx
  match d.selectRaw bytes with
  | .error _ => .ok (.revert (emptyRevert oracle spec worldWithTx))
  | .ok (.fallback fn) =>
      if !fn.isPayable && tx.msgValue != 0 then
        .ok (.revert (emptyRevert oracle spec worldWithTx))
      else executeRaw spec fn [] 0
  | .ok (.ordinary selector fn) =>
      if !fn.isPayable && tx.msgValue != 0 then
        .ok (.revert (emptyRevert oracle spec worldWithTx))
      else
        match decodeRaw selector fn bytes with
        | .unsupported reason => .error reason
        | .incomplete => .ok (.revert (emptyRevert oracle spec worldWithTx))
        | .ok bindings => executeRaw spec fn bindings selector

/-- The raw transaction entry with its post-state: decide with `planRaw`, credit `msg.value` to the
executing account, then run the selected body on the payload's own frame. The returned world is the
frame's world on success and the transaction frame (the credit undone) on any revert. -/
def denoteRawWithWorld (oracle : DenoteOracle) (spec : CompilationModel) (d : SourceDispatch)
    (bytes : List UInt8) (tx : DenoteTransaction) (initialWorld : Verity.ContractState)
    (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) :
    Except String (DenoteResult × Verity.ContractState) :=
  let entryWorld := withTransactionContext initialWorld tx
  match planRaw oracle spec d bytes tx initialWorld with
  | .error reason => .error reason
  | .ok (.revert result) => .ok (result, entryWorld)
  | .ok (.execute fn bindings selector) =>
      match creditIncomingValue entryWorld tx.msgValue with
      | .error reason => .error reason
      | .ok execWorld =>
          .ok (denoteSelectedWithWorld oracle spec fn bindings selector bytes entryWorld execWorld
            immutables byteCalls)

/-- The raw transaction entry: `denoteRawWithWorld` with the post-state dropped. -/
def denoteRaw (oracle : DenoteOracle) (spec : CompilationModel) (d : SourceDispatch)
    (bytes : List UInt8) (tx : DenoteTransaction) (initialWorld : Verity.ContractState)
    (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0) : Except String DenoteResult :=
  match denoteRawWithWorld oracle spec d bytes tx initialWorld byteCalls immutables with
  | .ok (result, _) => .ok result
  | .error reason => .error reason

/-- A zero value never changes the world. -/
theorem creditIncomingValue_zero (world : Verity.ContractState) :
    creditIncomingValue world 0 = .ok world := by
  simp [creditIncomingValue]

/-- A credit that would carry the executing account's balance past `2^256` fails closed. -/
theorem creditIncomingValue_overflow (world : Verity.ContractState) (value : Nat)
    (h : 2 ^ 256 ≤ world.selfBalance.val + value) :
    creditIncomingValue world value =
      .error "incoming transaction value overflows uint256 balance" := by
  unfold creditIncomingValue
  by_cases zero : value = 0
  · subst zero
    simp at h
    exact absurd h (Nat.not_le.mpr world.selfBalance.isLt)
  · simp [zero, h]

/-- A reverting body restores the world the frame was entered with. -/
theorem denoteSelectedWithWorld_revert_restores (oracle : DenoteOracle) (spec : CompilationModel)
    (fn : FunctionSpec) (bindings : Env) (selector : Nat) (bytes : List UInt8)
    (rollbackWorld execWorld : Verity.ContractState)
    (immutables : String → Verity.Core.Uint256) (byteCalls : ByteCallEnvironment)
    (result : DenoteResult) (world : Verity.ContractState)
    (h : denoteSelectedWithWorld oracle spec fn bindings selector bytes rollbackWorld execWorld
      immutables byteCalls = (result, world))
    (hf : result.success = false) :
    world = rollbackWorld := by
  unfold denoteSelectedWithWorld at h
  split at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [successResult] at hf
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [successResult] at hf
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [successResult] at hf
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- Any revert restores the transaction frame: the credited value is rolled back with the rest of
the execution. -/
theorem denoteRawWithWorld_revert_restores (oracle : DenoteOracle) (spec : CompilationModel)
    (d : SourceDispatch) (bytes : List UInt8) (tx : DenoteTransaction)
    (initialWorld : Verity.ContractState) (byteCalls : ByteCallEnvironment)
    (immutables : String → Verity.Core.Uint256) (result : DenoteResult)
    (world : Verity.ContractState)
    (h : denoteRawWithWorld oracle spec d bytes tx initialWorld byteCalls immutables
      = .ok (result, world))
    (hf : result.success = false) :
    world = withTransactionContext initialWorld tx := by
  unfold denoteRawWithWorld at h
  split at h
  · simp at h
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    rfl
  · generalize hcred : creditIncomingValue (withTransactionContext initialWorld tx) tx.msgValue
        = credited at h
    cases credited with
    | error reason =>
      simp only [hcred] at h
      cases h
    | ok execWorld =>
      simp only [hcred] at h
      exact denoteSelectedWithWorld_revert_restores oracle spec _ _ _ _ _ _ immutables byteCalls
        result _ (Except.ok.inj h) hf

/-- A contract with no fallback rejects a payload shorter than four bytes, and rejects it as an
exact empty revert rather than a decode of a padded word. -/
theorem denoteRaw_short_no_fallback_reverts (oracle : DenoteOracle) (spec : CompilationModel)
    (d : SourceDispatch) (bytes : List UInt8) (tx : DenoteTransaction)
    (world : Verity.ContractState) (byteCalls : ByteCallEnvironment)
    (immutables : String → Verity.Core.Uint256)
    (hlen : bytes.length < 4) (hfb : d.fallback = none) :
    ∃ result, denoteRaw oracle spec d bytes tx world byteCalls immutables = .ok result ∧
      result.success = false ∧ result.revertData = some [] := by
  obtain ⟨msg, hsel⟩ := d.selectRaw_short_no_fallback bytes hlen hfb
  refine ⟨emptyRevert oracle spec (withTransactionContext world tx), ?_, ?_, ?_⟩
  · rw [denoteRaw]
    simp [denoteRawWithWorld, planRaw, hsel]
  · simp [emptyRevert, revertedResult]
  · simp [emptyRevert, revertedResult]

/-- A nonzero value is refused before binding or execution when the selected entrypoint is not
payable. -/
theorem denoteRaw_nonpayable_value_reverts (oracle : DenoteOracle) (spec : CompilationModel)
    (d : SourceDispatch) (bytes : List UInt8) (tx : DenoteTransaction)
    (world : Verity.ContractState) (byteCalls : ByteCallEnvironment)
    (immutables : String → Verity.Core.Uint256) (fn : FunctionSpec)
    (hsel : d.selectRaw bytes = .ok (.fallback fn))
    (hpay : fn.isPayable = false) (hvalue : tx.msgValue ≠ 0) :
    ∃ result, denoteRaw oracle spec d bytes tx world byteCalls immutables = .ok result ∧
      result.success = false ∧ result.revertData = some [] := by
  refine ⟨emptyRevert oracle spec (withTransactionContext world tx), ?_, ?_, ?_⟩
  · rw [denoteRaw]
    simp [denoteRawWithWorld, planRaw, hsel, hpay, hvalue]
  · simp [emptyRevert, revertedResult]
  · simp [emptyRevert, revertedResult]

/-- A frame entered through raw bytes reports the payload's own length. -/
theorem withRawFrame_calldataSize (state : DenoteState) (bytes : List UInt8) :
    (withRawFrame state bytes).world.calldataSize = Verity.Core.Uint256.ofNat bytes.length := rfl

/-- A raw frame carries no word-shaped calldata: the raw view is the single source of truth. -/
theorem withRawFrame_calldata (state : DenoteState) (bytes : List UInt8) :
    (withRawFrame state bytes).world.calldata = [] := rfl

/-- A raw frame's selector is absent below four bytes: `0` here means "no selector", not selector
zero. -/
theorem withRawFrame_selector_short (state : DenoteState) (bytes : List UInt8)
    (hlen : bytes.length < 4) : (withRawFrame state bytes).selector = 0 := by
  simp [withRawFrame, hlen]

end Compiler.CompilationModel.Denote
