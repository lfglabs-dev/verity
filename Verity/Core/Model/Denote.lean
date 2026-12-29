import Verity.Core
import Verity.Core.Uint256
import Verity.Core.Int256
import Verity.Core.Model.Constants
import Verity.Core.Model.DynamicAbi
import Verity.Core.Model.Types
import Verity.Core.Model.PhysicalMemory
import Verity.Core.Model.ByteExternalCall
import Verity.Core.Model.Create2Opcode
import Verity.Core.Model.DenoteExternalCode


/-!
# Compiler-Free Denotation of the Deep Compilation Model (P2, one-AST refactor)

This module is the **canonical denotation** of the deep embedding in
`Verity.Core.Model.Types` (`Compiler.CompilationModel.Expr` / `Stmt` /
`FunctionSpec` / `CompilationModel`). It interprets a `FunctionSpec` directly
over `Verity.ContractState`, with no dependency on any `Compiler.*` module, so
that the executable shallow program can eventually be *derived* from the deep
model instead of being dual-emitted by the contract macro.

`Compiler.Proofs.IRGeneration.SourceSemantics` is currently the
proven-against-IR semantics. This file mirrors it decision-for-decision
(`evalExpr`, `evalExprList`, `execStmt`/`execStmtList`/`execForEachLoop`,
the storage read/write helpers, and `interpretFunction`), and the planned
`denote_eq_sourceSemantics` equivalence (P4) will make this the single
semantic definition.

## Intentional differences from `SourceSemantics`

1. **Oracle parameterization.** `SourceSemantics` reaches into compiler-only
   engines for two operations; here they are routed through a `DenoteOracle`
   structure that the proof layer instantiates with the real engines:
   - `mappingSlot` — `Compiler.Proofs.abstractMappingSlot` /
     `solidityMappingSlot` (`keccak256(abi.encode(key, baseSlot))`).
   - `keccakMemorySlice` — `SourceSemantics.keccakMemorySlice`
     (Keccak-256 of a word-aligned memory slice, for `Expr.keccak256`).
   Everything else (`calldataloadWord`, packed-bits masks, slot alias
   expansion, word normalization) is pure arithmetic and is replicated
   locally, byte-for-byte faithful to the originals.
2. **Event-less statement semantics only.** This file mirrors the event-less
   `execStmt`/`execStmtList` variants (not `execStmtWithEvents`): the
   `Stmt.emit` arm appends a `Verity.Event` whose `indexedArgs` are empty and
   whose data args are the raw resolved words — exactly
   `SourceSemantics.execStmt`'s `.emit` arm (which invokes the event helpers
   with an empty `EventDef` list). Consequently `denoteFunction` matches
   `SourceSemantics.interpretFunction` for specs whose event declarations do
   not affect encoding (in particular for `spec.events = []`); declared-event
   topic/scratch-memory modelling stays in the proof layer for now.
3. **Mutable word-array memory.** Memory-backed `uint256[]` locals use the
   compiler's paired `<name>_data_offset` / `<name>_length` bindings. Length
   and checked element reads are denoted against `ContractState.memory`, so
   preceding `mstore` statements (including `setMemoryArrayElement`) are
   observable to later reads and bounded loops.
4. **Mapping write storage view.** `SourceSemantics` threads address/uint
   keyed mapping writes through the proof-layer `IRStorageSlot`/`IRStorageWord`
   wrappers (which are `UInt256` with `2^256` modulus). Here the same fold is
   expressed directly on word-normalized `Nat` slots; the two are extensionally
   equal because `IRStorageSlot.ofNat`/`toNat` round-trip is `· % 2^256`.

## Outside the initial denotation fragment

Exactly the constructs `SourceSemantics` itself maps to `none`/`.revert`, apart
from the memory-backed word arrays intentionally widened here and
`Stmt.returnValues` (multi-word return recorded in
`DenoteState.observedReturnWords`, finished with `.stop`, and surfaced by
`denoteFunction` as `DenoteResult.returnWords` in source order).
Still outside: `arrayElementDynamic*`, `paramDynamic*`,
`forkIfAtLeast`, `mappingChain`
reads with zero or three-plus keys (one/two-key reads and writes are
supported), and every `Expr`/`Stmt` constructor not listed
in the arms below (raw calls, ABI re-encoding returns, ECM, unsafe Yul,
`matchAdt`, internal calls — internal-call semantics live in the separate
`*WithHelpers` interpreters and are not part of this fragment).
-/

namespace Compiler.ECM.ExternalCallModule

/-- Caller world committed by a successful ECM step.

    A state-writing module (`writesState = true`) commits the receipt's
    post-call world wholesale, matching the `call` clause of
    `StatefulExternal.Summary.interprets`.

    A read-only module (`writesState = false`) compiles to `staticcall`, which
    cannot change the external world — but it still writes its output into
    caller-local memory (e.g. `Precompiles.sha256MemoryModule` writes the
    32-byte digest at the caller-supplied output offset, so a following
    `.mload outputOffset` observes it in compiled code) and appends a journal
    entry to `calls` via `externalCall` / `denoteCallJournaled`.
    `writesState = false` therefore restores the caller world *except* for the
    modeled memory effects and the append-only call journal, both of which are
    taken from the receipt's post-call world when the receipt supplies one.

    This helper lives here rather than in `Verity.Core.Model.ECM` because that
    leaf module deliberately stays free of `Verity.Core` (it sits under
    `Compiler.CompilationModel.Types`, whose transitive closure must not
    change for `Verity.Macro.Types` dotted-notation resolution). -/
def committedWorld (mod : ExternalCallModule)
    (postCallWorld : Option Verity.ContractState) (callerWorld : Verity.ContractState) :
    Verity.ContractState :=
  if mod.writesState then postCallWorld.getD callerWorld
  else
    let pcw := postCallWorld.getD callerWorld
    { callerWorld with memory := pcw.memory, calls := pcw.calls }

end Compiler.ECM.ExternalCallModule

namespace Compiler.CompilationModel.Denote

open Compiler.CompilationModel

/-! ## Word-level helpers (mirroring `SourceSemantics`) -/

def wordNormalize (n : Nat) : Nat :=
  ((n : Verity.Core.Uint256) : Nat)

def uint8Modulus : Nat := 2 ^ 8

def boolWord (b : Bool) : Nat :=
  if b then 1 else 0

/-- Mirrors `Compiler.CompilationModel.packedMaskNat` (ValidationHelpers). -/
def packedMaskNat (packed : PackedBits) : Nat :=
  if packed.width >= 256 then
    Compiler.Constants.evmModulus - 1
  else
    (2 ^ packed.width) - 1

/-- Mirrors `Compiler.CompilationModel.packedBitsValid` (ValidationHelpers). -/
def packedBitsValid (packed : PackedBits) : Bool :=
  packed.width > 0 &&
  packed.width <= 256 &&
  packed.offset < 256 &&
  packed.offset + packed.width <= 256

/-- Mirrors `Compiler.Proofs.YulGeneration.selectorWord`. -/
def selectorWord (selector : Nat) : Nat :=
  (selector % Compiler.Constants.selectorModulus) * (2 ^ Compiler.Constants.selectorShift)

/-- The 32 calldata bytes at `offset` of a raw payload, zero-filled past its end: the raw path
reads the transaction's own bytes instead of a selector word plus a word list. -/
def rawCalldataloadWord (bytes : List UInt8) (offset : Nat) : Nat :=
  ((List.range 32).foldl (fun acc i => acc * 256 + (bytes.getD (offset + i) 0).toNat) 0) %
    Compiler.Constants.evmModulus

theorem rawCalldataloadWord_lt_evmModulus (bytes : List UInt8) (offset : Nat) :
    rawCalldataloadWord bytes offset < Compiler.Constants.evmModulus :=
  Nat.mod_lt _ (by decide)

/-- Mirrors `Compiler.Proofs.YulGeneration.calldataloadWord` (pure arithmetic). -/
def calldataloadWord (selector : Nat) (calldata : List Nat) (offset : Nat) : Nat :=
  if offset = 0 then
    selectorWord selector
  else if offset < 4 then
    0
  else
    let p := offset - 4
    let q := p / 32
    let r := p % 32
    if r = 0 then
      calldata.getD q 0 % Compiler.Constants.evmModulus
    else
      let hi := calldata.getD q 0 % Compiler.Constants.evmModulus
      let lo := calldata.getD (q + 1) 0 % Compiler.Constants.evmModulus
      ((hi % (2 ^ (8 * (32 - r)))) * (2 ^ (8 * r)) + lo / (2 ^ (8 * (32 - r)))) %
        Compiler.Constants.evmModulus

/-- Mirrors `Compiler.Proofs.YulGeneration.calldatacopyWritesAt`. -/
def calldatacopyWritesAt (dst size offset : Nat) : Prop :=
  dst ≤ offset ∧ offset < dst + 32 * (size / 32) ∧ (offset - dst) % 32 = 0

instance (dst size offset : Nat) : Decidable (calldatacopyWritesAt dst size offset) := by
  unfold calldatacopyWritesAt; infer_instance

/-- Mirrors `Compiler.Proofs.YulGeneration.calldatacopyMemoryPadded` (equal by
`Compiler.Proofs.YulGeneration.calldatacopyMemoryPadded_eq_denote`): EVM
`CALLDATACOPY(dst, src, size)` on a word grid at `dst`; complete destination words
are replaced and a final partial word preserves its untouched low bytes. `execStmt`
copies physical bytes instead (`ContractState.copyPhysicalMemory`). -/
def calldatacopyMemoryPadded (selector : Nat) (calldata : List Nat)
    (dst src size : Nat) (memory : Nat → Nat) (offset : Nat) : Nat :=
  if size % 32 ≠ 0 ∧ offset = dst + (size / 32) * 32 then
    let shift := 8 * (32 - size % 32)
    (calldataloadWord selector calldata (src + (size / 32) * 32) /
      2 ^ shift) * 2 ^ shift + memory offset % 2 ^ shift
  else if calldatacopyWritesAt dst size offset then
    calldataloadWord selector calldata (src + (offset - dst))
  else memory offset

/-- Mirrors `Compiler.Proofs.IRGeneration.returndataloadWord` (pure arithmetic):
byte-addressed word read from the EIP-211 returndata buffer, zero-extended past
the end. Unlike calldata there is no 4-byte selector prefix. -/
def returndataloadWord (returndata : List Nat) (offset : Nat) : Nat :=
  let q := offset / 32
  let r := offset % 32
  if r = 0 then
    returndata.getD q 0 % Compiler.Constants.evmModulus
  else
    let hi := returndata.getD q 0 % Compiler.Constants.evmModulus
    let lo := returndata.getD (q + 1) 0 % Compiler.Constants.evmModulus
    ((hi % (2 ^ (8 * (32 - r)))) * (2 ^ (8 * r)) + lo / (2 ^ (8 * (32 - r)))) %
      Compiler.Constants.evmModulus

/-- Mirrors `Compiler.Proofs.IRGeneration.returndatacopyMemoryPaddedUint256`:
complete destination words are replaced and a final partial word preserves its
untouched low bytes. `execStmt` copies physical bytes instead
(`ContractState.copyPhysicalMemory`). -/
def returndatacopyMemoryPaddedUint256 (returndata : List Nat)
    (dst src size : Nat) (memory : Nat → Verity.Core.Uint256) :
    Nat → Verity.Core.Uint256 :=
  fun offset => Verity.Core.Uint256.ofNat
    (if size % 32 ≠ 0 ∧ offset = dst + (size / 32) * 32 then
      let shift := 8 * (32 - size % 32)
      ((returndataloadWord returndata (src + (size / 32) * 32) /
        2 ^ shift) * 2 ^ shift + (memory offset).val % 2 ^ shift) %
          Compiler.Constants.evmModulus
    else if calldatacopyWritesAt dst size offset then
      returndataloadWord returndata (src + (offset - dst))
    else
      (memory offset).val)

/-! ## Slot alias expansion (mirroring `Compiler.CompilationModel.LayoutValidation`) -/

def dedupNatPreserve (xs : List Nat) : List Nat :=
  let rec go (seen : List Nat) : List Nat → List Nat
    | [] => []
    | x :: rest =>
        if seen.contains x then
          go seen rest
        else
          x :: go (x :: seen) rest
  go [] xs

def slotAliasForSource (sourceSlot : Nat) (range : SlotAliasRange) : Option Nat :=
  if range.sourceStart <= sourceSlot && sourceSlot <= range.sourceEnd then
    some (range.targetStart + (sourceSlot - range.sourceStart))
  else
    none

def derivedAliasSlotsForSource (sourceSlot : Nat) (ranges : List SlotAliasRange) : List Nat :=
  dedupNatPreserve (ranges.filterMap (slotAliasForSource sourceSlot))

def applySlotAliasRanges (fields : List Field) (ranges : List SlotAliasRange) : List Field :=
  let rec go (remaining : List Field) (idx : Nat) : List Field :=
    match remaining with
    | [] => []
    | f :: rest =>
        let sourceSlot := f.slot.getD idx
        let derivedAliases := derivedAliasSlotsForSource sourceSlot ranges
        let mergedAliases := dedupNatPreserve (f.aliasSlots ++ derivedAliases)
        ({ f with aliasSlots := mergedAliases } :: go rest (idx + 1))
  go fields 0

def effectiveFields (spec : CompilationModel) : List Field :=
  applySlotAliasRanges spec.fields spec.slotAliasRanges

/-! ## Oracle for compiler-engine dependencies -/

/-- Functions of the denotation that `SourceSemantics` implements with
compiler-only engines. The proof layer instantiates:
- `mappingSlot := Compiler.Proofs.abstractMappingSlot`
  (= `solidityMappingSlot`, i.e. `keccak256(abi.encode(key, baseSlot))`);
- `keccakMemorySlice := SourceSemantics.keccakMemorySlice`
  (Keccak-256 over the word-aligned memory slice `[offset, offset+size)`). -/
structure DenoteOracle where
  /-- Mapping storage slot derivation for base slot and key. -/
  mappingSlot : Nat → Nat → Nat
  /-- `keccak256(offset, size)` over word-addressed memory, as a 256-bit word. -/
  keccakMemorySlice : (Nat → Verity.Core.Uint256) → Nat → Nat → Nat

/-! ## Environment and runtime state -/

/-- Param/local bindings: innermost binding first, lookup by first match. -/
abbrev Env := List (String × Nat)

def bindValue (bindings : Env) (name : String) (value : Nat) : Env :=
  (name, value) :: bindings.filter (fun entry => entry.1 != name)

def bindValues (bindings : Env) : List String → List Nat → Env
  | [], _ => bindings
  | _ :: _, [] => bindings
  | name :: names, value :: values => bindValues (bindValue bindings name value) names values

def lookupValue (bindings : Env) (name : String) : Nat :=
  bindings.find? (fun entry => entry.1 == name) |>.map Prod.snd |>.getD 0

def lookupBinding? (bindings : Env) (name : String) : Option Nat :=
  bindings.find? (fun entry => entry.1 == name) |>.map Prod.snd

/-- Bounded in-place self-`delegatecall` dispatcher for `address(this).delegatecall(data)`.
Receives `(calldataBytes, callerWorld)` and returns either an instrumentation/fuel error
(failing closed as `.revert`) or `(success, postWorld, returndataBytes, touchedKeys)`.
On success, `postWorld` carries the child frame's committed storage, transient storage,
logs, balance, and account world while preserving caller-local memory and calldata.
On revert, `postWorld` is the rolled-back `callerWorld`. -/
abbrev SelfDelegateHandler :=
  List UInt8 → Verity.ContractState →
    Except String (Bool × Verity.ContractState × List UInt8 × List Verity.StorageKey)

/-- Outcome of an outlined internal helper (`isInternal := true`) call. -/
inductive InternalCallResult where
  | returned (world : Verity.ContractState) (values : List Nat)
  | haltedReturn (world : Verity.ContractState) (returnWords : Option (List Nat))
      (returnBytes : Option (List UInt8)) (observedStop : Bool)
  | reverted
  | revertedWithData (data : List UInt8)

/-- Bounded in-place dispatcher for outlined `isInternal := true` helpers
(`Stmt.internalCall` / `Stmt.internalCallAssign`). Receives `(helperName, argWords, callerWorld)`
and executes the helper in the same physical memory / storage / calldata frame. -/
abbrev InternalCallHandler :=
  String → List Nat → Verity.ContractState → InternalCallResult

/-- Explicit external execution boundary shared by public and traced callers.
The default supplies no adversary: unsupported/unconfigured calls fail closed. -/
structure ByteCallEnvironment where
  adversary : Option (ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) := none
  gas : Option Nat := none
  selfDelegate : Option SelfDelegateHandler := none

/-- Mirrors `SourceSemantics.RuntimeState`. -/
structure DenoteState where
  world : Verity.ContractState
  immutable : String → Verity.Core.Uint256 := fun _ => 0
  bindings : Env
  selector : Nat := 0
  externalCallSucceeded : Nat → Bool := fun _ => false
  externalCallReturnValues : Nat → List Nat := fun _ => []
  externalCallPostWorld : Nat → Option Verity.ContractState := fun _ => none
  /-- Bytes a failed call step reverts with; mirrors `ExternalCallOutcome.revertData`. -/
  externalCallRevertData : Nat → List UInt8 := fun _ => []
  externalCallIndex : Nat := 0
  /-- Explicit byte-call environment. Missing instrumentation fails closed. -/
  byteCallAdversary : Option (ByteExternalCall.Adversary Verity.ContractState Verity.StorageKey) := none
  /-- Gas allowance supplied by the call-boundary instrument, not estimated. -/
  byteCallGas : Option Nat := none
  /-- The transaction's exact calldata bytes when this frame was entered through the raw byte
      path. `none` keeps the legacy word-shaped calldata; `some []` is a genuinely empty payload,
      which the word view cannot distinguish from an absent one. -/
  rawCalldata : Option (List UInt8) := none
  /-- First-class in-place self-`delegatecall` dispatcher for `address(this).delegatecall`. -/
  selfDelegate : Option SelfDelegateHandler := none
  /-- First-class in-place dispatcher for outlined `isInternal := true` helpers. -/
  internalCall : Option InternalCallHandler := none
  byteCallAccesses : List Verity.StorageKey := []
  /-- Words produced by `Stmt.returnValues`, in source order.
      `none` means this frame has not executed a multi-value return.
      The proof semantics records the words here and finishes with `.stop`;
      panic payloads are carried separately by `StmtOutcome.revertWithData`. -/
  observedReturnWords : Option (List Nat) := none
  /-- Exact bytes of a byte-level success return (`Stmt.returnReturndata`: the last call's
      returndata, any length). The frame finishes with `.stop`; `none` means no such return. -/
  observedReturnBytes : Option (List UInt8) := none
  /-- The current frame executed `Stmt.stop`, whose EVM response is empty.
      Kept separate from the legacy return-word projection. -/
  observedStop : Bool := false
  /-- Declarations needed for exact custom-error ABI encoding. -/
  errors : List ErrorDef := []

/-- Mirrors `SourceSemantics.StmtResult`. -/
inductive StmtOutcome where
  | continue (state : DenoteState)
  | stop (state : DenoteState)
  | return (value : Nat) (state : DenoteState)
  | revert
  /-- An explicitly observed EVM revert payload. The legacy `revert` arm also
      represents unsupported evaluation, so differential tests must not invent
      bytes for it. -/
  | revertWithData (data : List UInt8)

/-- Canonical big-endian ABI word bytes. -/
def wordBytes (value : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (value / 2^(8*(31-i)) % 256)

/-- The bytes `revertReturndata` (`returndatacopy(0, 0, returndatasize())` then
`revert(0, returndatasize())`) returns from a buffer of words. `returndatasize()` is a
256-bit word, so the copied length is `32 * |words|` modulo `2^256`; for any buffer an
EVM can hold that is the whole buffer. -/
def returndataRevertBytes (words : List Nat) : List UInt8 :=
  (words.flatMap wordBytes).take (32 * words.length % 2 ^ 256)

/-- Exact Solidity `Panic(uint256)` revert encoding. -/
def panicBytes (code : Nat) : List UInt8 :=
  [0x4e, 0x48, 0x7b, 0x71] ++ wordBytes code

/-- Exact ABI Error(string) bytes for a UTF-8 model message. -/
def errorStringBytes (message : String) : List UInt8 :=
  let bytes := message.toUTF8.data.toList
  [0x08, 0xc3, 0x79, 0xa0] ++ wordBytes 32 ++ wordBytes bytes.length ++ bytes ++
    List.replicate ((32 - bytes.length % 32) % 32) 0

/-- Canonical signatures for the scalar custom-error fragment. Unsupported
ABI types return none rather than being approximated as words. -/
def errorScalarType : ParamType → Option String
  | .uint256 => some "uint256"
  | .uint8 => some "uint8"
  | .uint16 => some "uint16"
  | .uintN bits => if 0 < bits && bits ≤ 256 && bits % 8 == 0 then some s!"uint{bits}" else none
  | .address => some "address"
  | .bool => some "bool"
  | .bytes32 => some "bytes32"
  | _ => none

/-- Custom-error parameter signatures: the scalar fragment plus `bytes1`..`bytes31`
and `int8`..`int256`. Kept separate from `errorScalarType`, which also gates event
parameters. -/
def customErrorScalarType : ParamType → Option String
  | .bytesN n => if 0 < n && n < 32 then some s!"bytes{n}" else none
  | .int256 => some "int256"
  | .intN bits => if 0 < bits && bits ≤ 256 && bits % 8 == 0 then some s!"int{bits}" else none
  | ty => errorScalarType ty

/-- An `intN` word is canonical when it is the two's-complement sign extension of its
low `bits` bits: below `2^(bits-1)` (nonnegative) or at least `2^256 - 2^(bits-1)`
(negative). -/
def signedWordCanonical (bits value : Nat) : Bool :=
  0 < bits && bits ≤ 256 && bits % 8 == 0 && value < 2^256 &&
    (value < 2^(bits - 1) || 2^256 - 2^(bits - 1) ≤ value)

/-- Canonical narrow ABI words: a `bytesN` value is left-aligned (its low `32 - n`
bytes are zero), a signed value is already sign-extended (`signedWordCanonical`).
The importer requires custom-error literal arguments to be canonical; the model
itself encodes any word (`customErrorArgWord`). -/
def errorScalarValueValid (ty : ParamType) (value : Nat) : Bool :=
  match ty with
  | .uint256 | .bytes32 => value < 2^256
  | .bytesN n => 0 < n && n < 32 && value < 2^256 && value % 2^(8 * (32 - n)) == 0
  | .int256 => value < 2^256
  | .intN bits => signedWordCanonical bits value
  | .uint8 => value < 2^8
  | .uint16 => value < 2^16
  | .uintN bits => 0 < bits && bits ≤ 256 && bits % 8 == 0 && value < 2^bits
  | .address => value < 2^160
  | .bool => value ≤ 1
  | _ => false

/-- The ABI word a custom-error argument is encoded as: the compiler's
`encodeStaticCustomErrorArg` applied to the argument word. Narrow types are masked
(`uintN`, `bytesN`, `address`), signed types sign-extended from their width (`intN`),
`bool` collapsed to `0`/`1`; full-width types pass the word through. A noncanonical
word is therefore encoded as the bytecode encodes it, not rejected. -/
def customErrorArgWord (ty : ParamType) (value : Nat) : Nat :=
  let word := value % 2 ^ 256
  match ty with
  | .uint8 => word &&& 255
  | .uint16 => word &&& 65535
  | .uintN bits => word &&& (2 ^ bits - 1)
  | .intN bits =>
      (Verity.Core.Uint256.signextend (.ofNat (bits / 8 - 1)) (.ofNat word)).val
  | .bytesN n => word &&& ((2 ^ (8 * n) - 1) * 2 ^ (8 * (32 - n)))
  | .address => word &&& Compiler.Constants.addressMask
  | .bool => if word = 0 then 0 else 1
  | _ => word

/-- Reconstruct a byte slice as word-addressed EVM memory for the existing hash
oracle. The temporary buffer is not a mutation of the contract world. -/
def signatureMemory (bytes : List UInt8) (offset : Nat) : Verity.Core.Uint256 :=
  Verity.Core.Uint256.ofNat ((List.range 32).foldl
    (fun word index => word * 256 + ((bytes[offset + index]?).getD 0).toNat) 0)

/-- Exact selector and argument words for a uniquely resolved scalar error, each
argument encoded by `customErrorArgWord` as the compiled code encodes it.
Hash faithfulness has the same explicit oracle boundary as model keccak256. -/
def customErrorBytes (oracle : DenoteOracle) (errors : List ErrorDef)
    (name : String) (values : List Nat) : Option (List UInt8) := do
  let [definition] := errors.filter (·.name == name) | none
  if definition.params.length != values.length then none else do
    let types ← definition.params.mapM customErrorScalarType
    let signature := name ++ "(" ++ String.intercalate "," types ++ ")"
    let bytes := signature.toUTF8.data.toList
    let hash := oracle.keccakMemorySlice (signatureMemory bytes) 0 bytes.length
    let selector := (wordBytes hash).take 4
    return selector ++
      (definition.params.zip values).flatMap fun pair => wordBytes (customErrorArgWord pair.1 pair.2)

theorem wordBytes_length (value : Nat) : (wordBytes value).length = 32 := by
  simp [wordBytes]

theorem panicBytes_length (code : Nat) : (panicBytes code).length = 36 := by
  simp [panicBytes, wordBytes_length]

/-! ## Storage read helpers (mirroring `SourceSemantics`) -/

def fieldUsesAddressStorage (field : Field) : Bool :=
  match field.ty with
  | .address => true
  | _ => false

def fieldUsesDynamicArrayStorage (field : Field) : Bool :=
  match field.ty with
  | .dynamicArray _ => true
  | _ => false

def findResolvedFieldAtStorageSlot (fields : List Field) (isTransient : Bool)
    (slot : Nat) : Option Field :=
  let rec go (remaining : List Field) (idx : Nat) : Option Field :=
    match remaining with
    | [] => none
    | field :: rest =>
        let resolvedSlot := field.slot.getD idx
        if field.isTransient == isTransient &&
            (wordNormalize resolvedSlot = wordNormalize slot ||
            (field.aliasSlots.map wordNormalize).contains (wordNormalize slot)) then
          some field
        else
          go rest (idx + 1)
  go fields 0

def findResolvedFieldAtSlot (fields : List Field) (slot : Nat) : Option Field :=
  findResolvedFieldAtStorageSlot fields false slot

def findDynamicArrayElementAtSlot (oracle : DenoteOracle)
    (fields : List Field) (world : Verity.ContractState) (targetSlot : Nat) : Option Nat :=
  let rec scanElements (baseSlot : Nat) : List Verity.Core.Uint256 → Nat → Option Nat
    | [], _ => none
    | value :: rest, idx =>
        if oracle.mappingSlot baseSlot idx = wordNormalize targetSlot then
          some value.val
        else
          scanElements baseSlot rest (idx + 1)
  let rec go (remaining : List Field) (idx : Nat) : Option Nat :=
    match remaining with
    | [] => none
    | field :: rest =>
        let resolvedSlot := field.slot.getD idx
        match field.ty with
        | .dynamicArray _ =>
            match scanElements resolvedSlot (world.readArray resolvedSlot) 0 with
            | some value => some value
            | none => go rest (idx + 1)
        | _ => go rest (idx + 1)
  go fields 0

def encodeStorageAt (oracle : DenoteOracle)
    (fields : List Field) (world : Verity.ContractState) (slot : Nat) : Nat :=
  match findResolvedFieldAtSlot fields slot with
  | some field =>
      if fieldUsesAddressStorage field then
        (world.readAddrSlot slot).val
      else if fieldUsesDynamicArrayStorage field then
        (world.readArray slot).length
      else
        (world.readSlot slot).val
  | none =>
      match findDynamicArrayElementAtSlot oracle fields world slot with
      | some value => value
      | none => (world.readSlot slot).val

def encodeStorage (oracle : DenoteOracle)
    (spec : CompilationModel) (world : Verity.ContractState) : Nat → Nat :=
  encodeStorageAt oracle (effectiveFields spec) world

/-! ## Storage write helpers (mirroring `SourceSemantics`) -/

def writeUintSlots (world : Verity.ContractState) (slots : List Nat) (value : Nat) :
    Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let targets := slots.map wordNormalize
  world.writePhysicalSlots targets word

def writeStorageWordSlots (world : Verity.ContractState) (slots : List Nat)
    (wordOffset value : Nat) : Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let addr := Verity.wordToAddress word
  let targets := slots.map (fun slot => wordNormalize (slot + wordOffset))
  (world.writePhysicalSlots targets word).writeAddrSlots targets addr

def writeAddressSlots (world : Verity.ContractState) (slots : List Nat) (value : Nat) :
    Verity.ContractState :=
  let addr := Verity.wordToAddress (value : Verity.Core.Uint256)
  let targets := slots.map wordNormalize
  world.writeAddrSlots targets addr

def fieldIsTransient (fields : List Field) (name : String) : Bool :=
  match findFieldWithResolvedSlot fields name with
  | some (field, _) => field.isTransient
  | none => false

def readFieldWord (world : Verity.ContractState) (field : Field) (slot : Nat) :
    Verity.Core.Uint256 :=
  if field.isTransient then
    world.readTransient (wordNormalize slot)
  else
    world.readSlot (wordNormalize slot)

def writeTransientTargets (world : Verity.ContractState) (targets : List Nat) (value : Nat) :
    Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let targets := targets.map wordNormalize
  world.writeTransientSlots targets word

def packedWordWrite (current value : Nat) (packed : PackedBits) : Nat :=
  let maskNat := packedMaskNat packed
  let shiftedMaskNat := maskNat * (2 ^ packed.offset)
  let packedValue := Verity.Core.Uint256.and value maskNat
  let cleared := Verity.Core.Uint256.and current (Verity.Core.Uint256.not shiftedMaskNat)
  (Verity.Core.Uint256.or cleared (Verity.Core.Uint256.shl packed.offset packedValue)).val

def writeUintFieldSlots (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (value : Nat) :
    Verity.ContractState :=
  match findFieldWithResolvedSlot fields fieldName with
  | some (field, _) =>
      match field.packedBits with
      | some packed =>
          let targets := slots.map wordNormalize
          if field.isTransient then
            world.modifyTransientSlots targets
              (fun current => packedWordWrite current.val value packed)
          else
            world.modifyPhysicalSlots targets
              (fun current => packedWordWrite current.val value packed)
      | none =>
          if field.isTransient then writeTransientTargets world slots value
          else writeUintSlots world slots value
  | none => writeUintSlots world slots value

def writeStorageWordFieldSlots (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (wordOffset value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    writeTransientTargets world (slots.map (fun slot => slot + wordOffset)) value
  else
    writeStorageWordSlots world slots wordOffset value

def writeAddressFieldSlots (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    writeTransientTargets world slots (Verity.wordToAddress (value : Verity.Core.Uint256)).val
  else
    writeAddressSlots world slots value

def writeMappingTargets (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (targets : List Nat) (value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    writeTransientTargets world targets value
  else
    let word : Verity.Core.Uint256 := value
    world.writePhysicalSlots (targets.map wordNormalize) word

/-- Nat-level rendering of `Compiler.Proofs.abstractStoreMappingEntry` over a
word-normalized storage view (see header note 3). -/
def storeMappingEntryNat (oracle : DenoteOracle)
    (storage : Nat → Nat) (baseSlot key value : Nat) : Nat → Nat :=
  fun s =>
    if s = wordNormalize (oracle.mappingSlot baseSlot key) then
      wordNormalize value
    else
      storage s

/-- Word-normalized flat-storage view of the world, the Nat-level analogue of
`SourceSemantics`' `IRStorageSlot → IRStorageWord` round-trip. -/
def storageNatView (world : Verity.ContractState) : Nat → Nat :=
  fun s => (world.readSlot (wordNormalize s)).val

def writeAddressKeyedMappingSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key value : Nat) :
    Verity.ContractState :=
  match slots with
  | [] => world
  | slot :: _ =>
      let keyAddr := Verity.wordToAddress (key : Verity.Core.Uint256)
      let word : Verity.Core.Uint256 := value
      let flatStorage :=
        slots.foldl
          (fun current slot => storeMappingEntryNat oracle current slot key value)
          (storageNatView world)
      (world.withStorageChannel
          (fun _ => fun s => ((flatStorage (wordNormalize s) : Verity.Core.Uint256)))).writeMap
        slot keyAddr word

def mappingSlotChain (oracle : DenoteOracle) (baseSlot : Nat) (keys : List Nat) : Nat :=
  keys.foldl oracle.mappingSlot baseSlot

def writeAddressKeyedMappingChainSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots keys : List Nat) (value : Nat) :
    Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let targets := slots.map (fun slot => wordNormalize (mappingSlotChain oracle slot keys))
  world.writePhysicalSlots targets word

def writeAddressKeyedMappingWordSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key wordOffset value : Nat) :
    Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let targets :=
    slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key + wordOffset))
  world.writePhysicalSlots targets word

def readFixedUint128ArrayElement
    (world : Verity.ContractState) (slot size index : Nat) : Option Nat :=
  if index < size then
    let word := (world.storage (wordNormalize (slot + index / 2))).val
    some (Verity.Core.Uint256.and
      (Verity.Core.Uint256.shr ((index % 2) * 128) word)
      ((2 ^ 128 - 1 : Nat))).val
  else
    none

def writeFixedUint128ArrayElementSlots
    (world : Verity.ContractState) (slots : List Nat) (size index value : Nat) :
    Option Verity.ContractState :=
  if index < size then
    let offset := (index % 2) * 128
    let packed : PackedBits := { offset := offset, width := 128 }
    let targets := slots.map (fun slot => wordNormalize (slot + index / 2))
    some (world.modifyPhysicalSlots targets
      (fun current => packedWordWrite current.val value packed))
  else
    none

def writeAddressKeyedMappingPackedWordSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key wordOffset : Nat)
    (packed : PackedBits) (value : Nat) :
    Verity.ContractState :=
  let targets :=
    slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key + wordOffset))
  world.modifyPhysicalSlots targets
    (fun current => packedWordWrite current.val value packed)

def writeAddressKeyedMappingPackedWordFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key wordOffset : Nat)
    (packed : PackedBits) (value : Nat) :
    Verity.ContractState :=
  let targets := slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key + wordOffset))
  if fieldIsTransient fields fieldName then
    world.modifyTransientSlots targets
      (fun current => packedWordWrite current.val value packed)
  else
    writeAddressKeyedMappingPackedWordSlots oracle world slots key wordOffset packed value

def writeUintKeyedMappingSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key value : Nat) :
    Verity.ContractState :=
  match slots with
  | [] => world
  | slot :: _ =>
      let keyWord : Verity.Core.Uint256 := key
      let word : Verity.Core.Uint256 := value
      let flatStorage :=
        slots.foldl
          (fun current slot => storeMappingEntryNat oracle current slot key value)
          (storageNatView world)
      (world.withStorageChannel
          (fun _ => fun s => ((flatStorage (wordNormalize s) : Verity.Core.Uint256)))).writeMapUint
        slot keyWord word

def writeAddressKeyedMapping2Slots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 value : Nat) :
    Verity.ContractState :=
  match slots with
  | [] => world
  | slot :: _ =>
      let key1Addr := Verity.wordToAddress (key1 : Verity.Core.Uint256)
      let key2Addr := Verity.wordToAddress (key2 : Verity.Core.Uint256)
      let word : Verity.Core.Uint256 := value
      let flatStorage :=
        slots.foldl
          (fun current slot =>
            storeMappingEntryNat oracle current (oracle.mappingSlot slot key1) key2 value)
          (storageNatView world)
      (world.withStorageChannel
          (fun _ => fun s => ((flatStorage (wordNormalize s) : Verity.Core.Uint256)))).writeMap2
        slot key1Addr key2Addr word

def writeAddressKeyedMapping2WordSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 wordOffset value : Nat) :
    Verity.ContractState :=
  let word : Verity.Core.Uint256 := value
  let targets := slots.map (fun slot =>
    wordNormalize
      (oracle.mappingSlot (oracle.mappingSlot slot key1) key2 + wordOffset))
  world.writePhysicalSlots targets word

def writeAddressKeyedMappingWordFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key wordOffset value : Nat) :
    Verity.ContractState :=
  let targets := slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key + wordOffset))
  writeMappingTargets fields fieldName world targets value

def writeAddressKeyedMappingFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    let targets := slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key))
    writeTransientTargets world targets value
  else
    writeAddressKeyedMappingSlots oracle world slots key value

def writeAddressKeyedMappingChainFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots keys : List Nat) (value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    let targets := slots.map (fun slot => wordNormalize (keys.foldl oracle.mappingSlot slot))
    writeTransientTargets world targets value
  else
    writeAddressKeyedMappingChainSlots oracle world slots keys value

def writeAddressKeyedMapping2WordFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 wordOffset value : Nat) :
    Verity.ContractState :=
  let targets := slots.map (fun slot =>
    wordNormalize (oracle.mappingSlot (oracle.mappingSlot slot key1) key2 + wordOffset))
  writeMappingTargets fields fieldName world targets value

def writeUintKeyedMappingFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    let targets := slots.map (fun slot => wordNormalize (oracle.mappingSlot slot key))
    writeTransientTargets world targets value
  else
    writeUintKeyedMappingSlots oracle world slots key value

def writeAddressKeyedMapping2FieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 value : Nat) :
    Verity.ContractState :=
  if fieldIsTransient fields fieldName then
    let targets := slots.map (fun slot =>
      wordNormalize (oracle.mappingSlot (oracle.mappingSlot slot key1) key2))
    writeTransientTargets world targets value
  else
    writeAddressKeyedMapping2Slots oracle world slots key1 key2 value

def writeAddressKeyedMapping2PackedWordSlots (oracle : DenoteOracle)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 wordOffset : Nat)
    (packed : PackedBits) (value : Nat) :
    Verity.ContractState :=
  let targets := slots.map (fun slot =>
    wordNormalize
      (oracle.mappingSlot (oracle.mappingSlot slot key1) key2 + wordOffset))
  world.modifyPhysicalSlots targets
    (fun current => packedWordWrite current.val value packed)

def writeAddressKeyedMapping2PackedWordFieldSlots (oracle : DenoteOracle)
    (fields : List Field) (fieldName : String)
    (world : Verity.ContractState) (slots : List Nat) (key1 key2 wordOffset : Nat)
    (packed : PackedBits) (value : Nat) :
    Verity.ContractState :=
  let targets := slots.map (fun slot =>
    wordNormalize (oracle.mappingSlot (oracle.mappingSlot slot key1) key2 + wordOffset))
  if fieldIsTransient fields fieldName then
    world.modifyTransientSlots targets
      (fun current => packedWordWrite current.val value packed)
  else
    writeAddressKeyedMapping2PackedWordSlots oracle world slots key1 key2 wordOffset packed value

def storageArraySetAt :
    List Verity.Core.Uint256 → Nat → Verity.Core.Uint256 → Option (List Verity.Core.Uint256)
  | [], _, _ => none
  | _ :: rest, 0, value => some (value :: rest)
  | head :: rest, idx + 1, value => do
      let updatedRest ← storageArraySetAt rest idx value
      some (head :: updatedRest)

def storageArrayDropLast? : List Verity.Core.Uint256 → Option (List Verity.Core.Uint256)
  | [] => none
  | [_] => some []
  | head :: rest => do
      let updatedRest ← storageArrayDropLast? rest
      some (head :: updatedRest)

def writeStorageArray (world : Verity.ContractState) (slot : Nat)
    (values : List Verity.Core.Uint256) : Verity.ContractState :=
  world.writeArray slot values

/-- Ceiling-division helper matching Solidity's `Math256.ceilDiv`. -/
def ceilDivVal (lhs rhs : Verity.Core.Uint256) : Nat :=
  if lhs == 0 then 0 else ((lhs - 1) / rhs + 1).val

def dynamicArrayBinding? (bindings : Env) (name : String) :
    Option (Nat × Nat) :=
  DynamicAbi.dynamicArrayBinding? bindings name

/-- ABI-encoded `32 :: length :: paddedDataWords` payload for `Stmt.returnBytes name`.
    When `fromMemory` is true (`name.startsWith "_verity_memret_"`), reads 32-byte words from
    `memory`; otherwise reads from `calldata`. Zero-pads the final partial word on the
    right to 32 bytes, matching the Yul `calldatacopy`/memory-copy + zero-fill emitted by
    `Compile.compileStmt` for `Stmt.returnBytes`. -/
def returnBytesWords (selector : Nat) (calldata : List Nat)
    (memory : Nat → Verity.Core.Uint256) (fromMemory : Bool) (dataOffset length : Nat) :
    List Nat :=
  let wordCount := (length + 31) / 32
  let words := (List.range wordCount).map fun idx =>
    let offset := wordNormalize (dataOffset + 32 * idx)
    let raw :=
      if fromMemory then
        (memory offset).val
      else
        calldataloadWord selector calldata offset
    if idx + 1 == wordCount && length % 32 != 0 then
      let shift := 8 * (32 - length % 32)
      (raw / (2 ^ shift)) * (2 ^ shift)
    else
      raw
  32 :: wordNormalize length :: words

abbrev arrayElement? := DynamicAbi.arrayElement?

abbrev externalCalldataSize :=
  DynamicAbi.externalCalldataSize

abbrev externalWordAt? :=
  DynamicAbi.externalWordAt?

abbrev arrayElementDynamicHeadOffset? :=
  DynamicAbi.arrayElementDynamicHeadOffset?

abbrev arrayElementDynamicWord? :=
  DynamicAbi.arrayElementDynamicWord?

abbrev arrayElementDynamicMemberLength? :=
  DynamicAbi.arrayElementDynamicMemberLength?

abbrev arrayElementDynamicMemberDataOffset? :=
  DynamicAbi.arrayElementDynamicMemberDataOffset?

abbrev arrayElementDynamicMemberElement? :=
  DynamicAbi.arrayElementDynamicMemberElement?

/-! ## Expression denotation (mirrors `SourceSemantics.evalExpr` arm-for-arm) -/

def evalExpr (oracle : DenoteOracle) (fields : List Field) (state : DenoteState) :
    Expr → Option Nat
  | .memoryArrayLength name =>
      lookupBinding? state.bindings s!"{name}_length"
  | .memoryArrayElement name index => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      if idx < length then
        some (state.world.memory (wordNormalize (dataOffset + 32 * idx))).val
      else
        none
  | .arrayLength name =>
      lookupBinding? state.bindings s!"{name}_length"
  | .arrayElement name index => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElement? state.selector state.world.calldata dataOffset length idx
  | .dynamicBytesEq lhsName rhsName => do
      let (lhsOffset, lhsLength) ← dynamicArrayBinding? state.bindings lhsName
      let (rhsOffset, rhsLength) ← dynamicArrayBinding? state.bindings rhsName
      some (boolWord (DynamicAbi.dynamicBytesEqCalldata state.selector state.world.calldata
        lhsOffset lhsLength rhsOffset rhsLength))
  | .arrayElementDynamicDataOffset name index => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElementDynamicHeadOffset? state.selector state.world.calldata dataOffset length idx
  | .arrayElementDynamicMemberLength name index wordOffset => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElementDynamicMemberLength?
        state.selector state.world.calldata dataOffset length idx wordOffset
  | .arrayElementDynamicMemberDataOffset name index wordOffset => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElementDynamicMemberDataOffset?
        state.selector state.world.calldata dataOffset length idx wordOffset
  | .arrayElementDynamicMemberElement name index wordOffset innerIndex => do
      let idx ← evalExpr oracle fields state index
      let innerIdx ← evalExpr oracle fields state innerIndex
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElementDynamicMemberElement?
        state.selector state.world.calldata dataOffset length idx wordOffset innerIdx
  | .paramDynamicMemberLength _ _ => none
  | .paramDynamicMemberDataOffset _ _ => none
  | .paramDynamicMemberElement _ _ _ => none
  | .paramDynamicStaticComposite _ _ => none
  | .literal n => some (wordNormalize n)
  | .param name => some (lookupValue state.bindings name)
  | .immutable name => some (state.immutable name).val
  | .storage fieldName =>
      match findFieldWithResolvedSlot fields fieldName with
      | some (field, slot) =>
          let rawWord := (readFieldWord state.world field slot).val
          match field.packedBits with
          | none => some rawWord
          | some packed =>
              some (Verity.Core.Uint256.and
                (Verity.Core.Uint256.shr packed.offset rawWord)
                (packedMaskNat packed)).val
      | none => none
  | .storageAddr fieldName =>
      match findFieldWithResolvedSlot fields fieldName with
      | some (field, slot) =>
          if field.isTransient then
            some (state.world.readTransient (wordNormalize slot)).val
          else
            some (state.world.readAddrSlot (wordNormalize slot)).val
      | none => none
  | .storageArrayLength fieldName =>
      match findFieldWithResolvedSlot fields fieldName with
      | some ({ ty := .dynamicArray _, .. }, slot) => some (state.world.readArray slot).length
      | _ => none
  | .storageArrayElement fieldName index => do
      let idx ← evalExpr oracle fields state index
      match findFieldWithResolvedSlot fields fieldName with
      | some ({ ty := .dynamicArray _, .. }, slot) =>
          match (state.world.readArray slot)[idx]? with
          | some value => some value.val
          | none => none
      | some ({ ty := .fixedArrayUint128 size, .. }, slot) =>
          readFixedUint128ArrayElement state.world slot size idx
      | some (field@{ ty := .uint256, .. }, _) =>
          some (readFieldWord state.world field idx).val
      | _ => none
  | .caller => some state.world.sender.val
  | .contractAddress => some state.world.thisAddress.val
  | .txOrigin => some state.world.txOrigin.val
  | .chainid => some state.world.chainId.val
  | .msgValue => some state.world.msgValue.val
  | .selfBalance => some state.world.selfBalance.val
  | .blockTimestamp => some state.world.blockTimestamp.val
  | .blockNumber => some state.world.blockNumber.val
  | .blobbasefee => some state.world.blobBaseFee.val
  | .baseFee => some state.world.baseFee.val
  | .gasPrice => some state.world.gasPrice.val
  | .calldatasize => some state.world.calldataSize.val
  -- Mirrors `SourceSemantics.evalExpr`: `returndatasize()` in bytes.
  | .returndataSize => some state.world.returndataSize
  | .localVar name => some (lookupValue state.bindings name)
  | .add a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (lhs + rhs).val
  | .sub a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (lhs - rhs).val
  | .mul a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (lhs * rhs).val
  | .div a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (lhs / rhs).val
  | .mod a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (lhs % rhs).val
  | .bitAnd a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.and lhs rhs).val
  | .bitOr a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.or lhs rhs).val
  | .bitXor a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.xor lhs rhs).val
  | .bitNot a => do
      let value ← evalExpr oracle fields state a
      pure (Verity.Core.Uint256.not value).val
  | .eq a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (lhs = rhs)))
  | .ge a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (rhs ≤ lhs)))
  | .gt a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (rhs < lhs)))
  | .lt a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (lhs < rhs)))
  | .le a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (lhs ≤ rhs)))
  | .logicalAnd a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (lhs != 0) && decide (rhs != 0)))
  | .logicalOr a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (lhs != 0) || decide (rhs != 0)))
  | .logicalNot a => do
      let value ← evalExpr oracle fields state a
      pure (boolWord (decide (value = 0)))
  | .min a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (if lhs ≤ rhs then lhs else rhs)
  | .max a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (if rhs ≤ lhs then lhs else rhs)
  | .wMulDown a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      let wad : Verity.Core.Uint256 := 1000000000000000000
      pure ((lhs * rhs) / wad).val
  | .wDivUp a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      let wad : Verity.Core.Uint256 := 1000000000000000000
      pure (((lhs * wad) + (rhs - 1)) / rhs).val
  | .ceilDiv a b => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      pure (ceilDivVal lhs rhs)
  | .mulDivDown a b c => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      let denom : Verity.Core.Uint256 := ← evalExpr oracle fields state c
      pure ((lhs * rhs) / denom).val
  | .mulDivUp a b c => do
      let lhs : Verity.Core.Uint256 := ← evalExpr oracle fields state a
      let rhs : Verity.Core.Uint256 := ← evalExpr oracle fields state b
      let denom : Verity.Core.Uint256 := ← evalExpr oracle fields state c
      pure (((lhs * rhs) + (denom - 1)) / denom).val
  | .ite cond thenVal elseVal => do
      let condVal ← evalExpr oracle fields state cond
      if condVal != 0 then
        evalExpr oracle fields state thenVal
      else
        evalExpr oracle fields state elseVal
  | .forkIfAtLeast _ _ _ => none
  | .shl shift value => do
      let shiftVal ← evalExpr oracle fields state shift
      let wordVal ← evalExpr oracle fields state value
      pure (Verity.Core.Uint256.shl shiftVal wordVal).val
  | .shr shift value => do
      let shiftVal ← evalExpr oracle fields state shift
      let wordVal ← evalExpr oracle fields state value
      pure (Verity.Core.Uint256.shr shiftVal wordVal).val
  | .slt a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs) : Int) <
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs) : Int))))
  | .sgt a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (boolWord (decide (
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs) : Int) <
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs) : Int))))
  | .sdiv a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Int256.div
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val
  | .smod a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Int256.mod
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val
  | .sar a b => do
      let lhs ← evalExpr oracle fields state a
      let rhs ← evalExpr oracle fields state b
      pure (Verity.Core.Int256.sar
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat lhs))
        (Verity.Core.Int256.ofUint256 (Verity.Core.Uint256.ofNat rhs))).toUint256.val
  | .byte a b => do
      let index ← evalExpr oracle fields state a
      let value ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.byte
        (Verity.Core.Uint256.ofNat index)
        (Verity.Core.Uint256.ofNat value)).val
  | .signextend a b => do
      let byteIdx ← evalExpr oracle fields state a
      let value ← evalExpr oracle fields state b
      pure (Verity.Core.Uint256.signextend
        (Verity.Core.Uint256.ofNat byteIdx)
        (Verity.Core.Uint256.ofNat value)).val
  | .mapping field key => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          some (readFieldWord state.world field (oracle.mappingSlot slot keyVal)).val
      | none => none
  | .mappingWord field key wordOffset => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          some (readFieldWord state.world field
            (wordNormalize (oracle.mappingSlot slot keyVal + wordOffset))).val
      | none => none
  | .mappingUint field key => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          some (readFieldWord state.world field (oracle.mappingSlot slot keyVal)).val
      | none => none
  | .mapping2 field key1 key2 => do
      let key1Val ← evalExpr oracle fields state key1
      let key2Val ← evalExpr oracle fields state key2
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          let innerSlot := oracle.mappingSlot slot key1Val
          some (readFieldWord state.world field (oracle.mappingSlot innerSlot key2Val)).val
      | none => none
  | .mapping2Word field key1 key2 wordOffset => do
      let key1Val ← evalExpr oracle fields state key1
      let key2Val ← evalExpr oracle fields state key2
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          let innerSlot := oracle.mappingSlot slot key1Val
          let outerSlot := oracle.mappingSlot innerSlot key2Val
          some (readFieldWord state.world field (wordNormalize (outerSlot + wordOffset))).val
      | none => none
  | .mappingChain field [key] => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          some (readFieldWord state.world field (oracle.mappingSlot slot keyVal)).val
      | none => none
  | .mappingChain field [key1, key2] => do
      let key1Val ← evalExpr oracle fields state key1
      let key2Val ← evalExpr oracle fields state key2
      match findFieldWithResolvedSlot fields field with
      | some (field, slot) =>
          let innerSlot := oracle.mappingSlot slot key1Val
          some (readFieldWord state.world field (oracle.mappingSlot innerSlot key2Val)).val
      | none => none
  -- Longer mappingChain reads: deferred, exactly as in SourceSemantics.
  | .structMember field key memberName => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field, findStructMembers fields field with
      | some (fieldInfo, slot), some members =>
          match findStructMember members memberName with
          | some member =>
              let targetSlot := wordNormalize
                (oracle.mappingSlot slot keyVal + member.wordOffset)
              let rawWord := (readFieldWord state.world fieldInfo targetSlot).val
              match member.packed with
              | none => some rawWord
              | some packed =>
                  some (Verity.Core.Uint256.and
                    (Verity.Core.Uint256.shr packed.offset rawWord)
                    (packedMaskNat packed)).val
          | none => none
      | _, _ => none
  | .structMember2 field key1 key2 memberName => do
      let key1Val ← evalExpr oracle fields state key1
      let key2Val ← evalExpr oracle fields state key2
      match findFieldWithResolvedSlot fields field, findStructMembers fields field with
      | some (fieldInfo, slot), some members =>
          match findStructMember members memberName with
          | some member =>
              let innerSlot := oracle.mappingSlot slot key1Val
              let outerSlot := oracle.mappingSlot innerSlot key2Val
              let targetSlot := wordNormalize (outerSlot + member.wordOffset)
              let rawWord := (readFieldWord state.world fieldInfo targetSlot).val
              match member.packed with
              | none => some rawWord
              | some packed =>
                  some (Verity.Core.Uint256.and
                    (Verity.Core.Uint256.shr packed.offset rawWord)
                    (packedMaskNat packed)).val
          | none => none
      | _, _ => none
  | .mappingPackedWord field key wordOffset packed => do
      let keyVal ← evalExpr oracle fields state key
      match findFieldWithResolvedSlot fields field with
      | some (fieldInfo, slot) =>
          let targetSlot := wordNormalize
            (oracle.mappingSlot slot keyVal + wordOffset)
          let rawWord := (readFieldWord state.world fieldInfo targetSlot).val
          some (Verity.Core.Uint256.and
            (Verity.Core.Uint256.shr packed.offset rawWord)
            (packedMaskNat packed)).val
      | none => none
  | .mload offset => do
      let resolvedOffset ← evalExpr oracle fields state offset
      some (state.world.memory resolvedOffset).val
  | .tload offset => do
      let resolvedOffset ← evalExpr oracle fields state offset
      some (state.world.readTransient resolvedOffset).val
  | .calldataload offset => do
      let resolvedOffset ← evalExpr oracle fields state offset
      match state.rawCalldata with
      | some bytes => some (rawCalldataloadWord bytes resolvedOffset)
      | none => some (calldataloadWord state.selector state.world.calldata resolvedOffset)
  | .extcodesize addr => do
      let resolvedAddr ← evalExpr oracle fields state addr
      some (state.world.codeSize (resolvedAddr % Compiler.Constants.addressModulus)).val
  | .returndataOptionalBoolAt offset => do
      let resolvedOffset ← evalExpr oracle fields state offset
      some (state.world.returndataOptionalBool resolvedOffset)
  -- The reserved `exp` builtin lane: pure arithmetic wearing an `externalCall`
  -- node, so it needs no oracle. Genuine foreign calls stay undenoted.
  | .externalCall name [base, exponent] =>
      if name == builtinExpName then do
        let baseVal ← evalExpr oracle fields state base
        let exponentVal ← evalExpr oracle fields state exponent
        pure (Verity.Core.Uint256.powEff
          (Verity.Core.Uint256.ofNat baseVal)
          (Verity.Core.Uint256.ofNat exponentVal)).val
      else none
  | .keccak256 offExpr sizeExpr => do
      let off ← evalExpr oracle fields state offExpr
      let size ← evalExpr oracle fields state sizeExpr
      some (oracle.keccakMemorySlice state.world.memory off size)
  | .constructorArg idx =>
      lookupBinding? state.bindings s!"arg{idx}"
  | .arrayElementDynamicWord name index wordOffset => do
      let idx ← evalExpr oracle fields state index
      let (dataOffset, length) ← dynamicArrayBinding? state.bindings name
      arrayElementDynamicWord?
        state.selector state.world.calldata dataOffset length idx wordOffset
  | _ => none

def evalExprList (oracle : DenoteOracle) (fields : List Field) (state : DenoteState) :
    List Expr → Option (List Nat)
  | [] => some []
  | expr :: rest => do
      let value ← evalExpr oracle fields state expr
      let values ← evalExprList oracle fields state rest
      pure (value :: values)

/-- Exact UInt8-to-physical-byte conversion. -/
def rawPhysicalByte (bytes : List UInt8) (index : Nat) : DenoteMemory.Byte :=
  ⟨(bytes.getD index 0).toNat, UInt8.toNat_lt _⟩

/-- Evaluate the generated mstores in order, including memory-dependent
arguments. Each argument sees earlier selector/argument stores. -/
def byteStaticArgumentStores (oracle : DenoteOracle) (fields : List Field)
    (pointer : Nat) : DenoteState → Nat → List Expr →
      Option (DenoteState × List (DenoteState × Expr))
  | state, _, [] => some (state, [])
  | state, index, argument :: rest => do
      let value ← evalExpr oracle fields state argument
      let world := state.world.writePhysicalMemoryValue
        (wordNormalize (pointer + 4 + index * 32)) (Verity.Core.Uint256.ofNat value)
      let next := { state with world }
      let (final, reads) ← byteStaticArgumentStores oracle fields pointer next (index + 1) rest
      return (final, (state, argument) :: reads)

structure ByteStaticPreparation where
  request : ByteExternalCall.Request
  frame : DenoteState
  pointer : Nat
  /-- Expression observation uses the same intermediate state as execution. -/
  reads : List (DenoteState × Expr)

/-- Prepare precisely the scratch writes made by a canonical selector-and-words
Yul transport of call kind `kind`. The target is evaluated after scratch writes,
as in the emitted call. Calldata is read from physical memory, so overlapping
writes are observable. With `bumpBeforeCall` the free pointer is advanced past
the calldata before the request is read, as by the staticcall transport;
otherwise the caller advances it after the call. -/
def prepareByteWordCall (kind : ByteExternalCall.Kind) (oracle : DenoteOracle)
    (fields : List Field) (state : DenoteState) (resultVar : String)
    (selector numStaticArgs : Nat) (args : List Expr) (bumpBeforeCall : Bool := true) :
    Except String ByteStaticPreparation := do
  unless selector < 2^32 do throw "byte call selector exceeds four bytes"
  unless args.length == numStaticArgs + 1 do throw "byte call argument count differs"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let some targetExpr := args.head? | throw "byte call target missing"
  let pointer := (state.world.memory 64).val
  let initialized := { state with bindings := bindValue state.bindings resultVar 0 }
  let selectorWorld := initialized.world.writePhysicalMemoryValue
    pointer (Verity.Core.Uint256.ofNat (selector * 2^224))
  let selectorState := { initialized with world := selectorWorld }
  let some (stored, reads) := byteStaticArgumentStores oracle fields pointer selectorState 0 (args.drop 1)
    | throw "byte call argument evaluation unsupported"
  let dataSize := 4 + numStaticArgs * 32
  let bumped := stored.world.writePhysicalMemoryValue 64
    (Verity.Core.Uint256.ofNat (pointer + ((dataSize + 31) / 32) * 32))
  let prepared := if bumpBeforeCall then { stored with world := bumped } else stored
  let some target := evalExpr oracle fields prepared targetExpr
    | throw "byte call target evaluation unsupported"
  let request : ByteExternalCall.Request :=
    { kind, caller := prepared.world.thisAddress.val,
      target := target % 2^160, value := 0, gas,
      calldata := (List.range dataSize).map fun index =>
        UInt8.ofNat (prepared.world.physicalByte (pointer + index)).val }
  return { request, frame := prepared, pointer, reads := reads ++ [(prepared, targetExpr)] }

/-- The typed-interface staticcall preparation. -/
def prepareByteStaticCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector numStaticArgs : Nat)
    (args : List Expr) : Except String ByteStaticPreparation :=
  prepareByteWordCall .staticcall oracle fields state resultVar selector numStaticArgs args

/-- Canonical closed byte-call dispatch and its cancelled-access observation.
An absent adversary is an instrumentation error, distinct from an EVM revert.
Static validity is proved by the supplied adversary; no behavior is invented. -/
def executeByteStaticCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector numStaticArgs : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityStaticCall.uint256Module resultVar selector numStaticArgs do
    throw "closed byte staticcall metadata differs"
  let some adversary := state.byteCallAdversary | throw "byte staticcall adversary missing"
  let preparation ← prepareByteStaticCall oracle fields state resultVar selector numStaticArgs args
  let prepared := preparation.frame
  let pointer := preparation.pointer
  let observed ← ByteExternalCall.executeChecked adversary preparation.request prepared.world
  if !observed.success then return (.revertWithData observed.returndata, observed.touched)
  if observed.returndata.length < 32 then return (.revertWithData [], observed.touched)
  let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
    pointer 0 32
  let value := (world.memory pointer).val
  let next := {
    prepared with
    world := { world with rawReturndata := some observed.returndata }
    bindings := bindValue prepared.bindings resultVar value
    byteCallAccesses := state.byteCallAccesses ++ observed.touched
  }
  return (.continue next, observed.touched)

/-- CREATE2 byte hash through the model Keccak oracle, as for error selectors. -/
def oracleByteHash (oracle : DenoteOracle) : DenoteCreate2.ByteHash := fun bytes =>
  let raw := bytes.map fun byte => UInt8.ofNat byte.val
  Verity.Core.Uint256.ofNat (oracle.keccakMemorySlice (signatureMemory raw) 0 raw.length)

/-- The closed `create2(value, offset, size, salt)` transport. Initcode is read
from the frame's physical memory and executed by `Create2Opcode.execute` with
the instrument-supplied parent gas. Parent out-of-gas and static/size aborts
halt the frame with empty data; a failed creation binds zero. Unchecked
initcode or missing gas is an instrumentation error, never a revert. -/
def executeByteCreate2 (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityCreate2.module resultVar do
    throw "closed create2 metadata differs"
  let some gas := state.byteCallGas | throw "create2 gas environment missing"
  let some [value, offset, size, salt] := evalExprList oracle fields state args
    | throw "create2 argument evaluation unsupported"
  let world := state.world
  let result ← Create2Opcode.execute (oracleByteHash oracle) world world.byteMemory
    { creator := world.thisAddress, value := .ofNat value, gas }
    (.ofNat salt) (.ofNat offset) (.ofNat size)
  match result.control with
  | .outOfGas | .creation (.abort _) => return .revertWithData []
  | .creation control =>
      let created := match control with
        | .success address => address.val
        | _ => 0
      return .continue { state with
        world := { result.world.installPhysicalMemory result.memory with rawReturndata := some [] }
        bindings := bindValue state.bindings resultVar created }

private def isTransientStorageKey : Verity.StorageKey → Bool
  | .transient _ | .transientMapChain _ _ => true
  | .scoped _ inner => isTransientStorageKey inner
  | _ => false

private def isTargetPersistentForeignKey (target : Verity.Core.Address) : Verity.StorageKey → Bool
  | .contractSlot c _ => Verity.Core.Address.ofNat c == target
  | .scoped c inner => Verity.Core.Address.ofNat c == target && !isTransientStorageKey inner
  | _ => false

/-- Closed `create2(value, offset, size, salt)` transport for general contract creation
(`type(C).creationCode` + encoded constructor arguments). Enforces EIP-3860 (`size ≤ 49152`),
physical memory expansion, creator balance and 64-bit nonce pre-checks, creator nonce increment,
deterministic EIP-1014 address derivation, Osaka target collision (`collidesOsaka`), and
EIP-170 / EIP-3541 runtime code bounds, while routing constructor execution (`kind := .create2`,
`calldata := initcode`) to the explicit `ByteExternalCall` adversary. -/
def executeByteCreate2Dynamic (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityCreate2Dynamic.module resultVar do
    throw "closed dynamic create2 metadata differs"
  let some adversary := state.byteCallAdversary | throw "create2 adversary missing"
  let some gas := state.byteCallGas | throw "create2 gas environment missing"
  let some [value, offset, size, salt] := evalExprList oracle fields state args
    | throw "create2 argument evaluation unsupported"
  if size > 49152 || (size > 0 && 2 ^ 32 < offset + size) then
    return (.revertWithData [], [])
  let expandedMem :=
    if size == 0 then state.world.byteMemory
    else state.world.byteMemory.expand (((offset + size + 31) / 32) * 32)
  let before := state.world.installPhysicalMemory expandedMem
  let creatorAddr := before.thisAddress
  let creatorAcct := before.accountWorld creatorAddr
  if before.selfBalance.val < value then
    return (.continue { state with
      world := { before with rawReturndata := Option.some [] }
      bindings := bindValue state.bindings resultVar 0 }, [])
  if hNonce : creatorAcct.nonce.val + 1 < 2 ^ 64 then
    let incremented : Verity.ContractState :=
      { before.writeAccount creatorAddr
          { creatorAcct with nonce := ⟨creatorAcct.nonce.val + 1, hNonce⟩ } with
        selfBalance := before.selfBalance
        codeSize := before.codeSize }
    let codeBytes : List DenoteMemory.Byte :=
      List.ofFn fun index : Fin size => expandedMem.readByte (offset + index.val)
    let target := DenoteCreate2.derivedAddress (oracleByteHash oracle) creatorAddr
      (.ofNat salt) codeBytes
    if (incremented.accountWorld target).collidesOsaka then
      return (.continue { state with
        world := { incremented with rawReturndata := Option.some [] }
        bindings := bindValue state.bindings resultVar 0 }, [])
    let creatorAfterInc := incremented.accountWorld creatorAddr
    let targetBefore := incremented.accountWorld target
    let newCreatorBal :=
      if creatorAfterInc.balance.val < value then 0
      else creatorAfterInc.balance - .ofNat value
    let paidAccounts :=
      (incremented.writeAccount creatorAddr
        { creatorAfterInc with balance := newCreatorBal }).writeAccount
        target { nonce := 1, balance := targetBefore.balance + .ofNat value, code := [] }
    let paid : Verity.ContractState :=
      { paidAccounts.withStorageWords (fun k =>
          if isTargetPersistentForeignKey target k then 0 else before.storageWords k) with
        selfBalance :=
          if target == creatorAddr then paidAccounts.selfBalance
          else before.selfBalance - .ofNat value
        codeSize := fun raw =>
          if Verity.Core.Address.ofNat raw == target then 0 else before.codeSize raw }
    let request : ByteExternalCall.Request :=
      { kind := .create2
        caller := creatorAddr.val
        target := target.val
        value
        gas
        calldata := codeBytes.map fun byte => UInt8.ofNat byte.val }
    let observed ← ByteExternalCall.executeChecked adversary request paid
    if !observed.success then
      return (.continue { state with
        world := { incremented.installPhysicalMemory expandedMem with
          rawReturndata := Option.some observed.returndata }
        bindings := bindValue state.bindings resultVar 0
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)
    if observed.returndata.length > 24576 || observed.returndata.head? == Option.some 0xef then
      return (.continue { state with
        world := { incremented.installPhysicalMemory expandedMem with
          rawReturndata := Option.some [] }
        bindings := bindValue state.bindings resultVar 0
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)
    let runtimeBytes : List DenoteMemory.Byte := observed.returndata.map fun byte =>
      ⟨byte.toNat % 256, Nat.mod_lt _ (by decide)⟩
    let postTarget := observed.world.accountWorld target
    let postNonce : Fin (2 ^ 64) :=
      if postTarget.nonce.val == 0 then ⟨1, by decide⟩ else postTarget.nonce
    let deployedWorld :=
      (observed.world.writeAccount target
        { postTarget with nonce := postNonce, code := runtimeBytes }).installPhysicalMemory
        expandedMem
    return (.continue { state with
      world := { deployedWorld with rawReturndata := Option.some [] }
      bindings := bindValue state.bindings resultVar target.val
      byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)
  else
    return (.continue { state with
      world := { before with rawReturndata := Option.some [] }
      bindings := bindValue state.bindings resultVar 0 }, [])

/-- The closed event-log transport: topics, then an ABI payload in physical
memory. The log is recorded with its complete topic list (including the event
selector) as `indexedArgs` and its payload words as `args`; payloads that are
not whole words are an instrumentation error. -/
def executeByteLog (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (eventName : String) (topicCount : Nat) (args : List Expr) :
    Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityLog.module eventName topicCount do
    throw "closed event log metadata differs"
  let some values := evalExprList oracle fields state args
    | throw "event log argument evaluation unsupported"
  let [offset, size] := values.drop topicCount | throw "event log argument count differs"
  unless size % 32 == 0 do throw "event log payload is not word aligned"
  let memory := state.world.byteMemory
  let words := (List.range (size / 32)).map fun index =>
    DenoteMemory.wordValue (memory.readWord (offset + 32 * index))
  let expanded := if size = 0 then memory else memory.expand (offset + size)
  let world := state.world.installPhysicalMemory expanded
  let event : Verity.Event :=
    { name := eventName
      args := words
      indexedArgs := (values.take topicCount).map Verity.Core.Uint256.ofNat }
  return .continue { state with world := { world with events := world.events ++ [event] } }

/-- Optional-bool view of a low-level `CALL` observation: a failed child
forwards its returndata, empty returndata is `true`, a non-empty response shorter
than a word or whose first word is not `0`/`1` is malformed (an empty revert),
and otherwise the first word is the decoded `bool`. -/
inductive OptionalBoolCallResult where
  | forward (data : List UInt8)
  | malformed
  | decoded (word : Nat)
  deriving DecidableEq, Repr

/-- Big-endian value of the first (at most 32) bytes. -/
def leadingWord (data : List UInt8) : Nat :=
  (data.take 32).foldl (fun accumulator byte => accumulator * 256 + byte.toNat) 0

def classifyOptionalBoolCall (success : Bool) (data : List UInt8) : OptionalBoolCallResult :=
  if !success then .forward data
  else if data.isEmpty then .decoded 1
  else if data.length < 32 then .malformed
  else if 1 < leadingWord data then .malformed
  else .decoded (leadingWord data)

inductive StaticBoolCallResult where
  | forward (data : List UInt8)
  | malformed
  | decoded (word : Nat)
  deriving DecidableEq, Repr

def classifyStaticBoolCall (success : Bool) (data : List UInt8) : StaticBoolCallResult :=
  if !success then .forward data
  else if data.length < 32 then .malformed
  else if 1 < leadingWord data then .malformed
  else .decoded (leadingWord data)

inductive StaticWordCallResult where
  | forward (data : List UInt8)
  | malformed
  | decoded (word : Nat)
  deriving DecidableEq, Repr

def classifyStaticWordCall (success : Bool) (data : List UInt8) : StaticWordCallResult :=
  if !success then .forward data
  else if data.length < 32 then .malformed
  else .decoded (leadingWord data)

/-- Prepare the scratch writes made by a selector-plus-memory-payload staticcall
transport (`[target, offset, size]`). The selector is written at the free
pointer, `[offset, offset + size)` is copied to `pointer + 4`, the free pointer
is advanced past the rounded-up calldata, and `target` is evaluated. -/
def prepareByteStaticBytesCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String ByteStaticPreparation := do
  unless selector < 2^32 do throw "byte call selector exceeds four bytes"
  let [targetExpr, offsetExpr, sizeExpr] := args
    | throw "byte call argument count differs"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let pointer := (state.world.memory 64).val
  let initialized := { state with bindings := bindValue state.bindings resultVar 0 }
  let some payloadOffset := evalExpr oracle fields initialized offsetExpr
    | throw "byte call offset evaluation unsupported"
  let some payloadSize := evalExpr oracle fields initialized sizeExpr
    | throw "byte call size evaluation unsupported"
  let selectorWorld := initialized.world.writePhysicalMemoryValue
    pointer (Verity.Core.Uint256.ofNat (selector * 2^224))
  let copiedWorld := selectorWorld.copyPhysicalMemory
    (fun idx => initialized.world.physicalByte (payloadOffset + idx))
    (pointer + 4) 0 payloadSize
  let dataSize := 4 + payloadSize
  let bumped := copiedWorld.writePhysicalMemoryValue 64
    (Verity.Core.Uint256.ofNat (pointer + ((dataSize + 31) / 32) * 32))
  let prepared := { initialized with world := bumped }
  let some target := evalExpr oracle fields prepared targetExpr
    | throw "byte call target evaluation unsupported"
  let request : ByteExternalCall.Request :=
    { kind := .staticcall, caller := prepared.world.thisAddress.val,
      target := target % 2^160, value := 0, gas,
      calldata := (List.range dataSize).map fun index =>
        UInt8.ofNat (prepared.world.physicalByte (pointer + index)).val }
  return {
    request, frame := prepared, pointer,
    reads := [(initialized, offsetExpr), (initialized, sizeExpr), (prepared, targetExpr)]
  }

/-- Canonical closed byte staticcall dispatch for `bool` returns (`staticBool`). -/
def executeByteStaticBoolCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector numStaticArgs : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityStaticCall.boolModule resultVar selector numStaticArgs do
    throw "closed byte static bool call metadata differs"
  let some adversary := state.byteCallAdversary | throw "byte staticcall adversary missing"
  let preparation ← prepareByteStaticCall oracle fields state resultVar selector numStaticArgs args
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  match classifyStaticBoolCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded word =>
      let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
        preparation.pointer 0 32
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar word
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- Canonical closed byte staticcall dispatch for memory-encoded calldata and
32-byte word (`uint256`/`bytes32`) returns (`staticBytesUint256`). -/
def executeByteStaticBytesUint256Call (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityStaticCall.bytesUint256Module resultVar selector do
    throw "closed byte static bytes uint256 call metadata differs"
  let some adversary := state.byteCallAdversary | throw "byte staticcall adversary missing"
  let preparation ← prepareByteStaticBytesCall oracle fields state resultVar selector args
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  match classifyStaticWordCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded _ =>
      let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
        preparation.pointer 0 32
      let value := (world.memory preparation.pointer).val
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar value
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- Canonical closed byte staticcall dispatch for memory-encoded calldata and
`bool` returns (`staticBytesBool`). -/
def executeByteStaticBytesBoolCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityStaticCall.bytesBoolModule resultVar selector do
    throw "closed byte static bytes bool call metadata differs"
  let some adversary := state.byteCallAdversary | throw "byte staticcall adversary missing"
  let preparation ← prepareByteStaticBytesCall oracle fields state resultVar selector args
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  match classifyStaticBoolCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded word =>
      let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
        preparation.pointer 0 32
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar word
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- The closed low-level `CALL` transport with optional-bool returndata checking.
Calldata is prepared as for the staticcall transport, but the request is a
value-free `CALL` whose committed world is kept, and the free pointer is advanced
past the calldata only after the call, so a free pointer word inside the calldata
area cannot alter the request. A failed child forwards its exact returndata; a
decoded `bool` is bound (`1` for empty returndata) and a non-empty decoded word
is copied to the call pointer, as in the compiled transport. Missing
instrumentation is an error, never a revert. -/
def executeByteOptionalBoolCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector numWordArgs : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityLowLevelCall.optionalBoolModule resultVar selector numWordArgs do
    throw "closed low-level call metadata differs"
  let some adversary := state.byteCallAdversary | throw "low-level call adversary missing"
  let preparation ← prepareByteWordCall .call oracle fields state resultVar selector numWordArgs args
    (bumpBeforeCall := false)
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  let allocated := observed.world.writePhysicalMemoryValue 64
    (Verity.Core.Uint256.ofNat (preparation.pointer + ((4 + numWordArgs * 32 + 31) / 32) * 32))
  match classifyOptionalBoolCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded word =>
      let world := if observed.returndata.isEmpty then allocated
        else allocated.copyPhysicalMemory (rawPhysicalByte observed.returndata)
          preparation.pointer 0 32
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar word
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- Prepare the scratch writes made by a selector-plus-memory-payload `CALL`
transport (`[target, offset, size]`). The selector is written at the free
pointer, `[offset, offset + size)` is copied to `pointer + 4`, the free pointer
is advanced past the rounded-up calldata, and `target` is evaluated. -/
def prepareByteBytesCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String ByteStaticPreparation := do
  unless selector < 2^32 do throw "byte call selector exceeds four bytes"
  let [targetExpr, offsetExpr, sizeExpr] := args
    | throw "byte call argument count differs"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let pointer := (state.world.memory 64).val
  let initialized := { state with bindings := bindValue state.bindings resultVar 0 }
  let some payloadOffset := evalExpr oracle fields initialized offsetExpr
    | throw "byte call offset evaluation unsupported"
  let some payloadSize := evalExpr oracle fields initialized sizeExpr
    | throw "byte call size evaluation unsupported"
  let selectorWorld := initialized.world.writePhysicalMemoryValue
    pointer (Verity.Core.Uint256.ofNat (selector * 2^224))
  let copiedWorld := selectorWorld.copyPhysicalMemory
    (fun idx => initialized.world.physicalByte (payloadOffset + idx))
    (pointer + 4) 0 payloadSize
  let dataSize := 4 + payloadSize
  let bumped := copiedWorld.writePhysicalMemoryValue 64
    (Verity.Core.Uint256.ofNat (pointer + ((dataSize + 31) / 32) * 32))
  let prepared := { initialized with world := bumped }
  let some target := evalExpr oracle fields prepared targetExpr
    | throw "byte call target evaluation unsupported"
  let request : ByteExternalCall.Request :=
    { kind := .call, caller := prepared.world.thisAddress.val,
      target := target % 2^160, value := 0, gas,
      calldata := (List.range dataSize).map fun index =>
        UInt8.ofNat (prepared.world.physicalByte (pointer + index)).val }
  return {
    request, frame := prepared, pointer,
    reads := [(initialized, offsetExpr), (initialized, sizeExpr), (prepared, targetExpr)]
  }

/-- Canonical closed byte `CALL` dispatch for memory-encoded calldata and
32-byte word (`uint256`/`bytes32`) returns (`callBytesUint256`). -/
def executeByteCallBytesUint256 (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityLowLevelCall.bytesUint256Module resultVar selector do
    throw "closed byte call bytes uint256 metadata differs"
  let some adversary := state.byteCallAdversary | throw "low-level call adversary missing"
  let preparation ← prepareByteBytesCall oracle fields state resultVar selector args
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  match classifyStaticWordCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded _ =>
      let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
        preparation.pointer 0 32
      let value := (world.memory preparation.pointer).val
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar value
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- Canonical closed byte `CALL` dispatch for memory-encoded calldata and
`bool` returns (`callBytesBool`). -/
def executeByteCallBytesBool (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (selector : Nat) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.SolidityLowLevelCall.bytesBoolModule resultVar selector do
    throw "closed byte call bytes bool metadata differs"
  let some adversary := state.byteCallAdversary | throw "low-level call adversary missing"
  let preparation ← prepareByteBytesCall oracle fields state resultVar selector args
  let prepared := preparation.frame
  let observed ←
    ByteExternalCall.executeChecked adversary preparation.request prepared.world
  match classifyStaticBoolCall observed.success observed.returndata with
  | .forward data => return (.revertWithData data, observed.touched)
  | .malformed => return (.revertWithData [], observed.touched)
  | .decoded word =>
      let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
        preparation.pointer 0 32
      return (.continue { prepared with
        world := { world with rawReturndata := Option.some observed.returndata }
        bindings := bindValue prepared.bindings resultVar word
        byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

/-- The closed `<address>.code.length` transport: the runtime code length of
the account world (`DenoteExternalCode.extCodeSize`), with the target taken
modulo `2^160` as by `EXTCODESIZE`. -/
def executeByteExtCodeSize (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (resultVar : String)
    (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityExtCodeSize.module resultVar do
    throw "closed code length metadata differs"
  let some [target] := evalExprList oracle fields state args
    | throw "code length argument evaluation unsupported"
  let size := DenoteExternalCode.extCodeSize state.world (Verity.Core.Address.ofNat target)
  return .continue { state with bindings := bindValue state.bindings resultVar size }

/-- Keccak-256 of a byte string through the model Keccak oracle, as for error
selectors and CREATE2 hashes. -/
def oracleBytesHash (oracle : DenoteOracle) (bytes : List UInt8) : Nat :=
  oracle.keccakMemorySlice (signatureMemory bytes) 0 bytes.length

/-- The closed `<address>.codehash` transport: the EIP-1052 code hash of the
account world (`DenoteExternalCode.extCodeHash` under the model Keccak oracle),
with the target taken modulo `2^160` as by `EXTCODEHASH`. -/
def executeByteExtCodeHash (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (resultVar : String)
    (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityExtCodeHash.module resultVar do
    throw "closed code hash metadata differs"
  let some [target] := evalExprList oracle fields state args
    | throw "code hash argument evaluation unsupported"
  let hash := DenoteExternalCode.extCodeHash (oracleBytesHash oracle) state.world
    (Verity.Core.Address.ofNat target)
  return .continue { state with bindings := bindValue state.bindings resultVar hash }

/-- Byte ranges a Yul memory call may name. A nonempty range ending past it exhausts any gas
allowance in memory expansion, so the call is an exceptional halt with empty return data. An
empty range expands no memory on the EVM, whatever its offset. -/
def yulMemoryCallRangeLimit : Nat := Compiler.ECM.PaddedCalldataInput.rangeLimit

/-- Inline-assembly `call` / `staticcall` / `delegatecall` over physical memory. The calldata is
the `[inOffset, inOffset + inSize)` bytes and the gas is the call boundary's allowance. For
`call` and `staticcall`, the request carries `caller := thisAddress` and `value := 0`; for
`delegatecall`, the EVM preserves the outer frame's `CALLER` (`state.world.sender`) and
`CALLVALUE` (`state.world.msgValue`). As on the EVM, the first `min(outSize, returndatasize)`
bytes of the returned or revert data are copied to `outOffset` whether or not the call succeeds,
the return-data buffer is replaced, and the frame continues with `resultVar` bound to `1` or
`0`. -/
def executeByteYulMemoryCallWithKind (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (kind : ByteExternalCall.Kind)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  let some adversary := state.byteCallAdversary | throw "Yul memory call adversary missing"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let some [target, inOffset, inSize, outOffset, outSize] :=
      evalExprList oracle fields state args
    | throw "Yul memory call argument evaluation unsupported"
  if (inSize != 0 && yulMemoryCallRangeLimit < inOffset + inSize) ||
      (outSize != 0 && yulMemoryCallRangeLimit < outOffset + outSize) then
    return (.revertWithData [], [])
  let request : ByteExternalCall.Request :=
    { kind,
      caller := if kind == .delegatecall then state.world.sender.val else state.world.thisAddress.val,
      target := target % 2^160,
      value := if kind == .delegatecall then state.world.msgValue.val else 0,
      gas,
      calldata := (List.range inSize).map fun index =>
        UInt8.ofNat (state.world.physicalByte (inOffset + index)).val }
  let observed ← ByteExternalCall.executeChecked adversary request state.world
  let copied := Nat.min outSize observed.returndata.length
  let world := observed.world.copyPhysicalMemory (rawPhysicalByte observed.returndata)
    outOffset 0 copied
  return (.continue { state with
    world := { world with rawReturndata := Option.some observed.returndata }
    bindings := bindValue state.bindings resultVar (if observed.success then 1 else 0)
    byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)

def executeByteYulMemoryCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (isStatic : Bool)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryCall.module isStatic resultVar do
    throw "closed Yul memory call metadata differs"
  executeByteYulMemoryCallWithKind oracle fields state
    (if isStatic then .staticcall else .call) resultVar args

/-- The closed `delegatecall(gas(), target, inOffset, inSize, outOffset, outSize)` transport
over physical memory (used for `address(this).delegatecall(...)` self-dispatch).
When `target % 2^160 == state.world.thisAddress` and `state.selfDelegate` is configured,
dispatches in-place to the contract's own entry points (preserving `msg.sender`, `msg.value`,
`thisAddress`, `immutables`, persistent/transient storage, events, and nested external
`byteCallAdversary`/`byteCallGas`); otherwise routes to `ByteExternalCall` with `.delegatecall`. -/
def executeByteYulMemoryDelegateCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule)
    (resultVar : String) (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryDelegateCall.module resultVar do
    throw "closed Yul memory delegatecall metadata differs"
  let some [target, inOffset, inSize, outOffset, outSize] :=
      evalExprList oracle fields state args
    | throw "Yul memory call argument evaluation unsupported"
  if (inSize > 0 && yulMemoryCallRangeLimit < inOffset + inSize) ||
      (outSize > 0 && yulMemoryCallRangeLimit < outOffset + outSize) then
    return (.revertWithData [], [])
  if target % 2^160 == state.world.thisAddress.val then
    if let some dispatch := state.selfDelegate then
      let payload := (List.range inSize).map fun index =>
        UInt8.ofNat (state.world.physicalByte (inOffset + index)).val
      let (success, postWorld, returndata, touched) ← dispatch payload state.world
      let copied := Nat.min outSize returndata.length
      let world := postWorld.copyPhysicalMemory (rawPhysicalByte returndata)
        outOffset 0 copied
      return (.continue { state with
        world := { world with rawReturndata := Option.some returndata }
        bindings := bindValue state.bindings resultVar (if success then 1 else 0)
        byteCallAccesses := state.byteCallAccesses ++ touched }, touched)
  executeByteYulMemoryCallWithKind oracle fields state .delegatecall resultVar args

/-- Inline-assembly or Solidity `call(gas(), target, value, inOffset, inSize, outOffset,
outSize)` over physical memory, transferring `value` wei. As on the EVM, a call whose value
exceeds the executing account's balance fails before reaching the target: no account runs,
the return-data buffer is emptied and `resultVar` is `0`. Otherwise the value is debited
from `selfBalance` (unchanged for a call to the executing account itself) and the request,
carrying the value, runs against the byte-call adversary on the debited world. A failed call
keeps the pre-call world, so the value is refunded. The first `min(outSize,
returndatasize)` returned or revert bytes are copied to `outOffset` whether or not the call
succeeds. The target's credit is part of the adversary's committed world. -/
def executeByteYulMemoryValueCall (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (resultVar : String)
    (args : List Expr) :
    Except String (StmtOutcome × List Verity.StorageKey) := do
  unless mod == Compiler.ECM.YulMemoryValueCall.module resultVar do
    throw "closed Yul memory value call metadata differs"
  let some adversary := state.byteCallAdversary | throw "Yul memory call adversary missing"
  let some gas := state.byteCallGas | throw "byte call gas environment missing"
  let some [target, value, inOffset, inSize, outOffset, outSize] :=
      evalExprList oracle fields state args
    | throw "Yul memory value call argument evaluation unsupported"
  if (0 < inSize && yulMemoryCallRangeLimit < inSize + inOffset) ||
      (0 < outSize && yulMemoryCallRangeLimit < outSize + outOffset) then
    return (.revertWithData [], [])
  let before := state.world
  if before.selfBalance.val < value then
    return (.continue { state with
      bindings := bindValue state.bindings resultVar 0
      world := { state.world with rawReturndata := Option.some [] } }, [])
  let paid := if target % 2^160 == before.thisAddress.val then before
    else
      -- The value leaves both balances of the executing account, so a world credited by
      -- `creditIncomingValue` (which credits both) stays consistent after forwarding.
      let debit := Verity.Core.Uint256.ofNat value
      let account := before.accountWorld before.thisAddress
      { before with
        selfBalance := before.selfBalance - debit
        accountWorld := Verity.Core.AccountWorld.write before.accountWorld before.thisAddress
          { account with
            balance := if account.balance.val < value then 0 else account.balance - debit } }
  let request : ByteExternalCall.Request :=
    { kind := .call, caller := before.thisAddress.val, target := target % 2^160, value, gas,
      calldata := (List.range inSize).map fun index =>
        UInt8.ofNat (before.physicalByte (inOffset + index)).val }
  let observed ← ByteExternalCall.executeChecked adversary request paid
  let committed := if observed.success then observed.world else before
  let copied := min outSize observed.returndata.length
  let world := committed.copyPhysicalMemory (rawPhysicalByte observed.returndata)
    outOffset 0 copied
  return (.continue { state with
    world := { world with rawReturndata := Option.some observed.returndata }
    bindings := bindValue state.bindings resultVar (if observed.success then 1 else 0)
    byteCallAccesses := state.byteCallAccesses ++ observed.touched }, observed.touched)
/-- The closed `<address>.code` transport, as solc's `external_code_at`: the
runtime code of the account world (`DenoteExternalCode.accountCode`, target taken
modulo `2^160`) is copied into a fresh `bytes memory` allocation at the free
pointer. The free pointer is advanced past the rounded-up array, then the length
word and the code bytes are written in that order; a length or new free pointer
beyond 64 bits (or a wrapping one) is `Panic(0x41)`. -/
def executeByteExtCodeCopy (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (resultVar : String)
    (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityExtCodeCopy.module resultVar do
    throw "closed external code metadata differs"
  let some [account] := evalExprList oracle fields state args
    | throw "external code argument evaluation unsupported"
  let code := DenoteExternalCode.accountCode state.world (Verity.Core.Address.ofNat account)
  let pointer := (state.world.memory 64).val
  if 2^64 - 1 < code.length then return .revertWithData (panicBytes 0x41)
  let next := (pointer + ((code.length + 31) / 32 * 32 + 32)) % 2^256
  if 2^64 - 1 < next ∨ next < pointer then return .revertWithData (panicBytes 0x41)
  let world := ((state.world.writePhysicalMemoryValue 64 (Verity.Core.Uint256.ofNat next)
    ).writePhysicalMemoryValue pointer (Verity.Core.Uint256.ofNat code.length)
    ).copyPhysicalMemory (rawPhysicalByte code) (pointer + 32) 0 code.length
  return .continue { state with world, bindings := bindValue state.bindings resultVar pointer }

/-- The closed `return(offset, size)` transport of an ABI-encoded memory buffer:
the frame stops and `observedReturnWords` holds the buffer's words, read from
physical memory. A buffer that is not whole words is an instrumentation error. -/
def executeByteReturnMemory (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) :
    Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityReturnMemory.module do
    throw "closed memory return metadata differs"
  let some [offset, size] := evalExprList oracle fields state args
    | throw "memory return argument evaluation unsupported"
  unless size % 32 == 0 do throw "returned memory is not word aligned"
  let returned := (List.range (size / 32)).map fun index =>
    (DenoteMemory.wordValue (state.world.byteMemory.readWord (offset + 32 * index))).val
  return .stop { state with observedReturnWords := some returned, observedStop := false }

/-- The closed `return(offset, size)` transport of a raw memory slice: the frame stops and
`observedReturnBytes` holds exactly the bytes in `[offset, offset + size)`, read from physical
memory, whatever their length — `some []` for a zero size, which reads nothing and is a real
success at any offset. A nonempty range whose natural end exceeds `yulMemoryCallRangeLimit` is an
exceptional halt with no return data: the range is never allocated, truncated into a success, or
turned into an empty return. This bound is a memory-range abstraction, not gas metering. -/
def executeByteReturnRawMemory (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) :
    Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityReturnRawMemory.module do
    throw "closed raw memory return metadata differs"
  let some [offset, size] := evalExprList oracle fields state args
    | throw "raw memory return argument evaluation unsupported"
  if size != 0 && yulMemoryCallRangeLimit < offset + size then
    return .revertWithData []
  let bytes := (List.range size).map fun index =>
    UInt8.ofNat (state.world.physicalByte (offset + index)).val
  return .stop { state with observedReturnBytes := some bytes, observedStop := false }

/-- Materialize the full write footprint only after checking both ranges against the
physical frame. Only the call-input size escapes; it is not a memory permission. -/
def executePaddedCalldataInput (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (sizeVar : String)
    (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.PaddedCalldataInput.module sizeVar do
    throw "closed padded calldata input metadata differs"
  let some bytes := state.rawCalldata | throw "padded calldata input requires a raw frame"
  let some w := Compiler.ECM.PaddedCalldataInput.window? bytes.length | return .revertWithData []
  let some [selector] := evalExprList oracle fields state args | throw "invalid padded calldata input"
  let world := state.world.writePhysicalMemoryValue 0 (Verity.Core.Uint256.ofNat selector)
  let world := world.writePhysicalMemoryValue 4 (Verity.Core.Uint256.ofNat state.world.thisAddress.val)
  let world := world.writePhysicalMemoryValue 36 (Verity.Core.Uint256.ofNat state.world.sender.val)
  let world := world.writePhysicalMemoryValue 68 state.world.msgValue
  let world := world.writePhysicalMemoryValue 100 128
  let world := world.writePhysicalMemoryValue 132 (Verity.Core.Uint256.ofNat w.tailLength)
  let world := world.copyPhysicalMemory (rawPhysicalByte bytes) 164 0 w.tailLength
  let world := world.writePhysicalMemoryValue (w.writtenEnd - 32) 0
  return .continue { state with world, bindings := bindValue state.bindings sizeVar w.inputEnd }

/-- Whole-calldata copies require the physical frame even for an empty payload. Missing
frame data is unsupported instrumentation, not an EVM empty revert. -/
def executeRawCalldataCopy (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) :
    Except String StmtOutcome := do
  unless mod == Compiler.ECM.RawCalldataCopy.module do throw "whole calldata copy metadata differs"
  let some bytes := state.rawCalldata | throw "whole calldata copy requires a raw frame"
  let some [dst] := evalExprList oracle fields state args | throw "invalid whole calldata copy"
  if !bytes.isEmpty && dst + bytes.length > yulMemoryCallRangeLimit then
    return .revertWithData []
  -- Consumers evaluate `.calldatasize` in the world. `withRawFrame` sets it from
  -- these bytes; reject inconsistent instrumentation rather than forwarding stale memory.
  unless state.world.calldataSize.val == bytes.length do
    throw "whole calldata copy requires a matching raw frame size"
  return .continue { state with
    world := state.world.copyPhysicalMemory (rawPhysicalByte bytes) dst 0 bytes.length }

/-- Whole-calldata copy to `dst` followed by trailing metadata word stores at
`dst + calldatasize() + 32*k`. The terminal delegate call forwards `calldatasize() + length`
bytes over that footprint. A footprint past `rangeLimit` is an exceptional halt with empty
return data, and a frame whose physical calldata size disagrees with `rawCalldata` is an
instrumentation error rather than stale memory. -/
def executeRawCalldataAppend (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (metaCount : Nat)
    (args : List Expr) : Except String StmtOutcome := do
  unless mod == Compiler.ECM.RawCalldataAppend.module metaCount do
    throw "whole calldata append metadata differs"
  let some bytes := state.rawCalldata | throw "whole calldata append requires a raw frame"
  let some (dst :: metas) := evalExprList oracle fields state args
    | throw "invalid whole calldata append"
  unless metas.length == metaCount do
    throw "whole calldata append argument count differs"
  let some _ := Compiler.ECM.RawCalldataAppend.window? dst bytes.length metaCount
    | return .revertWithData []
  unless state.world.calldataSize.val == bytes.length do
    throw "whole calldata append requires a matching raw frame size"
  let world := state.world.copyPhysicalMemory (rawPhysicalByte bytes) dst 0 bytes.length
  let world := Id.run do
    let mut w := world
    for k in [:metaCount] do
      w := w.writePhysicalMemoryValue (dst + bytes.length + 32 * k)
        (Verity.Core.Uint256.ofNat metas[k]!)
    return w
  return .continue { state with world }

/-- The closed `revert(offset, size)` transport of an ABI-encoded memory buffer:
the frame reverts with exactly the buffer's bytes, read from physical memory. -/
def executeByteRevertMemory (oracle : DenoteOracle) (fields : List Field)
    (state : DenoteState) (mod : Compiler.ECM.ExternalCallModule) (args : List Expr) :
    Except String StmtOutcome := do
  unless mod == Compiler.ECM.SolidityRevertMemory.module do
    throw "closed memory revert metadata differs"
  let some [offset, size] := evalExprList oracle fields state args
    | throw "memory revert argument evaluation unsupported"
  return .revertWithData ((state.world.byteMemory.slice offset size).map fun byte =>
    UInt8.ofNat byte.val)

/-! ## Statement denotation (mirrors event-less `SourceSemantics.execStmt`) -/

def valuesAsEventArgs (values : List Nat) : List Verity.Core.Uint256 :=
  values.map (fun value => Verity.Core.Uint256.ofNat value)

def execForEachLoop
    (varName : String)
    (runBody : DenoteState → StmtOutcome) :
    DenoteState → Nat → Nat → StmtOutcome
  | state, _, 0 => .continue state
  | state, index, remaining + 1 =>
      let loopState :=
        { state with bindings := bindValue state.bindings varName (wordNormalize index) }
      match runBody loopState with
      | .continue next => execForEachLoop varName runBody next (index + 1) remaining
      | .stop next => .stop next
      | .return value next => .return value next
      | .revert => .revert
      | .revertWithData data => .revertWithData data

def msbIndex (bitmap : Nat) : Nat :=
  if bitmap = 0 then 0 else Nat.log2 bitmap

def clearMsb (bitmap : Nat) : Nat :=
  let idx := msbIndex bitmap
  if bitmap = 0 then 0 else bitmap - 2 ^ idx

def execForEachSetBitLoop
    (varName : String)
    (runBody : DenoteState → StmtOutcome) :
    Nat → DenoteState → Nat → StmtOutcome
  | 0, state, _ => .continue state
  | fuel + 1, state, bitmap =>
      if bitmap = 0 then
        .continue state
      else
        let idx := msbIndex bitmap
        let loopState :=
          { state with bindings := bindValue state.bindings varName (wordNormalize idx) }
        match runBody loopState with
        | .continue next => execForEachSetBitLoop varName runBody fuel next (clearMsb bitmap)
        | .stop next => .stop next
        | .return value next => .return value next
        | .revert => .revert
        | .revertWithData data => .revertWithData data

/-- `Stmt.forEachWhile` iteration (#2916): before every iteration check the guard
    is evaluated (failure reverts); the loop stops once `remaining` reaches zero or
    the guard is zero, and otherwise binds `varName` to the index and runs the body.
    This is the evaluation order of the lowered Yul condition
    `and(lt(idx, cnt), iszero(iszero(guard)))`, which evaluates the guard on every check. -/
def execForEachWhileLoop
    (varName : String)
    (evalGuard : DenoteState → Option Nat)
    (runBody : DenoteState → StmtOutcome) :
    DenoteState → Nat → Nat → StmtOutcome
  | state, _, 0 =>
      match evalGuard state with
      | some _ => .continue state
      | none => .revert
  | state, index, remaining + 1 =>
      match evalGuard state with
      | none => .revert
      | some guardValue =>
          if guardValue = 0 then
            .continue state
          else
            let loopState :=
              { state with bindings := bindValue state.bindings varName (wordNormalize index) }
            match runBody loopState with
            | .continue next =>
                execForEachWhileLoop varName evalGuard runBody next (index + 1) remaining
            | .stop next => .stop next
            | .return value next => .return value next
            | .revert => .revert
            | .revertWithData data => .revertWithData data

mutual
  def execStmt (oracle : DenoteOracle) (fields : List Field) :
      DenoteState → Stmt → StmtOutcome
    | state, .letVar name value =>
        match evalExpr oracle fields state value with
        | some resolved =>
            .continue { state with bindings := bindValue state.bindings name resolved }
        | none => .revert
    | state, .assignVar name value =>
        match evalExpr oracle fields state value with
        | some resolved =>
            .continue { state with bindings := bindValue state.bindings name resolved }
        | none => .revert
    | state, .setStorage fieldName value =>
        match findFieldWriteSlots fields fieldName, evalExpr oracle fields state value with
        | some slots, some resolved =>
            .continue { state with world := writeUintFieldSlots fields fieldName state.world slots resolved }
        | _, _ => .revert
    | state, .setStorageWord fieldName wordOffset value =>
        match findFieldWriteSlots fields fieldName, evalExpr oracle fields state value with
        | some slots, some resolved =>
            .continue
              { state with
                  world := writeStorageWordFieldSlots fields fieldName state.world slots wordOffset resolved }
        | _, _ => .revert
    | state, .setMapping fieldName key value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey, some resolved =>
            .continue
              { state with
                  world := writeAddressKeyedMappingFieldSlots
                    oracle fields fieldName state.world slots resolvedKey resolved }
        | _, _, _ => .revert
    | state, .setMappingWord fieldName key wordOffset value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey, some resolved =>
            .continue
               { state with
                   world := writeAddressKeyedMappingWordFieldSlots
                     oracle fields fieldName state.world slots resolvedKey wordOffset resolved }
        | _, _, _ => .revert
    | state, .setMappingPackedWord fieldName key wordOffset packed value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey, some resolved =>
            if packedBitsValid packed then
              .continue
                { state with
                    world := writeAddressKeyedMappingPackedWordFieldSlots oracle
                      fields fieldName state.world slots resolvedKey wordOffset packed resolved }
            else
              .revert
        | _, _, _ => .revert
    | state, .setStructMember fieldName key memberName value =>
        match findFieldWriteSlots fields fieldName,
            findStructMembers fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some members, some resolvedKey, some resolved =>
            match findStructMember members memberName with
            | some { wordOffset := wordOffset, packed := none, .. } =>
                .continue
                  { state with
                      world := writeAddressKeyedMappingWordFieldSlots
                        oracle fields fieldName state.world slots resolvedKey wordOffset resolved }
            | some { wordOffset := wordOffset, packed := some packed, .. } =>
                if packedBitsValid packed then
                  .continue
                    { state with
                        world := writeAddressKeyedMappingPackedWordFieldSlots oracle
                          fields fieldName state.world slots resolvedKey wordOffset packed resolved }
                else
                  .revert
            | _ => .revert
        | _, _, _, _ => .revert
    | state, .setMapping2 fieldName key1 key2 value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key1,
            evalExpr oracle fields state key2,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey1, some resolvedKey2, some resolved =>
            .continue
              { state with
                  world :=
                    writeAddressKeyedMapping2FieldSlots
                      oracle fields fieldName state.world slots resolvedKey1 resolvedKey2 resolved }
        | _, _, _, _ => .revert
    | state, .setMapping2Word fieldName key1 key2 wordOffset value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key1,
            evalExpr oracle fields state key2,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey1, some resolvedKey2, some resolved =>
            .continue
              { state with
                  world :=
                    writeAddressKeyedMapping2WordFieldSlots oracle
                      fields
                      fieldName
                      state.world
                      slots
                      resolvedKey1
                      resolvedKey2
                      wordOffset
                      resolved }
        | _, _, _, _ => .revert
    | state, .setStructMember2 fieldName key1 key2 memberName value =>
        match findFieldWriteSlots fields fieldName,
            findStructMembers fields fieldName,
            evalExpr oracle fields state key1,
            evalExpr oracle fields state key2,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some members, some resolvedKey1, some resolvedKey2, some resolved =>
            match findStructMember members memberName with
            | some { wordOffset := wordOffset, packed := none, .. } =>
                .continue
                  { state with
                      world := writeAddressKeyedMapping2WordFieldSlots
                        oracle fields fieldName state.world slots resolvedKey1 resolvedKey2 wordOffset resolved }
            | some { wordOffset := wordOffset, packed := some packed, .. } =>
                if packedBitsValid packed then
                  .continue
                    { state with
                        world := writeAddressKeyedMapping2PackedWordFieldSlots oracle
                          fields fieldName state.world slots resolvedKey1 resolvedKey2 wordOffset packed resolved }
                else
                  .revert
            | _ => .revert
        | _, _, _, _, _ => .revert
    | state, .setMappingUint fieldName key value =>
        match findFieldWriteSlots fields fieldName,
            evalExpr oracle fields state key,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKey, some resolved =>
            .continue
              { state with
                  world := writeUintKeyedMappingFieldSlots
                    oracle fields fieldName state.world slots resolvedKey resolved }
        | _, _, _ => .revert
    | state, .setMappingChain fieldName keys value =>
        match findFieldWriteSlots fields fieldName,
            evalExprList oracle fields state keys,
            evalExpr oracle fields state value with
        | some slots@(_ :: _), some resolvedKeys, some resolved =>
            .continue
              { state with
                  world := writeAddressKeyedMappingChainFieldSlots
                    oracle fields fieldName state.world slots resolvedKeys resolved }
        | _, _, _ => .revert
    | state, .storageArrayPush fieldName value =>
        match findFieldWithResolvedSlot fields fieldName, evalExpr oracle fields state value with
        | some ({ ty := .dynamicArray _, .. }, slot), some resolved =>
            let updated := state.world.readArray slot ++ [(resolved : Verity.Core.Uint256)]
            .continue { state with world := writeStorageArray state.world slot updated }
        | _, _ => .revert
    | state, .storageArrayPop fieldName =>
        match findFieldWithResolvedSlot fields fieldName with
        | some ({ ty := .dynamicArray _, .. }, slot) =>
            match storageArrayDropLast? (state.world.readArray slot) with
            | some updated =>
                .continue { state with world := writeStorageArray state.world slot updated }
            | none => .revert
        | _ => .revert
    | state, .setStorageArrayElement fieldName index value =>
        match findFieldWithResolvedSlot fields fieldName,
            evalExpr oracle fields state index,
            evalExpr oracle fields state value with
        | some ({ ty := .dynamicArray _, .. }, slot), some idx, some resolved =>
            match storageArraySetAt (state.world.readArray slot) idx resolved with
            | some updated =>
                .continue { state with world := writeStorageArray state.world slot updated }
            | none => .revert
        | some ({ ty := .fixedArrayUint128 size, .. }, _), some idx, some resolved =>
            match findFieldWriteSlots fields fieldName >>= fun slots =>
                writeFixedUint128ArrayElementSlots state.world slots size idx resolved with
            | some world => .continue { state with world := world }
            | none => .revert
        | some ({ ty := .uint256, .. }, _), some idx, some resolved =>
            .continue { state with world := writeMappingTargets fields fieldName state.world [idx] resolved }
        | _, _, _ => .revert
    | state, .setStorageAddr fieldName value =>
        match findFieldWriteSlots fields fieldName, evalExpr oracle fields state value with
        | some slots, some resolved =>
            .continue { state with world := writeAddressFieldSlots fields fieldName state.world slots resolved }
        | _, _ => .revert
    | state, .setImmutable name value =>
        match evalExpr oracle fields state value with
        | some resolved =>
            .continue
              { state with
                  immutable := fun immName =>
                    if immName == name then resolved else state.immutable immName }
        | none => .revert
    | state, .mstore offset value =>
        match evalExpr oracle fields state offset, evalExpr oracle fields state value with
        | some resolvedOffset, some resolvedValue =>
            .continue {
              state with
              world := state.world.writePhysicalMemoryValue resolvedOffset resolvedValue
            }
        | _, _ => .revert
    | state, .tstore offset value =>
        match evalExpr oracle fields state offset, evalExpr oracle fields state value with
        | some resolvedOffset, some resolvedValue =>
            let resolvedOffset := wordNormalize resolvedOffset
            .continue {
              state with
              world := state.world.writeTransient resolvedOffset resolvedValue
            }
        | _, _ => .revert
    | state, .calldatacopy destOffset sourceOffset size =>
        match evalExpr oracle fields state destOffset, evalExpr oracle fields state sourceOffset,
            evalExpr oracle fields state size with
        | some dst, some src, some sz =>
            .continue { state with
              world := state.world.copyPhysicalMemory
                (match state.rawCalldata with
                 | some bytes => rawPhysicalByte bytes
                 | none => DynamicAbi.calldataPhysicalByte state.selector state.world.calldata)
                dst src sz }
        | _, _, _ => .revert
    | state, .returndataCopy destOffset sourceOffset size =>
        match evalExpr oracle fields state destOffset, evalExpr oracle fields state sourceOffset,
            evalExpr oracle fields state size with
        | some dst, some src, some sz =>
            match state.world.rawReturndata with
            | some bytes =>
                if src + sz ≤ bytes.length then
                  let world := state.world.copyPhysicalMemory (rawPhysicalByte bytes) dst src sz
                  .continue { state with world }
                else .revert
            | none =>
                -- Same bounded-copy semantics as `SourceSemantics.execStmt` and the
                -- IR interpreter: in-bounds extents copy the bytes into physical
                -- memory; out-of-bounds extents revert identically.
                if src + sz ≤ 32 * state.world.returndata.length then
                  .continue { state with
                    world := state.world.copyPhysicalMemory
                      (DenoteMemory.wordListByte state.world.returndata) dst src sz }
                else .revert
        | _, _, _ => .revert
    | state, .require cond message =>
        match evalExpr oracle fields state cond with
        | some resolved =>
            if resolved != 0 then .continue state else .revertWithData (errorStringBytes message)
        | none => .revert
    | state, .requireError cond name args =>
        match evalExpr oracle fields state cond with
        | some resolved =>
            if resolved != 0 then
              .continue state
            else
              match evalExprList oracle fields state args with
              | none => .revert
              | some values =>
                  match customErrorBytes oracle state.errors name values with
                  | some bytes => .revertWithData bytes
                  | none => .revert
        | none => .revert
    | state, .revertError name args =>
        match evalExprList oracle fields state args with
        | none => .revert
        | some values =>
            match customErrorBytes oracle state.errors name values with
            | some bytes => .revertWithData bytes
            | none => .revert
    | state, .panicCode code =>
        match evalExpr oracle fields state code with
        | some value => .revertWithData (panicBytes value)
        | none => .revert
    | _, .panic code => .revertWithData (panicBytes code.toNat)
    | state, .return value =>
        match evalExpr oracle fields state value with
        | some resolved => .return resolved
            { state with
                world := state.world.writePhysicalMemoryValue 0 resolved }
        | none => .revert
    | state, .stop => .stop { state with observedStop := true }
    | state, .ite cond thenBranch elseBranch =>
        match evalExpr oracle fields state cond with
        | some resolved =>
            if resolved != 0 then
              execStmtList oracle fields state thenBranch
            else
              execStmtList oracle fields state elseBranch
        | none => .revert
    | state, .emit eventName args =>
        match evalExprList oracle fields state args with
        | some resolved =>
            -- Event-less semantics: matches `SourceSemantics.execStmt`'s `.emit`
            -- arm, which calls the event helpers with an empty `EventDef` list.
            .continue { state with
              world := {
                state.world with
                events := state.world.events ++
                  [{ name := eventName
                     args := valuesAsEventArgs resolved
                     indexedArgs := [] }] } }
        | none => .revert
    | state, .forEach varName count body =>
        match evalExpr oracle fields state count with
        | some bound =>
            let initialLoopState :=
              { state with bindings := bindValue state.bindings varName (wordNormalize 0) }
            execForEachLoop varName
              (fun loopState => execStmtList oracle fields loopState body)
              initialLoopState 0 bound
        | none => .revert
    | state, .forEachSetBit varName bitmap body =>
        match evalExpr oracle fields state bitmap with
        | some bits =>
            execForEachSetBitLoop varName
              (fun loopState => execStmtList oracle fields loopState body)
              256 state bits
        | none => .revert
    | state, .forEachWhile varName count guard body =>
        match evalExpr oracle fields state count with
        | some bound =>
            let initialLoopState :=
              { state with bindings := bindValue state.bindings varName (wordNormalize 0) }
            execForEachWhileLoop varName
              (fun loopState => evalExpr oracle fields loopState guard)
              (fun loopState => execStmtList oracle fields loopState body)
              initialLoopState 0 bound
        | none => .revert
    | state, .externalCallBind resultVars _externalName args =>
        match evalExprList oracle fields state args with
        | some _ =>
            if state.externalCallSucceeded state.externalCallIndex then
              let retVals := state.externalCallReturnValues state.externalCallIndex
              if retVals.length != resultVars.length then .revert
              else
                .continue
                  { state with
                      world := { (state.externalCallPostWorld state.externalCallIndex).getD
                        state.world with
                        returndata := retVals.map wordNormalize, rawReturndata := none }
                      bindings := bindValues state.bindings resultVars
                        (retVals.map wordNormalize)
                      externalCallIndex := state.externalCallIndex + 1 }
            else .revertWithData (state.externalCallRevertData state.externalCallIndex)
        | none => .revert
    | state, .tryExternalCallBind successVar resultVars _externalName args =>
        match evalExprList oracle fields state args with
        | some _ =>
            let retVals := state.externalCallReturnValues state.externalCallIndex
            if state.externalCallSucceeded state.externalCallIndex then
              if retVals.length != resultVars.length then .revert
              else
                .continue
                  { state with
                      world := { (state.externalCallPostWorld state.externalCallIndex).getD
                        state.world with
                        returndata := retVals.map wordNormalize, rawReturndata := none }
                      bindings := bindValues
                        (bindValue state.bindings successVar 1)
                        resultVars (retVals.map wordNormalize)
                      externalCallIndex := state.externalCallIndex + 1 }
            else
              .continue
                { state with
                    world := { state.world with
                      returndata := retVals.map wordNormalize
                      rawReturndata := some (state.externalCallRevertData state.externalCallIndex) }
                    bindings := bindValues
                      (bindValue state.bindings successVar 0)
                      resultVars (retVals.map wordNormalize)
                    externalCallIndex := state.externalCallIndex + 1 }
        | none => .revert
    | state, .ecm mod args =>
        match mod.byteTransport with
        | some (.staticUint256 resultVar selector numStaticArgs) =>
            match executeByteStaticCall oracle fields state mod resultVar selector numStaticArgs args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.staticBool resultVar selector numStaticArgs) =>
            match executeByteStaticBoolCall oracle fields state mod resultVar selector numStaticArgs args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.staticBytesUint256 resultVar selector) =>
            match executeByteStaticBytesUint256Call oracle fields state mod resultVar selector args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.staticBytesBool resultVar selector) =>
            match executeByteStaticBytesBoolCall oracle fields state mod resultVar selector args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.create2 resultVar) =>
            match executeByteCreate2 oracle fields state mod resultVar args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.create2Dynamic resultVar) =>
            match executeByteCreate2Dynamic oracle fields state mod resultVar args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.log eventName topicCount) =>
            match executeByteLog oracle fields state mod eventName topicCount args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.optionalBoolCall resultVar selector numWordArgs) =>
            match executeByteOptionalBoolCall oracle fields state mod resultVar selector
                numWordArgs args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.callBytesUint256 resultVar selector) =>
            match executeByteCallBytesUint256 oracle fields state mod resultVar selector args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.callBytesBool resultVar selector) =>
            match executeByteCallBytesBool oracle fields state mod resultVar selector args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.extCodeSize resultVar) =>
            match executeByteExtCodeSize oracle fields state mod resultVar args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.extCodeHash resultVar) =>
            match executeByteExtCodeHash oracle fields state mod resultVar args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.extCodeCopy resultVar) =>
            match executeByteExtCodeCopy oracle fields state mod resultVar args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some .returnMemory =>
            match executeByteReturnMemory oracle fields state mod args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some .returnRawMemory =>
            match executeByteReturnRawMemory oracle fields state mod args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some .rawCalldataCopy =>
            match executeRawCalldataCopy oracle fields state mod args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.paddedCalldataInput sizeVar) =>
            match executePaddedCalldataInput oracle fields state mod sizeVar args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.rawCalldataAppend metaCount) =>
            match executeRawCalldataAppend oracle fields state mod metaCount args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some .revertMemory =>
            match executeByteRevertMemory oracle fields state mod args with
            | .ok outcome => outcome
            | .error _ => .revert
        | some (.yulMemoryCall isStatic resultVar) =>
            match executeByteYulMemoryCall oracle fields state mod isStatic resultVar args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.yulMemoryValueCall resultVar) =>
            match executeByteYulMemoryValueCall oracle fields state mod resultVar args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | some (.yulMemoryDelegateCall resultVar) =>
            match executeByteYulMemoryDelegateCall oracle fields state mod resultVar args with
            | .ok (outcome, _) => outcome
            | .error _ => .revert
        | none =>
            match evalExprList oracle fields state args with
            | some _ =>
                if state.externalCallSucceeded state.externalCallIndex then
                  let retVals := state.externalCallReturnValues state.externalCallIndex
                  if retVals.length != mod.resultVars.length then .revert
                  else
                    .continue
                      { state with
                          world := { mod.committedWorld
                            (state.externalCallPostWorld state.externalCallIndex) state.world with
                            returndata := retVals.map wordNormalize, rawReturndata := none }
                          bindings := bindValues state.bindings mod.resultVars
                            (retVals.map wordNormalize)
                          externalCallIndex := state.externalCallIndex + 1 }
                else .revertWithData
                  (mod.failedRevertBytes (state.externalCallRevertData state.externalCallIndex))
            | none => .revert
    | _, .revertEmpty => .revertWithData []
    | state, .revertReturndata => .revertWithData
        (state.world.rawReturndata.getD (returndataRevertBytes state.world.returndata))
    | state, .returnReturndata =>
        .stop { state with
          observedReturnBytes :=
            some (state.world.rawReturndata.getD (returndataRevertBytes state.world.returndata))
          observedStop := false }
    | state, .revertMemory offset size =>
        match evalExpr oracle fields state offset, evalExpr oracle fields state size with
        | some off, some sz =>
            .revertWithData ((state.world.byteMemory.slice off sz).map fun byte => UInt8.ofNat byte.val)
        | _, _ => .revert
    | state, .returnValues values =>
        match evalExprList oracle fields state values with
        | some resolved =>
            .stop { state with observedReturnWords := some (resolved.map wordNormalize), observedStop := false }
        | none => .revert
    | state, .returnBytes name =>
        match dynamicArrayBinding? state.bindings name with
        | some (dataOffset, length) =>
            .stop { state with
              observedReturnWords := some (returnBytesWords state.selector state.world.calldata
                state.world.memory (name.startsWith "_verity_memret_") dataOffset length)
              observedStop := false }
        | none => .revert
    | state, .internalCall functionName args =>
        match state.internalCall, evalExprList oracle fields state args with
        | some handler, some resolved =>
            match handler functionName resolved state.world with
            | .returned nextWorld _ =>
                .continue { state with world := nextWorld }
            | .haltedReturn nextWorld retWords retBytes obsStop =>
                .stop { state with
                  world := nextWorld
                  observedReturnWords := retWords
                  observedReturnBytes := retBytes
                  observedStop := obsStop }
            | .reverted => .revert
            | .revertedWithData data => .revertWithData data
        | _, _ => .revert
    | state, .internalCallAssign names functionName args =>
        match state.internalCall, evalExprList oracle fields state args with
        | some handler, some resolved =>
            match handler functionName resolved state.world with
            | .returned nextWorld values =>
                if values.length == names.length then
                  .continue { state with
                    world := nextWorld
                    bindings := bindValues state.bindings names values }
                else .revert
            | .haltedReturn nextWorld retWords retBytes obsStop =>
                .stop { state with
                  world := nextWorld
                  observedReturnWords := retWords
                  observedReturnBytes := retBytes
                  observedStop := obsStop }
            | .reverted => .revert
            | .revertedWithData data => .revertWithData data
        | _, _ => .revert
    | _, _ => .revert

  def execStmtList (oracle : DenoteOracle) (fields : List Field) :
      DenoteState → List Stmt → StmtOutcome
    | state, [] => .continue state
    | state, stmt :: rest =>
        match execStmt oracle fields state stmt with
        | .continue next => execStmtList oracle fields next rest
        | .stop next => .stop next
        | .return value next => .return value next
        | .revert => .revert
        | .revertWithData data => .revertWithData data
end

/-! ## Function denotation (mirrors `SourceSemantics.interpretFunction`) -/

/-- Mirrors `Compiler.Proofs.IRGeneration.IRTransaction`, compiler-free. -/
structure DenoteTransaction where
  sender : Nat
  msgValue : Nat := 0
  thisAddress : Nat := 0
  blockTimestamp : Nat := 0
  blockNumber : Nat := 0
  chainId : Nat := 0
  blobBaseFee : Nat := 0
  txOrigin : Nat := 0
  functionSelector : Nat
  args : List Nat
  deriving Repr

/-- Mirrors `SourceSemantics.SourceContractResult`. -/
structure DenoteResult where
  success : Bool
  returnValue : Option Nat
  /-- Multi-word return observed from `Stmt.returnValues`.
      Empty when the frame returned a single word or no word.
      Order is the source order of the return expressions. -/
  returnWords : List Nat := []
  /-- Exact bytes from an observed revert; none is not an invented empty payload. -/
  revertData : Option (List UInt8) := none
  /-- Exact bytes of a byte-level success return (`Stmt.returnReturndata`); `none` when the
      frame returned ABI words (`returnValue` / `returnWords`) or nothing. -/
  returnData : Option (List UInt8) := none
  finalStorage : Nat → Nat
  events : List (List Nat)

def encodeEvent (ev : Verity.Event) : List Nat :=
  ev.indexedArgs.map (fun arg => arg.val) ++ ev.args.map (fun arg => arg.val)

def encodeEvents (events : List Verity.Event) : List (List Nat) :=
  events.map encodeEvent

def revertedResult (oracle : DenoteOracle) (spec : CompilationModel)
    (initialWorld : Verity.ContractState) : DenoteResult :=
  { success := false
    returnValue := none
    finalStorage := encodeStorage oracle spec initialWorld
    events := encodeEvents initialWorld.events }

def successResult (oracle : DenoteOracle) (spec : CompilationModel)
    (world : Verity.ContractState) (ret : Option Nat) (returnWords : List Nat := [])
    (returnData : Option (List UInt8) := none) : DenoteResult :=
  { success := true
    returnValue := ret
    returnWords := returnWords
    returnData := returnData
    finalStorage := encodeStorage oracle spec world
    events := encodeEvents world.events }

/-- Strict ABI decoding of a scalar head word (see
`DynamicAbi.decodeSupportedParamWord`): an invalid encoding of `ty` fails, so
the call reverts. -/
def decodeSupportedParamWord (ty : ParamType) (word : Nat) : Option Nat :=
  let word := wordNormalize word
  match ty with
  | .uint256 | .int256 | .bytes32 => some word
  | .uint8 => DynamicAbi.validatedWord (word &&& (uint8Modulus - 1)) word
  | .uint16 => DynamicAbi.validatedWord (word &&& (2^16 - 1)) word
  | .uintN bits => DynamicAbi.validatedWord (word &&& (2 ^ bits - 1)) word
  | .intN bits => DynamicAbi.validatedWord
      (Verity.Core.Uint256.signextend
        (Verity.Core.Uint256.ofNat (bits / 8 - 1))
        (Verity.Core.Uint256.ofNat word)).val word
  | .bytesN bytes => DynamicAbi.validatedWord
      (word &&& ((2 ^ (8 * bytes) - 1) * 2 ^ (8 * (32 - bytes)))) word
  | .address => DynamicAbi.validatedWord (word &&& Compiler.Constants.addressMask) word
  | .bool => DynamicAbi.validatedWord (if word = 0 then 0 else 1) word
  | _ => none

def bindSupportedParams (params : List Param) (args : List Nat) : Option Env :=
  match params, args with
  | [], _ => some []
  | _ :: _, [] => none
  | param :: rest, arg :: restArgs => do
      let value ← decodeSupportedParamWord param.ty arg
      let bindings ← bindSupportedParams rest restArgs
      pure ((param.name, value) :: bindings)

def bindExternalParam (selector : Nat) (calldata : List Nat)
    (headSize baseOffset headOffset : Nat) (param : Param) :
    Option Env :=
  DynamicAbi.bindExternalParam selector calldata headSize baseOffset headOffset param

def bindExternalParamsFrom (selector : Nat) (calldata : List Nat)
    (headSize baseOffset : Nat) (params : List Param) (headOffset : Nat) : Option Env :=
  DynamicAbi.bindExternalParamsFrom selector calldata headSize baseOffset params headOffset

def bindExternalParams (selector : Nat) (params : List Param) (calldata : List Nat) :
    Option Env :=
  DynamicAbi.bindExternalParams selector params calldata

/-- Enter a frame through the raw byte path: the transaction's exact bytes drive `calldatasize()`
and every `calldataload`, and the selector word is `none` below four bytes. The word-shaped
`calldata` list is left empty: the raw view is the single source of truth for this frame. -/
def withRawFrame (state : DenoteState) (bytes : List UInt8) : DenoteState :=
  { state with
    rawCalldata := some bytes
    selector := if bytes.length < 4 then 0 else
      ((bytes.take 4).foldl (fun acc b => acc * 256 + b.toNat) 0) % 2 ^ 32
    world := { state.world with
      calldataSize := Verity.Core.Uint256.ofNat bytes.length
      calldata := []
      returndata := []
      rawReturndata := none } }

def withTransactionContext (world : Verity.ContractState) (tx : DenoteTransaction) :
    Verity.ContractState :=
  { world with
    sender := Verity.wordToAddress tx.sender
    thisAddress := Verity.wordToAddress tx.thisAddress
    msgValue := tx.msgValue
    blockTimestamp := tx.blockTimestamp
    blockNumber := tx.blockNumber
    chainId := tx.chainId
    blobBaseFee := tx.blobBaseFee
    txOrigin := Verity.wordToAddress tx.txOrigin
    calldataSize := Verity.Core.Uint256.ofNat (4 + tx.args.length * 32)
    calldata := tx.args
    returndata := []
    rawReturndata := none }

/-- EIP-211 makes the returndata buffer frame-local: the transaction frame
    starts empty, so a buffer left over from an earlier execution cannot be
    observed by this frame's `returndatasize()` reads. -/
theorem returndata_withTransactionContext (world : Verity.ContractState)
    (tx : DenoteTransaction) :
    (withTransactionContext world tx).returndata = [] :=
  rfl

/-- Big-endian 32-byte word decoded from a byte list, zero-padded on the right. -/
def bytesToWordBigEndian (bytes : List UInt8) : Nat :=
  (List.range 32).foldl (fun acc index =>
    acc * 256 + (bytes.getD index 0).toNat) 0

/-- Extract the 4-byte function selector and right-zero-padded 32-byte argument words from
raw ABI calldata bytes. Returns `none` when `payload.length < 4`. -/
def decodeSubcallPayload (payload : List UInt8) : Option (Nat × List Nat) :=
  if payload.length < 4 then none
  else
    let b0 := (payload.getD 0 0).toNat
    let b1 := (payload.getD 1 0).toNat
    let b2 := (payload.getD 2 0).toNat
    let b3 := (payload.getD 3 0).toNat
    let selector := ((b0 * 256 + b1) * 256 + b2) * 256 + b3
    let argBytes := payload.drop 4
    let wordCount := (argBytes.length + 31) / 32
    let words := (List.range wordCount).map fun idx =>
      bytesToWordBigEndian (argBytes.drop (32 * idx))
    some (selector, words)

/-- Commit a successful self-`delegatecall` child world back into the caller's frame:
keeps all child persistent/transient storage, storage arrays, logs, balance, and account
world, while restoring caller-local memory, calldata, selector, and returndata. -/
def commitSelfDelegateWorld (callerWorld childWorld : Verity.ContractState) :
    Verity.ContractState :=
  { childWorld with
    memory := callerWorld.memory
    byteMemory := callerWorld.byteMemory
    calldata := callerWorld.calldata
    calldataSize := callerWorld.calldataSize
    selector := callerWorld.selector
    returndata := callerWorld.returndata
    rawReturndata := callerWorld.rawReturndata }

/-- Build the child frame's initial `ContractState` for an in-place self-`delegatecall`:
preserves `sender`, `msgValue`, `thisAddress`, `txOrigin`, block/tx env, persistent and
transient storage, storage arrays, logs, balance, and account world, while isolating child
memory/returndata and swapping `(calldata, calldataSize, selector)` to the subcall payload. -/
def selfDelegateChildWorld (callerWorld : Verity.ContractState)
    (selector : Nat) (args : List Nat) (payloadSize : Nat) : Verity.ContractState :=
  { callerWorld with
    memory := fun _ => 0
    byteMemory := DenoteMemory.Memory.empty
    calldataSize := Verity.Core.Uint256.ofNat payloadSize
    calldata := args
    selector := selector
    returndata := []
    rawReturndata := none }

/-- Interpret a self-`delegatecall` child's `StmtOutcome`: commits on explicit return/stop,
rolls back to `callerWorld` with exact revert bytes on `.revertWithData`, and fails closed
on `.continue` or payload-free `.revert`. -/
def selfDelegateChildOutcome (callerWorld : Verity.ContractState) :
    StmtOutcome → Except String (Bool × Verity.ContractState × List UInt8)
  | .continue _ => .error "self-delegatecall child fell through without an explicit return"
  | .stop final =>
      if final.observedStop then
        .ok (true, commitSelfDelegateWorld callerWorld final.world, [])
      else if let some bytes := final.observedReturnBytes then
        .ok (true, commitSelfDelegateWorld callerWorld final.world, bytes)
      else match final.observedReturnWords with
      | none => .error "self-delegatecall child stopped without an explicit return observation"
      | some words =>
          .ok (true, commitSelfDelegateWorld callerWorld final.world, words.flatMap wordBytes)
  | .return value final =>
      .ok (true, commitSelfDelegateWorld callerWorld final.world, wordBytes value)
  | .revert => .error "self-delegatecall child failed without an exact revert payload"
  | .revertWithData bytes => .ok (false, callerWorld, bytes)

/-- Default recursion-depth fuel for outlined internal helper dispatch. -/
def defaultInternalCallFuel : Nat := 16

/-- Structurally terminating in-place dispatcher for `isInternal := true` helpers of a
`CompilationModel`. Shares the caller's physical memory, storage, and calldata frame; propagates
EVM-level memory returns (`observedReturnBytes.isSome`) and reverts out of the enclosing root. -/
def buildInternalCallHandler (oracle : DenoteOracle) (spec : CompilationModel)
    (selector : Nat)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0)
    (byteCalls : ByteCallEnvironment := {}) : Nat → InternalCallHandler
  | 0, _, _, _ => .reverted
  | fuel + 1, name, args, callerWorld =>
      match spec.functions.find? (fun f => f.isInternal && f.name == name) with
      | none => .reverted
      | some fn =>
          if args.length != fn.params.length then .reverted
          else
            let paramBindings : Env :=
              (fn.params.map (·.name)).zip (args.map wordNormalize)
            let calleeState : DenoteState :=
              { world := callerWorld
                immutable := immutables
                bindings := paramBindings
                selector := selector
                errors := spec.errors
                byteCallAdversary := byteCalls.adversary
                byteCallGas := byteCalls.gas
                selfDelegate := byteCalls.selfDelegate
                internalCall := some (buildInternalCallHandler oracle spec selector immutables byteCalls fuel) }
            match execStmtList oracle (effectiveFields spec) calleeState fn.body with
            | .continue final => .returned final.world []
            | .stop final =>
                if final.observedReturnBytes.isSome then
                  .haltedReturn final.world final.observedReturnWords final.observedReturnBytes final.observedStop
                else match final.observedReturnWords with
                | some words => .returned final.world words
                | none =>
                    if final.observedStop then .returned final.world []
                    else .reverted
            | .return value final => .returned final.world [wordNormalize value]
            | .revert => .reverted
            | .revertWithData data => .revertedWithData data

/-- Default recursion-depth fuel for in-place self-`delegatecall` dispatch. -/
def defaultSelfDelegateFuel : Nat := 8

/-- Structurally terminating in-place self-`delegatecall` dispatcher for a `CompilationModel`.
Dispatches `address(this).delegatecall(payload)` directly against `dispatchTable` with
explicit recursion fuel. Fails closed (`.error`) if fuel is exhausted, if `selector` is
ambiguous, or if a `< 4`-byte / unknown-selector payload hits a contract with fallback/receive.
When no fallback/receive exists, `< 4`-byte payloads, unknown selectors, and ABI head/decode
failures revert with empty data `[]` (matching Solidity/EVM and compiled Yul). -/
def buildSelfDelegateHandler (oracle : DenoteOracle) (spec : CompilationModel)
    (dispatchTable : List (Nat × FunctionSpec)) (hasFallbackOrReceive : Bool)
    (immutables : String → Verity.Core.Uint256 := fun _ => 0)
    (byteCalls : ByteCallEnvironment := {}) : Nat → SelfDelegateHandler
  | 0, _, _ => .error "self-delegatecall recursion depth exceeded"
  | fuel + 1, payload, callerWorld =>
      match decodeSubcallPayload payload with
      | none =>
          if hasFallbackOrReceive then
            .error "self-delegatecall fallback/receive dispatch unsupported"
          else
            .ok (false, callerWorld, [], [])
      | some (selector, args) =>
          match dispatchTable.filter (·.1 == selector) with
          | [] =>
              if hasFallbackOrReceive then
                .error "self-delegatecall fallback/receive dispatch unsupported"
              else
                .ok (false, callerWorld, [], [])
          | [(_, fn)] =>
              if !fn.isPayable && callerWorld.msgValue.val != 0 then
                .ok (false, callerWorld, [], [])
              else
              let minHead := paramHeadSizeList (fn.bindingParams.map (·.ty))
              if !fn.bindingParams.isEmpty && payload.length < 4 + minHead then
                .ok (false, callerWorld, [], [])
              else
                match bindExternalParams selector fn.bindingParams args with
                | none => .ok (false, callerWorld, [], [])
                | some bindings =>
                    let childWorld := selfDelegateChildWorld callerWorld selector args payload.length
                    let childHandler := buildSelfDelegateHandler oracle spec dispatchTable
                      hasFallbackOrReceive immutables byteCalls fuel
                    let childState : DenoteState :=
                      { world := childWorld
                        immutable := immutables
                        bindings := bindings
                        selector := selector
                        errors := spec.errors
                        byteCallAdversary := byteCalls.adversary
                        byteCallGas := byteCalls.gas
                        selfDelegate := some childHandler
                        internalCall :=
                          if spec.functions.any (·.isInternal) then
                            some (buildInternalCallHandler oracle spec selector immutables byteCalls defaultInternalCallFuel)
                          else none }
                    let outcome := execStmtList oracle (effectiveFields spec) childState fn.body
                    match selfDelegateChildOutcome callerWorld outcome with
                    | .ok (ok, postWorld, data) => .ok (ok, postWorld, data, [])
                    | .error msg => .error msg
          | _ :: _ :: _ => .error "ambiguous self-delegatecall selector"

/-- Canonical denotation of an external function of the deep model.
Mirrors `SourceSemantics.interpretFunction` with the event-less statement
semantics (see header note 2). -/
def denoteFunction (oracle : DenoteOracle) (spec : CompilationModel) (fn : FunctionSpec)
    (tx : DenoteTransaction) (initialWorld : Verity.ContractState)
    (externalCallSucceeded : Nat → Bool := fun _ => false)
    (externalCallReturnValues : Nat → List Nat := fun _ => [])
    (externalCallPostWorld : Nat → Option Verity.ContractState := fun _ => none)
    (byteCalls : ByteCallEnvironment := {})
    (immutables : String → Verity.Core.Uint256 := fun _ => 0)
    (externalCallRevertData : Nat → List UInt8 := fun _ => []) : DenoteResult :=
  let worldWithTx := withTransactionContext initialWorld tx
  let fields := effectiveFields spec
  match bindExternalParams tx.functionSelector fn.bindingParams tx.args with
  | none => revertedResult oracle spec worldWithTx
  | some bindings =>
      match execStmtList oracle fields
          { world := worldWithTx, bindings := bindings, selector := tx.functionSelector,
            errors := spec.errors, immutable := immutables,
            externalCallSucceeded := externalCallSucceeded,
            externalCallReturnValues := externalCallReturnValues,
            externalCallPostWorld := externalCallPostWorld,
            externalCallRevertData := externalCallRevertData,
            byteCallAdversary := byteCalls.adversary,
            byteCallGas := byteCalls.gas,
            selfDelegate := byteCalls.selfDelegate,
            internalCall :=
              if spec.functions.any (·.isInternal) then
                some (buildInternalCallHandler oracle spec tx.functionSelector immutables byteCalls defaultInternalCallFuel)
              else none }
          fn.body with
      | .continue state => successResult oracle spec state.world none
      | .stop state =>
          -- Multi-word returns (`Stmt.returnValues`) are observable in
          -- `returnWords` (source order).  `returnValue` stays `none` so that
          -- `toSourceResult` — whose target type has no multi-word field —
          -- still agrees with `SourceSemantics.interpretFunction`, which does
          -- not surface `Stmt.returnValues` payloads.  No `match` on
          -- `observedReturnWords` here: keeping the arm match-free lets the
          -- `denoteFunction_eq` agreement proof close by `simp`.
          successResult oracle spec state.world none
            (returnWords := state.observedReturnWords.getD [])
            (returnData := state.observedReturnBytes)
      | .return value state => successResult oracle spec state.world (some value)
      | .revert => revertedResult oracle spec worldWithTx
      | .revertWithData bytes =>
          { (revertedResult oracle spec worldWithTx) with revertData := some bytes }

/-! ## Smoke checks (oracle-independent scenarios) -/

private def dummyOracle : DenoteOracle :=
  { mappingSlot := fun _ _ => 0
    keccakMemorySlice := fun _ _ _ => 0 }

private def smokeSpec (body : List Stmt) : CompilationModel :=
  { name := "DenoteSmoke"
    fields := []
    constructor := none
    functions := [{ name := "f", params := [], returnType := none, body := body }] }

private def smokeFn (body : List Stmt) : FunctionSpec :=
  { name := "f", params := [], returnType := none, body := body }

private def smokeTx : DenoteTransaction :=
  { sender := 1, functionSelector := 0, args := [] }

#guard (
  (denoteFunction dummyOracle (smokeSpec [.return (.literal 42)])
    (smokeFn [.return (.literal 42)]) smokeTx Verity.defaultState).returnValue =
    some 42)

#guard (
  (denoteFunction dummyOracle
    (smokeSpec [.letVar "x" (.literal 7), .return (.add (.localVar "x") (.literal 5))])
    (smokeFn [.letVar "x" (.literal 7), .return (.add (.localVar "x") (.literal 5))])
    smokeTx Verity.defaultState).returnValue = some 12)

#guard (
  (denoteFunction dummyOracle (smokeSpec [.require (.literal 0) "always fails"])
    (smokeFn [.require (.literal 0) "always fails"]) smokeTx
    Verity.defaultState).success = false)

#guard (
  let world := { Verity.defaultState with
    memory := fun offset => if offset = 96 then 41 else 0 }
  let state : DenoteState :=
    { world := world
      bindings := [("xs_data_offset", 96), ("xs_length", 2)] }
  evalExpr dummyOracle [] state (.memoryArrayLength "xs") = some 2 ∧
    evalExpr dummyOracle [] state (.memoryArrayElement "xs" (.literal 0)) = some 41 ∧
    evalExpr dummyOracle [] state (.memoryArrayElement "xs" (.literal 2)) = none)

#guard (
  let body :=
    [ Stmt.letVar "xs_data_offset" (.literal 96)
    , Stmt.letVar "xs_length" (.literal 1)
    , Stmt.mstore (.literal 96) (.literal 77)
    , Stmt.return (.memoryArrayElement "xs" (.literal 0)) ]
  (denoteFunction dummyOracle (smokeSpec body) (smokeFn body)
    smokeTx Verity.defaultState).returnValue = some 77)

end Compiler.CompilationModel.Denote
