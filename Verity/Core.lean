module

/-
  Verity: Minimal EDSL Core

  This module defines the essential types and primitives for smart contracts.
  Philosophy: Keep it minimal - only add what examples actually need.
-/

public import Verity.Core.Address
public import Verity.Core.AccountState
public import Verity.Core.Int256
public import Verity.Core.NarrowTypes
public import Verity.Core.Panic
public import Verity.Core.RevertPayload
public import Verity.Core.Uint16
public import Verity.Core.Uint256
public import Verity.Core.FiniteSet
public import Verity.Core.Intrinsics
public import Verity.Core.StorageAttr
public import Verity.Core.ByteMemory

public section

namespace Verity

open Verity.Core (FiniteAddressSet)

-- Basic Ethereum types
abbrev Address := Verity.Core.Address
abbrev Bytes32 := Verity.Core.Uint256
abbrev Int256 := Verity.Core.Int256
abbrev Uint16 := Verity.Core.Uint16
abbrev Uint256 := Verity.Core.Uint256
abbrev UIntN := Verity.Core.UIntN
abbrev IntN := Verity.Core.IntN
abbrev BytesN := Verity.Core.BytesN

abbrev Uint24 := UIntN 24
abbrev Uint32 := UIntN 32
abbrev Uint40 := UIntN 40
abbrev Uint48 := UIntN 48
abbrev Uint56 := UIntN 56
abbrev Uint64 := UIntN 64
abbrev Uint72 := UIntN 72
abbrev Uint80 := UIntN 80
abbrev Uint88 := UIntN 88
abbrev Uint96 := UIntN 96
abbrev Uint104 := UIntN 104
abbrev Uint112 := UIntN 112
abbrev Uint120 := UIntN 120
abbrev Uint128 := UIntN 128
abbrev Uint136 := UIntN 136
abbrev Uint144 := UIntN 144
abbrev Uint152 := UIntN 152
abbrev Uint160 := UIntN 160
abbrev Uint168 := UIntN 168
abbrev Uint176 := UIntN 176
abbrev Uint184 := UIntN 184
abbrev Uint192 := UIntN 192
abbrev Uint200 := UIntN 200
abbrev Uint208 := UIntN 208
abbrev Uint216 := UIntN 216
abbrev Uint224 := UIntN 224
abbrev Uint232 := UIntN 232
abbrev Uint240 := UIntN 240
abbrev Uint248 := UIntN 248

abbrev Int8 := IntN 8
abbrev Int16 := IntN 16
abbrev Int24 := IntN 24
abbrev Int32 := IntN 32
abbrev Int40 := IntN 40
abbrev Int48 := IntN 48
abbrev Int56 := IntN 56
abbrev Int64 := IntN 64
abbrev Int72 := IntN 72
abbrev Int80 := IntN 80
abbrev Int88 := IntN 88
abbrev Int96 := IntN 96
abbrev Int104 := IntN 104
abbrev Int112 := IntN 112
abbrev Int120 := IntN 120
abbrev Int128 := IntN 128
abbrev Int136 := IntN 136
abbrev Int144 := IntN 144
abbrev Int152 := IntN 152
abbrev Int160 := IntN 160
abbrev Int168 := IntN 168
abbrev Int176 := IntN 176
abbrev Int184 := IntN 184
abbrev Int192 := IntN 192
abbrev Int200 := IntN 200
abbrev Int208 := IntN 208
abbrev Int216 := IntN 216
abbrev Int224 := IntN 224
abbrev Int232 := IntN 232
abbrev Int240 := IntN 240
abbrev Int248 := IntN 248

abbrev Bytes1 := BytesN 1
abbrev Bytes2 := BytesN 2
abbrev Bytes3 := BytesN 3
abbrev Bytes4 := BytesN 4
abbrev Bytes5 := BytesN 5
abbrev Bytes6 := BytesN 6
abbrev Bytes7 := BytesN 7
abbrev Bytes8 := BytesN 8
abbrev Bytes9 := BytesN 9
abbrev Bytes10 := BytesN 10
abbrev Bytes11 := BytesN 11
abbrev Bytes12 := BytesN 12
abbrev Bytes13 := BytesN 13
abbrev Bytes14 := BytesN 14
abbrev Bytes15 := BytesN 15
abbrev Bytes16 := BytesN 16
abbrev Bytes17 := BytesN 17
abbrev Bytes18 := BytesN 18
abbrev Bytes19 := BytesN 19
abbrev Bytes20 := BytesN 20
abbrev Bytes21 := BytesN 21
abbrev Bytes22 := BytesN 22
abbrev Bytes23 := BytesN 23
abbrev Bytes24 := BytesN 24
abbrev Bytes25 := BytesN 25
abbrev Bytes26 := BytesN 26
abbrev Bytes27 := BytesN 27
abbrev Bytes28 := BytesN 28
abbrev Bytes29 := BytesN 29
abbrev Bytes30 := BytesN 30
abbrev Bytes31 := BytesN 31

@[simp] def toInt256 (value : Uint256) : Int256 :=
  Verity.Core.Int256.ofUint256 value

@[simp] def toUint256 (value : Int256) : Uint256 :=
  Verity.Core.Int256.toUint256 value

@[simp] def zeroAddress : Address := 0

@[simp] def addressToWord (a : Address) : Uint256 :=
  (a.toNat : Uint256)

@[simp] def wordToAddress (w : Uint256) : Address :=
  Verity.Core.Address.ofNat (w : Nat)

/-- Replace only the address-sized low bits of a storage word.  Address
views are lenses into word storage, so reserved upper bits survive writes. -/
def writeAddressWord (word : Uint256) (value : Address) : Uint256 :=
  word - addressToWord (wordToAddress word) + addressToWord value

@[simp] theorem writeAddressWord_wordToAddress (word : Uint256) :
    writeAddressWord word (wordToAddress word) = word := by
  simpa only [writeAddressWord, Verity.Core.Uint256.add_comm] using
    Verity.Core.Uint256.sub_add_cancel_left word (addressToWord (wordToAddress word))

@[simp] theorem wordToAddress_writeAddressWord (word : Uint256) (value : Address) :
    wordToAddress (writeAddressWord word value) = value := by
  apply Verity.Core.Address.ext
  change (writeAddressWord word value).val % Verity.Core.Address.modulus = value.val
  have hvalue : (addressToWord value).val = value.val := by
    simp [addressToWord, Verity.Core.Uint256.ofNat]
    exact Nat.mod_eq_of_lt (by
      calc
        value.val < Verity.Core.Address.modulus := value.isLt
        _ < Verity.Core.Uint256.modulus := by
          change 2 ^ 160 < 2 ^ 256
          exact Nat.pow_lt_pow_right (by decide) (by decide))
  have hlow : (addressToWord (wordToAddress word)).val =
      word.val % Verity.Core.Address.modulus := by
    simp [addressToWord, wordToAddress, Verity.Core.Uint256.ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans
      (Nat.mod_lt _ Verity.Core.Address.modulus_pos)
      (by
        change 2 ^ 160 < 2 ^ 256
        exact Nat.pow_lt_pow_right (by decide) (by decide)))
  have hsub : (word - addressToWord (wordToAddress word)).val =
      word.val - word.val % Verity.Core.Address.modulus := by
    change (Verity.Core.Uint256.sub word (addressToWord (wordToAddress word))).val =
      word.val - word.val % Verity.Core.Address.modulus
    rw [Verity.Core.Uint256.subNoWrap]
    · rw [hlow]
    · rw [hlow]
      exact Nat.mod_le _ _
  have hdiv : Verity.Core.Address.modulus ∣ Verity.Core.Uint256.modulus := by
    refine ⟨2 ^ 96, ?_⟩
    change 2 ^ 256 = 2 ^ 160 * 2 ^ 96
    rw [← Nat.pow_add]
  change (word - addressToWord (wordToAddress word) + addressToWord value).val %
      Verity.Core.Address.modulus = value.val
  rw [show (word - addressToWord (wordToAddress word) + addressToWord value).val =
      ((word - addressToWord (wordToAddress word)).val + (addressToWord value).val) %
        Verity.Core.Uint256.modulus by rfl]
  rw [Nat.mod_mod_of_dvd _ hdiv, hsub, hvalue]
  have hdecomp : word.val % Verity.Core.Address.modulus +
      Verity.Core.Address.modulus * (word.val / Verity.Core.Address.modulus) = word.val := by
    simpa [Nat.mul_comm] using (Nat.mod_add_div word.val Verity.Core.Address.modulus)
  have hsub' : word.val - word.val % Verity.Core.Address.modulus =
      Verity.Core.Address.modulus * (word.val / Verity.Core.Address.modulus) := by
    omega
  rw [hsub']
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt value.isLt

@[simp] def boolToWord (b : Bool) : Uint256 :=
  if b then 1 else 0

@[simp] def uint16ToWord (value : Uint16) : Uint256 :=
  value.toUint256

@[simp] def wordToUint16 (value : Uint256) : Uint16 :=
  Verity.Core.Uint16.ofUint256 value

@[simp] def bytes32ToWord (value : Bytes32) : Uint256 :=
  value

@[simp] def wordToBytes32 (value : Uint256) : Bytes32 :=
  value

@[simp] def isZeroAddress (a : Address) : Bool :=
  a == zeroAddress

-- Storage key-value abstraction
structure StorageSlot (α : Type) where
  slot : Nat
  deriving Repr, DecidableEq

instance {α : Type} : Coe Nat (StorageSlot α) where
  coe slot := ⟨slot⟩

-- Event type for ERC20/ERC721 compliance (#153)
structure Event where
  name : String
  args : List Uint256           -- Unindexed data arguments
  indexedArgs : List Uint256    -- Indexed topic arguments
  deriving Repr

-- External-call journal: core-level observables for calls that cross the
-- contract boundary. Mirrors the denotational call model
-- (`Verity.Core.Model.DenoteExternalCalls`) without importing it, the same
-- way `Event` mirrors log emission (#153).

/-- The EVM external-call opcode family, as recorded in the journal. -/
inductive ExternalCallKind where
  | call
  | staticcall
  | delegatecall
  deriving DecidableEq, Repr

/-- The control component of an external call's outcome. `failure` is a zero
success bit without a revert payload; `revert` carries its payload through
`returndata`. -/
inductive ExternalCallControl where
  | success
  | failure
  | revert
  deriving DecidableEq, Repr

/-- One entry of the external-call journal: everything a caller can observe
at a call boundary — who was called, how, with what, and what came back. -/
structure ExternalCall where
  siteId : Nat
  kind : ExternalCallKind
  target : Nat
  value : Nat := 0
  calldata : List Nat := []
  control : ExternalCallControl
  returndata : List Nat := []
  /-- Linked-external name for entries journaled by the EDSL executable
  plane, where callees are keyed by name rather than address (the address
  is bound at link time). Address-keyed model-plane entries
  (`DenoteExternalCalls.journalEntry`) leave it empty. -/
  name : String := ""
  deriving DecidableEq, Repr

/-! Canonical, injective names for every word-valued storage location.

The source model deliberately keeps these names separate from compiler-level
keccak slot derivation.  Thus the lens laws below use constructor injectivity,
rather than assuming that a hash is injective. -/
inductive StorageKey where
  | slot (slot : Nat)
  | contractSlot (contract slot : Nat)
  | transient (slot : Nat)
  | addr (slot : Nat)
  | map (slot : Nat) (key : Address)
  | mapUint (slot : Nat) (key : Uint256)
  | map2 (slot : Nat) (key1 key2 : Address)
  /-- Hashed mapping-chain word (nested mappings, word-offset mapping values,
      struct mappings): word `offset` of the value stored under the key path
      `keys` of the mapping rooted at base slot `slot`. Key words are the ABI
      words of the keys (`Address.toNat`, `Uint256.val`), outermost first.
      Separation between entries is constructor injectivity on
      `(slot, keys, offset)`; the Solidity keccak slot
      `(fold keccak256(key ‖ acc) + offset) mod 2^256` is only an
      interpretation (`Compiler.Proofs.mappingChainSlotLocation`,
      `Compiler.Proofs.Storage.HashedMappingLayout`). -/
  | mapChain (slot : Nat) (keys : List Nat) (offset : Nat)
  /-- Transient (EIP-1153) hashed mapping-chain word: the value stored under
      `keys` of the transient mapping rooted at `slot`. -/
  | transientMapChain (slot : Nat) (keys : List Nat)
  /-- Parked copy of a non-slot channel key (`addr` / `transient` / `map` /
      `mapUint` / `map2` / `mapChain` / `transientMapChain`) belonging to
      contract `contract`. Hops
      (`ContractState.switchSlotWorld`) park the caller's plain non-slot world
      here and load the callee's, exactly as `contractSlot` does for `.slot`. -/
  | scoped (contract : Nat) (key : StorageKey)
  deriving DecidableEq, Repr

namespace StorageKey

/-- Plain (unparked) non-slot channel keys: the keys that hops namespace via
    `scoped`. `slot` is namespaced via `contractSlot` instead. -/
def isPlainNonSlot : StorageKey → Bool
  | .addr _ | .transient _ | .map _ _ | .mapUint _ _ | .map2 _ _ _
  | .mapChain _ _ _ | .transientMapChain _ _ => true
  | .slot _ | .contractSlot _ _ | .scoped _ _ => false

@[simp] theorem slot_ne_mapChain (n m : Nat) (ks : List Nat) (o : Nat) :
    slot n ≠ mapChain m ks o := by intro h; cases h
@[simp] theorem mapChain_ne_slot (m : Nat) (ks : List Nat) (o n : Nat) :
    mapChain m ks o ≠ slot n := by intro h; cases h
@[simp] theorem transient_ne_transientMapChain (n m : Nat) (ks : List Nat) :
    transient n ≠ transientMapChain m ks := by intro h; cases h
@[simp] theorem transientMapChain_ne_transient (m : Nat) (ks : List Nat) (n : Nat) :
    transientMapChain m ks ≠ transient n := by intro h; cases h
@[simp] theorem mapChain_ne_transientMapChain (m : Nat) (ks : List Nat) (o n : Nat)
    (ks' : List Nat) : mapChain m ks o ≠ transientMapChain n ks' := by intro h; cases h
@[simp] theorem transientMapChain_ne_mapChain (n : Nat) (ks' : List Nat) (m : Nat)
    (ks : List Nat) (o : Nat) : transientMapChain n ks' ≠ mapChain m ks o := by
  intro h; cases h

@[simp] theorem slot_ne_scoped (n c : Nat) (k : StorageKey) : slot n ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_slot (c : Nat) (k : StorageKey) (n : Nat) : StorageKey.scoped c k ≠ slot n := by intro h; cases h
@[simp] theorem contractSlot_ne_scoped (c n d : Nat) (k : StorageKey) :
    contractSlot c n ≠ StorageKey.scoped d k := by intro h; cases h
@[simp] theorem scoped_ne_contractSlot (d : Nat) (k : StorageKey) (c n : Nat) :
    StorageKey.scoped d k ≠ contractSlot c n := by intro h; cases h
@[simp] theorem transient_ne_scoped (n c : Nat) (k : StorageKey) : transient n ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_transient (c : Nat) (k : StorageKey) (n : Nat) : StorageKey.scoped c k ≠ transient n := by intro h; cases h
@[simp] theorem addr_ne_scoped (n c : Nat) (k : StorageKey) : addr n ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_addr (c : Nat) (k : StorageKey) (n : Nat) : StorageKey.scoped c k ≠ addr n := by intro h; cases h
@[simp] theorem map_ne_scoped (n : Nat) (a : Address) (c : Nat) (k : StorageKey) :
    map n a ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_map (c : Nat) (k : StorageKey) (n : Nat) (a : Address) :
    StorageKey.scoped c k ≠ map n a := by intro h; cases h
@[simp] theorem mapUint_ne_scoped (n : Nat) (a : Uint256) (c : Nat) (k : StorageKey) :
    mapUint n a ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_mapUint (c : Nat) (k : StorageKey) (n : Nat) (a : Uint256) :
    StorageKey.scoped c k ≠ mapUint n a := by intro h; cases h
@[simp] theorem map2_ne_scoped (n : Nat) (a b : Address) (c : Nat) (k : StorageKey) :
    map2 n a b ≠ StorageKey.scoped c k := by intro h; cases h
@[simp] theorem scoped_ne_map2 (c : Nat) (k : StorageKey) (n : Nat) (a b : Address) :
    StorageKey.scoped c k ≠ map2 n a b := by intro h; cases h

@[simp] theorem slot_ne_addr (n m : Nat) : slot n ≠ addr m := by intro h; cases h
@[simp] theorem addr_ne_slot (n m : Nat) : addr n ≠ slot m := by intro h; cases h
@[simp] theorem slot_ne_map (n m : Nat) (k : Address) : slot n ≠ map m k := by intro h; cases h
@[simp] theorem map_ne_slot (n : Nat) (k : Address) (m : Nat) : map n k ≠ slot m := by intro h; cases h
@[simp] theorem slot_ne_map2 (n m : Nat) (k1 k2 : Address) : slot n ≠ map2 m k1 k2 := by intro h; cases h
@[simp] theorem map2_ne_slot (n : Nat) (k1 k2 : Address) (m : Nat) : map2 n k1 k2 ≠ slot m := by intro h; cases h
@[simp] theorem slot_ne_mapUint (n m : Nat) (k : Uint256) : slot n ≠ mapUint m k := by intro h; cases h
@[simp] theorem mapUint_ne_slot (n : Nat) (k : Uint256) (m : Nat) : mapUint n k ≠ slot m := by intro h; cases h
@[simp] theorem slot_ne_transient (n m : Nat) : slot n ≠ transient m := by intro h; cases h
@[simp] theorem transient_ne_slot (n m : Nat) : transient n ≠ slot m := by intro h; cases h
@[simp] theorem slot_ne_contractSlot (n c m : Nat) : slot n ≠ contractSlot c m := by intro h; cases h
@[simp] theorem contractSlot_ne_slot (c n m : Nat) : contractSlot c n ≠ slot m := by intro h; cases h
@[simp] theorem addr_ne_map (n m : Nat) (k : Address) : addr n ≠ map m k := by intro h; cases h
@[simp] theorem map_ne_addr (n : Nat) (k : Address) (m : Nat) : map n k ≠ addr m := by intro h; cases h
@[simp] theorem addr_ne_map2 (n m : Nat) (k1 k2 : Address) : addr n ≠ map2 m k1 k2 := by intro h; cases h
@[simp] theorem map2_ne_addr (n : Nat) (k1 k2 : Address) (m : Nat) : map2 n k1 k2 ≠ addr m := by intro h; cases h
@[simp] theorem addr_ne_mapUint (n m : Nat) (k : Uint256) : addr n ≠ mapUint m k := by intro h; cases h
@[simp] theorem mapUint_ne_addr (n : Nat) (k : Uint256) (m : Nat) : mapUint n k ≠ addr m := by intro h; cases h
@[simp] theorem addr_ne_transient (n m : Nat) : addr n ≠ transient m := by intro h; cases h
@[simp] theorem transient_ne_addr (n m : Nat) : transient n ≠ addr m := by intro h; cases h
@[simp] theorem addr_ne_contractSlot (n c m : Nat) : addr n ≠ contractSlot c m := by intro h; cases h
@[simp] theorem contractSlot_ne_addr (c n m : Nat) : contractSlot c n ≠ addr m := by intro h; cases h
@[simp] theorem map_ne_map2 (n : Nat) (k : Address) (m : Nat) (k1 k2 : Address) :
    map n k ≠ map2 m k1 k2 := by intro h; cases h
@[simp] theorem map2_ne_map (n : Nat) (k1 k2 : Address) (m : Nat) (k : Address) :
    map2 n k1 k2 ≠ map m k := by intro h; cases h
@[simp] theorem map_ne_transient (n : Nat) (k : Address) (m : Nat) : map n k ≠ transient m := by intro h; cases h
@[simp] theorem transient_ne_map (n : Nat) (m : Nat) (k : Address) : transient n ≠ map m k := by intro h; cases h
@[simp] theorem map2_ne_transient (n : Nat) (k1 k2 : Address) (m : Nat) :
    map2 n k1 k2 ≠ transient m := by intro h; cases h
@[simp] theorem transient_ne_map2 (n : Nat) (m : Nat) (k1 k2 : Address) :
    transient n ≠ map2 m k1 k2 := by intro h; cases h

end StorageKey

-- State monad for contract execution
structure ContractState where
  /-- The sole word-valued storage backing map. `StorageKey` retains the
      source-level channel/layout distinction injectively. -/
  storageWords : StorageKey → Uint256
  storageArray : Nat → List Uint256  -- Dynamic-array storage grouped by base slot (#1571)
  sender : Address
  thisAddress : Address
  -- `tx.origin` — the externally owned account that initiated the
  -- top-level transaction.  Equal to `sender` when the contract is
  -- called directly from an EOA; differs when a contract intermediary
  -- forwards the call.  Defaults to `0` for backwards compatibility
  -- with state literals that pre-date this field.
  txOrigin : Address := 0
  msgValue : Uint256
  selfBalance : Uint256 := 0
  blockTimestamp : Uint256
  blockNumber : Uint256 := 0
  chainId : Uint256 := 0
  blobBaseFee : Uint256 := 0
  baseFee : Uint256 := 0
  gasPrice : Uint256 := 0
  calldataSize : Uint256 := 0
  calldata : List Nat := []                 -- Immutable calldata words used by ABI expression semantics
  /-- 4-byte function selector for live `calldataload 0` in registry mode.
      Compiled dispatch packs it in the high 4 bytes of the first word. -/
  selector : Nat := 0
  /-- Word view of EVM memory: `memory o` is the 32 bytes at byte offset `o`
      (zero-initialized). EDSL memory writes (`Contracts.mstore`, copies, call
      output) update `byteMemory` and recompute this view, so it is exact at any
      offset; a state that sets `memory` directly is not `PhysicalMemory.Coherent`. -/
  memory : Nat → Uint256 := fun _ => 0
  /-- Byte-addressed EVM memory, the carrier EDSL memory writes update
      (`installPhysicalMemory`). `memory` agrees with it in every `Coherent` state. -/
  byteMemory : Compiler.CompilationModel.DenoteMemory.Memory :=
    Compiler.CompilationModel.DenoteMemory.Memory.empty
  knownAddresses : Nat → FiniteAddressSet  -- Tracked addresses per storage slot (for sum properties)
  events : List Event := []  -- Emitted events, append-only log (#153)
  /-- Observed external calls, append-only journal. Journaled call
      denotations (`DenoteExternalCalls.denoteCallJournaled`) append here and
      preserve the journal across caller-side rollback of a failed or
      reverted call: the world is restored *except* this field, otherwise
      reverted calls would be unobservable. A full monadic revert through
      `Contract.run` still restores the pre-call snapshot including the
      journal, which is why the source primitive `externalCall` reports the
      callee's outcome in-band (`ExternalCallResult.control`) instead of
      raising a monadic revert. -/
  calls : List ExternalCall := []
  codeSize : Nat → Uint256 := fun _ => 0
  /-- Concrete code, nonce, balance and storage for deployment-world modeling.
      Existing source storage remains in storageWords; deployment admission
      additionally requires the account/slot representation bridge. -/
  accountWorld : Verity.Core.AccountWorld := Verity.Core.AccountWorld.empty
  /-- EIP-211 returndata buffer, as 32-byte words. Empty at frame entry and
      overwritten by each call-family instruction with the callee's return
      data; `returndatasize()` is `32 * returndata.length` unless
      `rawReturndata` holds the exact bytes. -/
  returndata : List Nat := []
  /-- The exact EIP-211 buffer when the word view cannot hold it, e.g. a caught
      failed call's revert bytes (a custom error is 4 + 32n bytes). `none`
      means `returndata` is exact. Every returndata reader consults it first. -/
  rawReturndata : Option (List UInt8) := none
  /-- The exact bytes this frame ended with when a statement returned a raw payload
      (`Contracts.returnReturndata`: the last call's returndata, any length) instead of an
      ABI return value. `none` means no such statement ran. -/
  rawReturn : Option (List UInt8) := none
  /-- The hash of the block with a given number, an input from the chain like `blockTimestamp`.
      `BLOCKHASH` reads it through its 256-block window (`DenoteBlockHash.blockHashWord?`), which
      does not consult this field outside the window. `none` (the default) means the hash was not
      supplied: a read of it is refused, never answered with `0`. Nothing says that a supplied
      hash is nonzero, unpredictable or different from another block's. -/
  blockHashes : Nat → Option Uint256 := fun _ => none

namespace ContractState

/-- Commit one account while synchronizing the existing code-size and caller
balance views. Raw address aliases are normalized exactly as EVM addresses. -/
@[expose] def writeAccount (state : ContractState) (address : Address)
    (account : Verity.Core.AccountState) : ContractState :=
  { state with
    accountWorld := Verity.Core.AccountWorld.write state.accountWorld address account
    codeSize := fun raw => if Verity.Core.Address.ofNat raw = address then Verity.Core.Uint256.ofNat account.code.length
                          else state.codeSize raw
    selfBalance := if address = state.thisAddress then account.balance else state.selfBalance }

@[simp] theorem writeAccount_at (state : ContractState) (address : Address)
    (account : Verity.Core.AccountState) :
    (state.writeAccount address account).accountWorld address = account := by
  simp [writeAccount]

theorem writeAccount_other (state : ContractState) (address query : Address)
    (account : Verity.Core.AccountState) (different : query ≠ address) :
    (state.writeAccount address account).accountWorld query = state.accountWorld query := by
  simp [writeAccount, Verity.Core.AccountWorld.write_other, different]

@[simp] theorem writeAccount_storageWords (state : ContractState) (address : Address)
    (account : Verity.Core.AccountState) :
    (state.writeAccount address account).storageWords = state.storageWords := rfl

@[simp] theorem writeAccount_events (state : ContractState) (address : Address)
    (account : Verity.Core.AccountState) :
    (state.writeAccount address account).events = state.events := rfl

theorem writeAccount_codeSize (state : ContractState) (address : Address)
    (account : Verity.Core.AccountState) (raw : Nat) (same : Verity.Core.Address.ofNat raw = address) :
    (state.writeAccount address account).codeSize raw = Verity.Core.Uint256.ofNat account.code.length := by
  simp [writeAccount, same]

theorem writeAccount_selfBalance (state : ContractState) (account : Verity.Core.AccountState) :
    (state.writeAccount state.thisAddress account).selfBalance = account.balance := by
  simp [writeAccount]

/-!
## Canonical storage lens API (P5-A)

The one sanctioned read/write surface over `ContractState`'s storage
channels. Interpreters, denotations and proofs should use these lenses
instead of raw field access/record updates, so the planned word-addressed
storage representation flip (one `Nat → Uint256` map with Solidity-layout
slot derivation) is a swap of lens implementations under stable names and
the `storage_simps` simp set — not another ~1400-site rewrite.
-/

@[expose] def storage (s : ContractState) : Nat → Uint256 :=
  fun slot => s.storageWords (.slot slot)

theorem storageWords_slot (s : ContractState) (n : Nat) :
    s.storageWords (.slot n) = s.storage n := rfl

/-- Compatibility view for explicitly identified contract worlds. Contract
    `0` remains the unqualified storage world. -/
def contractStorage (s : ContractState) : Nat → Nat → Uint256 :=
  fun contract slot => if contract == 0 then s.storage slot else s.storageWords (.contractSlot contract slot)

@[expose] def transientStorage (s : ContractState) : Nat → Uint256 :=
  fun slot => s.storageWords (.transient slot)

@[expose] def storageAddr (s : ContractState) : Nat → Address :=
  fun slot => wordToAddress (s.storageWords (.addr slot))

@[expose] def storageMap (s : ContractState) : Nat → Address → Uint256 :=
  fun slot key => s.storageWords (.map slot key)

@[expose] def storageMapUint (s : ContractState) : Nat → Uint256 → Uint256 :=
  fun slot key => s.storageWords (.mapUint slot key)

@[expose] def storageMap2 (s : ContractState) : Nat → Address → Address → Uint256 :=
  fun slot key1 key2 => s.storageWords (.map2 slot key1 key2)

/-! Partial-application unfold lemmas for the storage views. Unlike the
`storage.eq_1`-style equation lemmas, these rewrite partially applied views
(`s.storageMap`), which `simp [ContractState.storageMap]` cannot. Passed
explicitly at contract proof sites; deliberately not default `@[simp]`. -/
theorem storage_unfold (s : ContractState) :
    s.storage = fun n => s.storageWords (.slot n) := rfl
theorem storageAddr_unfold (s : ContractState) :
    s.storageAddr = fun n => wordToAddress (s.storageWords (.addr n)) := rfl
theorem storageMap_unfold (s : ContractState) :
    s.storageMap = fun n key => s.storageWords (.map n key) := rfl
theorem storageMapUint_unfold (s : ContractState) :
    s.storageMapUint = fun n key => s.storageWords (.mapUint n key) := rfl
theorem storageMap2_unfold (s : ContractState) :
    s.storageMap2 = fun n key1 key2 => s.storageWords (.map2 n key1 key2) := rfl
theorem transientStorage_unfold (s : ContractState) :
    s.transientStorage = fun n => s.storageWords (.transient n) := rfl

@[expose] def readSlot (s : ContractState) (slot : Nat) : Uint256 := s.storage slot

@[expose] def writeSlot (s : ContractState) (slot : Nat) (value : Uint256) : ContractState :=
  { s with storageWords := fun key => if key == .slot slot then value else s.storageWords key }

/-- Physical persistent self-slot write. Unlike the legacy source-channel
lens, this also synchronizes the concrete self account's finite storage.
Code-size and balance views are preserved even if metadata is not coherent. -/
@[expose] def writePhysicalSlot (s : ContractState) (slot : Nat) (value : Uint256) : ContractState :=
  { s with
    storageWords := fun key => if key == .slot slot then value else s.storageWords key
    accountWorld := Verity.Core.AccountWorld.write s.accountWorld s.thisAddress
      ((s.accountWorld s.thisAddress).writeStorage slot value) }

/-- Read a word from a contract-separated storage world. Contract id `0`
    deliberately denotes the legacy, unqualified `storage` world. -/
def readContractSlot (s : ContractState) (contract : Nat) (slot : Nat) : Uint256 :=
  if contract == 0 then s.readSlot slot else s.contractStorage contract slot

/-- Write a word in a contract-separated storage world. Contract id `0`
    deliberately updates the legacy, unqualified `storage` world. -/
def writeContractSlot (s : ContractState) (contract : Nat) (slot : Nat)
    (value : Uint256) : ContractState :=
  if contract == 0 then s.writeSlot slot value
  else
    { s with storageWords := fun key =>
        if key == .contractSlot contract slot then value else s.storageWords key }

/-- Replace the whole word map. Canonical bulk surface for hop namespacing
    (`switchSlotWorld`) and the denotational channel rebuilds. -/
@[expose] def withStorageWords (s : ContractState) (f : StorageKey → Uint256) : ContractState :=
  { s with storageWords := f }

@[simp] theorem storageWords_withStorageWords (s : ContractState) (f : StorageKey → Uint256) :
    (s.withStorageWords f).storageWords = f := rfl

/-- Park the current plain storage world under `parkId` and load `loadId`'s
    parked world into the plain keys. Every word-valued channel is namespaced:
    `.slot n` is parked under `.contractSlot id n`, and every plain non-slot
    key `k` (`addr` / `transient` / `map` / `mapUint` / `map2` / `mapChain` /
    `transientMapChain`) under
    `.scoped id k`. Parked worlds of contracts other than `parkId` are left
    unchanged. `storageArray` (a separate field) is NOT namespaced and stays
    global across hops. Swapping the ids restores the plain world. -/
@[expose] def switchSlotWorld (s : ContractState) (parkId loadId : Nat) : ContractState :=
  s.withStorageWords fun key =>
    match key with
    | .slot n => s.storageWords (.contractSlot loadId n)
    | .contractSlot id n =>
        if id == parkId then s.storageWords (.slot n) else s.storageWords key
    | .scoped id k =>
        if id == parkId && k.isPlainNonSlot then s.storageWords k
        else s.storageWords (.scoped id k)
    | k => s.storageWords (.scoped loadId k)

/-- CALL-shaped hop entry: callee sees `sender := caller`, `thisAddress := callee`,
    `msgValue := 0`, empty returndata, and its own namespaced storage world
    (`.contractSlot callee` scalar slots, `.scoped callee` non-slot channels);
    the caller's world is parked under `caller`. -/
@[expose] def enterHop (s : ContractState) (caller callee : Address) : ContractState :=
  { s.switchSlotWorld caller.toNat callee.toNat with
    sender := caller
    thisAddress := callee
    msgValue := 0
    returndata := []
    rawReturndata := none }

/-- The caller's frame after a call it caught: the EIP-211 buffer holds the
    callee's revert bytes exactly, as `returndatacopy` would see them. -/
def withCaughtRevert (s : ContractState) (payload : Verity.Core.RevertPayload) :
    ContractState :=
  { s with returndata := [], rawReturndata := some payload.encode }

/-- Pop a successful hop: the callee's plain world is parked back under
    `callee` (`.contractSlot` / `.scoped`), the caller's world is restored, and
    caller context fields return. -/
@[expose] def exitHop (snap s' : ContractState) (caller callee : Address) : ContractState :=
  { s'.switchSlotWorld callee.toNat caller.toNat with
    sender := snap.sender
    thisAddress := snap.thisAddress
    msgValue := snap.msgValue }

theorem switchSlotWorld_readSlot (s : ContractState) (parkId loadId slot : Nat) :
    (s.switchSlotWorld parkId loadId).readSlot slot =
      s.storageWords (.contractSlot loadId slot) :=
  rfl

theorem enterHop_sender (s : ContractState) (caller callee : Address) :
    (s.enterHop caller callee).sender = caller :=
  rfl

theorem enterHop_this (s : ContractState) (caller callee : Address) :
    (s.enterHop caller callee).thisAddress = callee :=
  rfl

theorem enterHop_msgValue (s : ContractState) (caller callee : Address) :
    (s.enterHop caller callee).msgValue = 0 :=
  rfl

theorem enterHop_readSlot (s : ContractState) (caller callee : Address) (slot : Nat) :
    (s.enterHop caller callee).readSlot slot =
      s.storageWords (.contractSlot callee.toNat slot) :=
  rfl

theorem writeContractSlot_thisAddress (s : ContractState) (c n : Nat) (v : Uint256) :
    (s.writeContractSlot c n v).thisAddress = s.thisAddress := by
  unfold writeContractSlot writeSlot
  split <;> rfl

/-- Non-zero contract ids write the namespaced `contractSlot` channel. -/
theorem writeContractSlot_contract (s : ContractState) (c n : Nat) (v : Uint256)
    (h : c ≠ 0) :
    (s.writeContractSlot c n v).storageWords (.contractSlot c n) = v := by
  unfold writeContractSlot writeSlot
  split
  · rename_i h0
    have : c = 0 := by
      simp at h0
      exact h0
    exact (h this).elim
  · simp

@[expose] def readAddrSlot (s : ContractState) (slot : Nat) : Address :=
  s.storageAddr slot

@[expose] def writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) : ContractState :=
  { s with storageWords := fun key =>
      if key == .addr slot then writeAddressWord (s.storageWords key) value else s.storageWords key }

@[expose] def readTransient (s : ContractState) (slot : Nat) : Uint256 :=
  s.transientStorage slot

def writeTransient (s : ContractState) (slot : Nat) (value : Uint256) : ContractState :=
  { s with storageWords := fun key => if key == .transient slot then value else s.storageWords key }

@[expose] def readUint (s : ContractState) (slot : StorageSlot Uint256) : Uint256 :=
  s.storage slot.slot

@[expose] def readAddr (s : ContractState) (slot : StorageSlot Address) : Address :=
  s.storageAddr slot.slot

@[expose] def readMap (s : ContractState) (slot : StorageSlot (Address → Uint256)) (k : Address) : Uint256 :=
  s.storageMap slot.slot k

@[expose] def writeMap (s : ContractState) (slot : Nat) (key : Address) (value : Uint256) : ContractState :=
  { s with storageWords := fun storageKey =>
      if storageKey == .map slot key then value else s.storageWords storageKey }

/-- Word-slot writes leave the address and mapping compatibility views intact. -/
@[simp] theorem storageAddr_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).storageAddr = s.storageAddr := by
  funext addrSlot
  simp [storageAddr, writeSlot]

@[simp] theorem storageMap_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).storageMap = s.storageMap := by
  funext mapSlot mapKey
  simp [storageMap, writeSlot]

@[simp] theorem storageMapUint_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).storageMapUint = s.storageMapUint := by
  funext mapSlot mapKey
  simp [storageMapUint, writeSlot]

@[simp] theorem storageMap2_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).storageMap2 = s.storageMap2 := by
  funext mapSlot mapKey1 mapKey2
  simp [storageMap2, writeSlot]

@[simp] theorem sender_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).thisAddress = s.thisAddress := rfl
@[simp] theorem txOrigin_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).txOrigin = s.txOrigin := rfl
@[simp] theorem msgValue_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).msgValue = s.msgValue := rfl
@[simp] theorem selfBalance_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).selfBalance = s.selfBalance := rfl
@[simp] theorem blockTimestamp_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).blockNumber = s.blockNumber := rfl
@[simp] theorem chainId_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).chainId = s.chainId := rfl
@[simp] theorem blobBaseFee_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).blobBaseFee = s.blobBaseFee := rfl
@[simp] theorem baseFee_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).baseFee = s.baseFee := rfl
@[simp] theorem gasPrice_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).gasPrice = s.gasPrice := rfl
@[simp] theorem calldataSize_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).calldataSize = s.calldataSize := rfl
@[simp] theorem calldata_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).calldata = s.calldata := rfl
@[simp] theorem memory_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).memory = s.memory := rfl
@[simp] theorem knownAddresses_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).knownAddresses = s.knownAddresses := rfl
@[simp] theorem events_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).events = s.events := rfl
@[simp] theorem calls_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).calls = s.calls := rfl
@[simp] theorem codeSize_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).codeSize = s.codeSize := rfl

@[simp] theorem accountWorld_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).accountWorld = s.accountWorld := rfl
@[simp] theorem returndata_writeSlot (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).returndata = s.returndata := rfl

@[simp] theorem storageWords_writeSlot (s : ContractState) (slot : Nat) (value : Uint256)
    (key : StorageKey) :
    (s.writeSlot slot value).storageWords key =
      if key == .slot slot then value else s.storageWords key := rfl

/-- Compatibility views reduce through a `storageWords` record update. Contract
    proofs that unfold `writeSlot`/`writeAddrSlot`/`writeMap` land on this form. -/
@[simp] theorem storage_set_storageWords (s : ContractState) (f : StorageKey → Uint256)
    (n : Nat) :
    { s with storageWords := f }.storage n = f (.slot n) := rfl

@[simp] theorem storage_set_storageWords_fun (s : ContractState) (f : StorageKey → Uint256) :
    { s with storageWords := f }.storage = fun n => f (.slot n) := rfl

@[simp] theorem storageAddr_set_storageWords (s : ContractState) (f : StorageKey → Uint256)
    (n : Nat) :
    { s with storageWords := f }.storageAddr n = wordToAddress (f (.addr n)) := rfl

@[simp] theorem storageAddr_set_storageWords_fun (s : ContractState)
    (f : StorageKey → Uint256) :
    { s with storageWords := f }.storageAddr = fun n => wordToAddress (f (.addr n)) := rfl

@[simp] theorem storageMap_set_storageWords (s : ContractState) (f : StorageKey → Uint256)
    (n : Nat) (key : Address) :
    { s with storageWords := f }.storageMap n key = f (.map n key) := rfl

@[simp] theorem storageMap_set_storageWords_fun (s : ContractState)
    (f : StorageKey → Uint256) :
    { s with storageWords := f }.storageMap = fun n key => f (.map n key) := rfl

@[simp] theorem storageMapUint_set_storageWords (s : ContractState)
    (f : StorageKey → Uint256) (n : Nat) (key : Uint256) :
    { s with storageWords := f }.storageMapUint n key = f (.mapUint n key) := rfl

@[simp] theorem storageMapUint_set_storageWords_fun (s : ContractState)
    (f : StorageKey → Uint256) :
    { s with storageWords := f }.storageMapUint = fun n key => f (.mapUint n key) := rfl

@[simp] theorem storageMap2_set_storageWords (s : ContractState)
    (f : StorageKey → Uint256) (n : Nat) (key1 key2 : Address) :
    { s with storageWords := f }.storageMap2 n key1 key2 = f (.map2 n key1 key2) := rfl

@[simp] theorem storageMap2_set_storageWords_fun (s : ContractState)
    (f : StorageKey → Uint256) :
    { s with storageWords := f }.storageMap2 = fun n key1 key2 => f (.map2 n key1 key2) := rfl

@[simp] theorem transientStorage_set_storageWords (s : ContractState)
    (f : StorageKey → Uint256) (n : Nat) :
    { s with storageWords := f }.transientStorage n = f (.transient n) := rfl

@[simp] theorem transientStorage_set_storageWords_fun (s : ContractState)
    (f : StorageKey → Uint256) :
    { s with storageWords := f }.transientStorage = fun n => f (.transient n) := rfl

@[simp] theorem storage_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) :
    { s with storageWords := f, events := e }.storage n = f (.slot n) := rfl

@[simp] theorem storage_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.storage = fun n => f (.slot n) := rfl

@[simp] theorem storageAddr_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) :
    { s with storageWords := f, events := e }.storageAddr n = wordToAddress (f (.addr n)) := rfl

@[simp] theorem storageAddr_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.storageAddr = fun n => wordToAddress (f (.addr n)) := rfl

@[simp] theorem storageMap_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) (key : Address) :
    { s with storageWords := f, events := e }.storageMap n key = f (.map n key) := rfl

@[simp] theorem storageMap_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.storageMap = fun n key => f (.map n key) := rfl

@[simp] theorem storageMapUint_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) (key : Uint256) :
    { s with storageWords := f, events := e }.storageMapUint n key = f (.mapUint n key) := rfl

@[simp] theorem storageMapUint_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.storageMapUint = fun n key => f (.mapUint n key) := rfl

@[simp] theorem storageMap2_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) (key1 key2 : Address) :
    { s with storageWords := f, events := e }.storageMap2 n key1 key2 = f (.map2 n key1 key2) := rfl

@[simp] theorem storageMap2_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.storageMap2 = fun n key1 key2 => f (.map2 n key1 key2) := rfl

@[simp] theorem transientStorage_set_storageWords_events (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) (n : Nat) :
    { s with storageWords := f, events := e }.transientStorage n = f (.transient n) := rfl

@[simp] theorem transientStorage_set_storageWords_events_fun (s : ContractState)
    (f : StorageKey → Uint256) (e : List Event) :
    { s with storageWords := f, events := e }.transientStorage = fun n => f (.transient n) := rfl

@[simp] theorem storage_set_events (s : ContractState) (e : List Event) (n : Nat) :
    { s with events := e }.storage n = s.storage n := rfl

@[simp] theorem storage_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.storage = s.storage := rfl

@[simp] theorem storageAddr_set_events (s : ContractState) (e : List Event) (n : Nat) :
    { s with events := e }.storageAddr n = s.storageAddr n := rfl

@[simp] theorem storageAddr_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.storageAddr = s.storageAddr := rfl

@[simp] theorem storageMap_set_events (s : ContractState) (e : List Event) (n : Nat) (key : Address) :
    { s with events := e }.storageMap n key = s.storageMap n key := rfl

@[simp] theorem storageMap_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.storageMap = s.storageMap := rfl

@[simp] theorem storageMapUint_set_events (s : ContractState) (e : List Event) (n : Nat) (key : Uint256) :
    { s with events := e }.storageMapUint n key = s.storageMapUint n key := rfl

@[simp] theorem storageMapUint_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.storageMapUint = s.storageMapUint := rfl

@[simp] theorem storageMap2_set_events (s : ContractState) (e : List Event) (n : Nat) (key1 key2 : Address) :
    { s with events := e }.storageMap2 n key1 key2 = s.storageMap2 n key1 key2 := rfl

@[simp] theorem storageMap2_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.storageMap2 = s.storageMap2 := rfl

@[simp] theorem transientStorage_set_events (s : ContractState) (e : List Event) (n : Nat) :
    { s with events := e }.transientStorage n = s.transientStorage n := rfl

@[simp] theorem transientStorage_set_events_fun (s : ContractState) (e : List Event) :
    { s with events := e }.transientStorage = s.transientStorage := rfl

@[simp] theorem ofNat_writeAddressWord (word : Uint256) (value : Address) :
    Verity.Core.Address.ofNat (writeAddressWord word value).val = value :=
  wordToAddress_writeAddressWord word value

/-- Address-slot writes leave word-slot and mapping compatibility views intact. -/
@[simp] theorem storage_writeSlot_same (s : ContractState) (slot : Nat) (value : Uint256) :
    (s.writeSlot slot value).storage slot = value := by
  simp [storage, writeSlot]

@[simp] theorem storage_writeSlot_other (s : ContractState) {slot slot' : Nat}
    (h : slot' ≠ slot) (value : Uint256) :
    (s.writeSlot slot value).storage slot' = s.storage slot' := by
  simp [storage, writeSlot, h]

@[simp] theorem transientStorage_writeTransient_same (s : ContractState) (slot : Nat)
    (value : Uint256) :
    (s.writeTransient slot value).transientStorage slot = value := by
  simp [transientStorage, writeTransient]

@[simp] theorem transientStorage_writeTransient_other (s : ContractState)
    {slot slot' : Nat} (h : slot' ≠ slot) (value : Uint256) :
    (s.writeTransient slot value).transientStorage slot' = s.transientStorage slot' := by
  simp [transientStorage, writeTransient, h]

@[simp] theorem storage_writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) :
    (s.writeAddrSlot slot value).storage = s.storage := by
  funext wordSlot
  simp [storage, writeAddrSlot]

@[simp] theorem storageMap_writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) :
    (s.writeAddrSlot slot value).storageMap = s.storageMap := by
  funext mapSlot mapKey
  simp [storageMap, writeAddrSlot]

@[simp] theorem storageMapUint_writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) :
    (s.writeAddrSlot slot value).storageMapUint = s.storageMapUint := by
  funext mapSlot mapKey
  simp [storageMapUint, writeAddrSlot]

@[simp] theorem storageMap2_writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) :
    (s.writeAddrSlot slot value).storageMap2 = s.storageMap2 := by
  funext mapSlot mapKey1 mapKey2
  simp [storageMap2, writeAddrSlot]

/-- Same-slot address view after a write. High bits of the backing word
    are not part of the address payload. -/
@[simp] theorem storageAddr_writeAddrSlot_same (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).storageAddr slot = value := by
  simp [storageAddr, writeAddrSlot]

@[simp] theorem storageAddr_writeAddrSlot_other (s : ContractState)
    {slot slot' : Nat} (h : slot' ≠ slot) (value : Address) :
    (s.writeAddrSlot slot value).storageAddr slot' = s.storageAddr slot' := by
  simp [storageAddr, writeAddrSlot, h]

@[simp] theorem sender_writeAddrSlot (s : ContractState) (slot : Nat) (value : Address) :
    (s.writeAddrSlot slot value).sender = s.sender := rfl

@[simp] theorem thisAddress_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).thisAddress = s.thisAddress := rfl

@[simp] theorem storageArray_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).storageArray = s.storageArray := rfl

@[simp] theorem msgValue_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).msgValue = s.msgValue := rfl

@[simp] theorem selfBalance_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).selfBalance = s.selfBalance := rfl

@[simp] theorem blockTimestamp_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).blockTimestamp = s.blockTimestamp := rfl

@[simp] theorem blockNumber_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).blockNumber = s.blockNumber := rfl

@[simp] theorem chainId_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).chainId = s.chainId := rfl

@[simp] theorem blobBaseFee_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).blobBaseFee = s.blobBaseFee := rfl

@[simp] theorem baseFee_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).baseFee = s.baseFee := rfl

@[simp] theorem gasPrice_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).gasPrice = s.gasPrice := rfl

@[simp] theorem calldataSize_writeAddrSlot (s : ContractState) (slot : Nat)
    (value : Address) :
    (s.writeAddrSlot slot value).calldataSize = s.calldataSize := rfl

/-- Mapping writes leave word-slot and address compatibility views intact. -/
@[simp] theorem storage_writeMap (s : ContractState) (slot : Nat) (key : Address) (value : Uint256) :
    (s.writeMap slot key value).storage = s.storage := by
  funext wordSlot
  simp [storage, writeMap]

@[simp] theorem storageAddr_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) : (s.writeMap slot key value).storageAddr = s.storageAddr := by
  funext addrSlot
  simp [storageAddr, writeMap]

@[simp] theorem storageMapUint_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) : (s.writeMap slot key value).storageMapUint = s.storageMapUint := by
  funext mapSlot mapKey
  simp [storageMapUint, writeMap]

@[simp] theorem storageMap2_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) : (s.writeMap slot key value).storageMap2 = s.storageMap2 := by
  funext mapSlot mapKey1 mapKey2
  simp [storageMap2, writeMap]

@[simp] theorem storageMap_writeMap_same (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).storageMap slot key = value := by
  simp [storageMap, writeMap]

@[simp] theorem storageMap_writeMap_other_key (s : ContractState) (slot : Nat)
    {key key' : Address} (h : key' ≠ key) (value : Uint256) :
    (s.writeMap slot key value).storageMap slot key' = s.storageMap slot key' := by
  simp [storageMap, writeMap, h]

@[simp] theorem sender_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).thisAddress = s.thisAddress := rfl
@[simp] theorem txOrigin_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).txOrigin = s.txOrigin := rfl
@[simp] theorem msgValue_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).msgValue = s.msgValue := rfl
@[simp] theorem selfBalance_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).selfBalance = s.selfBalance := rfl
@[simp] theorem blockTimestamp_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).blockNumber = s.blockNumber := rfl
@[simp] theorem chainId_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).chainId = s.chainId := rfl
@[simp] theorem blobBaseFee_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).blobBaseFee = s.blobBaseFee := rfl
@[simp] theorem baseFee_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).baseFee = s.baseFee := rfl
@[simp] theorem gasPrice_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).gasPrice = s.gasPrice := rfl
@[simp] theorem calldataSize_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).calldataSize = s.calldataSize := rfl
@[simp] theorem calldata_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).calldata = s.calldata := rfl
@[simp] theorem knownAddresses_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).knownAddresses = s.knownAddresses := rfl
@[simp] theorem events_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).events = s.events := rfl
@[simp] theorem calls_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).calls = s.calls := rfl
@[simp] theorem codeSize_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).codeSize = s.codeSize := rfl
@[simp] theorem returndata_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).returndata = s.returndata := rfl

@[simp] theorem storageWords_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) (storageKey : StorageKey) :
    (s.writeMap slot key value).storageWords storageKey =
      if storageKey == .map slot key then value else s.storageWords storageKey := rfl

@[expose] def readMapUint (s : ContractState) (slot : Nat) (key : Uint256) : Uint256 :=
  s.storageMapUint slot key

@[expose] def writeMapUint (s : ContractState) (slot : Nat) (key : Uint256) (value : Uint256) : ContractState :=
  { s with storageWords := fun storageKey =>
      if storageKey == .mapUint slot key then value else s.storageWords storageKey }

@[simp] theorem storage_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).storage = s.storage := by
  funext wordSlot
  simp [storage, writeMapUint]

@[simp] theorem storageAddr_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).storageAddr = s.storageAddr := by
  funext addrSlot
  simp [storageAddr, writeMapUint]

@[simp] theorem storageMap_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).storageMap = s.storageMap := by
  funext mapSlot mapKey
  simp [storageMap, writeMapUint]

@[simp] theorem storageMap2_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).storageMap2 = s.storageMap2 := by
  funext mapSlot mapKey1 mapKey2
  simp [storageMap2, writeMapUint]

@[simp] theorem sender_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).thisAddress = s.thisAddress := rfl
@[simp] theorem knownAddresses_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).knownAddresses = s.knownAddresses := rfl
@[simp] theorem msgValue_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).msgValue = s.msgValue := rfl
@[simp] theorem blockTimestamp_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).blockNumber = s.blockNumber := rfl
@[simp] theorem baseFee_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).baseFee = s.baseFee := rfl
@[simp] theorem gasPrice_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).gasPrice = s.gasPrice := rfl
@[simp] theorem events_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).events = s.events := rfl
@[simp] theorem codeSize_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).codeSize = s.codeSize := rfl
@[simp] theorem returndata_writeMapUint (s : ContractState) (slot : Nat) (key value : Uint256) :
    (s.writeMapUint slot key value).returndata = s.returndata := rfl

@[expose] def readMap2 (s : ContractState) (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) : Uint256 :=
  s.storageMap2 slot.slot k1 k2

@[expose] def writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    ContractState :=
  { s with storageWords := fun storageKey =>
      if storageKey == .map2 slot key1 key2 then value else s.storageWords storageKey }

/-! ### Hop namespacing of non-slot channels (G24)

`switchSlotWorld` parks every plain non-slot key under `.scoped parkId k` and
loads `.scoped loadId k`, so a callee entered by `enterHop` sees its own
address slots, transient slots and mappings, never the caller's. -/

theorem switchSlotWorld_plainNonSlot (s : ContractState) (parkId loadId : Nat)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.switchSlotWorld parkId loadId).storageWords k =
      s.storageWords (.scoped loadId k) := by
  cases k <;> first | rfl | simp [StorageKey.isPlainNonSlot] at hk

theorem switchSlotWorld_scoped_park (s : ContractState) (parkId loadId : Nat)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.switchSlotWorld parkId loadId).storageWords (.scoped parkId k) =
      s.storageWords k := by
  simp [switchSlotWorld, hk]

theorem switchSlotWorld_scoped_other (s : ContractState) (parkId loadId id : Nat)
    (k : StorageKey) (h : id ≠ parkId) :
    (s.switchSlotWorld parkId loadId).storageWords (.scoped id k) =
      s.storageWords (.scoped id k) := by
  simp [switchSlotWorld, h]

theorem switchSlotWorld_contractSlot_park (s : ContractState) (parkId loadId n : Nat) :
    (s.switchSlotWorld parkId loadId).storageWords (.contractSlot parkId n) =
      s.storageWords (.slot n) := by
  simp [switchSlotWorld]

theorem switchSlotWorld_contractSlot_other (s : ContractState) (parkId loadId id n : Nat)
    (h : id ≠ parkId) :
    (s.switchSlotWorld parkId loadId).storageWords (.contractSlot id n) =
      s.storageWords (.contractSlot id n) := by
  simp [switchSlotWorld, h]

theorem enterHop_storageWords_plainNonSlot (s : ContractState) (caller callee : Address)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.enterHop caller callee).storageWords k =
      s.storageWords (.scoped callee.toNat k) :=
  switchSlotWorld_plainNonSlot s caller.toNat callee.toNat k hk

theorem enterHop_readAddrSlot (s : ContractState) (caller callee : Address) (n : Nat) :
    (s.enterHop caller callee).readAddrSlot n =
      wordToAddress (s.storageWords (.scoped callee.toNat (.addr n))) :=
  rfl

theorem enterHop_readTransient (s : ContractState) (caller callee : Address) (n : Nat) :
    (s.enterHop caller callee).readTransient n =
      s.storageWords (.scoped callee.toNat (.transient n)) :=
  rfl

theorem enterHop_readMap (s : ContractState) (caller callee : Address) (n : Nat)
    (key : Address) :
    (s.enterHop caller callee).readMap n key =
      s.storageWords (.scoped callee.toNat (.map n key)) :=
  rfl

theorem enterHop_readMapUint (s : ContractState) (caller callee : Address) (n : Nat)
    (key : Uint256) :
    (s.enterHop caller callee).readMapUint n key =
      s.storageWords (.scoped callee.toNat (.mapUint n key)) :=
  rfl

theorem enterHop_readMap2 (s : ContractState) (caller callee : Address) (n : Nat)
    (key1 key2 : Address) :
    (s.enterHop caller callee).readMap2 n key1 key2 =
      s.storageWords (.scoped callee.toNat (.map2 n key1 key2)) :=
  rfl

/-- Entering a hop parks the caller's plain non-slot world under `.scoped caller`. -/
theorem enterHop_scoped_caller (s : ContractState) (caller callee : Address)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (s.enterHop caller callee).storageWords (.scoped caller.toNat k) = s.storageWords k :=
  switchSlotWorld_scoped_park s caller.toNat callee.toNat k hk

/-- A successful hop exit loads the caller's parked non-slot world back. -/
theorem exitHop_storageWords_plainNonSlot (snap s' : ContractState) (caller callee : Address)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (snap.exitHop s' caller callee).storageWords k =
      s'.storageWords (.scoped caller.toNat k) :=
  switchSlotWorld_plainNonSlot s' callee.toNat caller.toNat k hk

/-- A successful hop exit parks the callee's plain non-slot world under `.scoped callee`. -/
theorem exitHop_scoped_callee (snap s' : ContractState) (caller callee : Address)
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    (snap.exitHop s' caller callee).storageWords (.scoped callee.toNat k) =
      s'.storageWords k :=
  switchSlotWorld_scoped_park s' callee.toNat caller.toNat k hk

/-- A successful hop exit parks the callee's `.slot` world under `.contractSlot callee`. -/
theorem exitHop_contractSlot_callee (snap s' : ContractState) (caller callee : Address)
    (n : Nat) :
    (snap.exitHop s' caller callee).storageWords (.contractSlot callee.toNat n) =
      s'.storageWords (.slot n) :=
  switchSlotWorld_contractSlot_park s' callee.toNat caller.toNat n

/-- Round trip: entering and immediately exiting a hop (a callee body that does
    not touch storage) restores the caller's plain storage world, on every
    channel. -/
theorem exitHop_enterHop_storageWords_plain (s : ContractState) (caller callee : Address)
    (k : StorageKey) (hk : k.isPlainNonSlot = true ∨ ∃ n, k = .slot n) :
    (s.exitHop (s.enterHop caller callee) caller callee).storageWords k =
      s.storageWords k := by
  rcases hk with hk | ⟨n, rfl⟩
  · rw [exitHop_storageWords_plainNonSlot _ _ _ _ k hk,
      enterHop_scoped_caller _ _ _ k hk]
  · simp [exitHop, enterHop, switchSlotWorld]

/-! ### Hashed mapping-chain channel (G2 residual, #2432 follow-up)

`getMappingN` / `setMappingN`, `getMappingWord` / `setMappingWord` and the
struct-mapping accessors (`structMemberAt`, `structMember2At`,
`setStructMemberAt`, `setStructMember2At`, `structMembers` destructuring)
store their words under `StorageKey.mapChain slot keys offset`; transient
mapping chains under `StorageKey.transientMapChain slot keys`. Two entries are
independent iff their `(slot, keys, offset)` differ — constructor
injectivity, no keccak collision-resistance — and neither channel ever
touches the scalar `.slot` channel. The Solidity keccak layout is an
interpretation (`Compiler.Proofs.Storage.HashedMappingLayout`), not the
executable representation. Both keys are plain non-slot keys, so hops
namespace them per contract via `StorageKey.scoped`, and `Contract.run`
rollback restores them with the rest of `storageWords`. -/

/-- View of the hashed mapping-chain channel. -/
@[expose] def storageMapChain (s : ContractState) : Nat → List Nat → Nat → Uint256 :=
  fun slot keys offset => s.storageWords (.mapChain slot keys offset)

/-- View of the transient hashed mapping-chain channel. -/
@[expose] def transientStorageMapChain (s : ContractState) : Nat → List Nat → Uint256 :=
  fun slot keys => s.storageWords (.transientMapChain slot keys)

/-- Read word `offset` under key path `keys` of the mapping rooted at `slot`. -/
@[expose] def readMapChain (s : ContractState) (slot : Nat) (keys : List Nat) (offset : Nat) :
    Uint256 :=
  s.storageMapChain slot keys offset

/-- Write word `offset` under key path `keys` of the mapping rooted at `slot`. -/
@[expose] def writeMapChain (s : ContractState) (slot : Nat) (keys : List Nat) (offset : Nat)
    (value : Uint256) : ContractState :=
  s.withStorageWords fun key =>
    if key == .mapChain slot keys offset then value else s.storageWords key

/-- Read the transient word under key path `keys` of the transient mapping at `slot`. -/
@[expose] def readTransientMapChain (s : ContractState) (slot : Nat) (keys : List Nat) : Uint256 :=
  s.transientStorageMapChain slot keys

/-- Write the transient word under key path `keys` of the transient mapping at `slot`. -/
@[expose] def writeTransientMapChain (s : ContractState) (slot : Nat) (keys : List Nat)
    (value : Uint256) : ContractState :=
  s.withStorageWords fun key =>
    if key == .transientMapChain slot keys then value else s.storageWords key

theorem storageMapChain_unfold (s : ContractState) :
    s.storageMapChain = fun n keys offset => s.storageWords (.mapChain n keys offset) := rfl
theorem transientStorageMapChain_unfold (s : ContractState) :
    s.transientStorageMapChain = fun n keys => s.storageWords (.transientMapChain n keys) := rfl

theorem storageWords_mapChain (s : ContractState) (slot : Nat) (keys : List Nat)
    (offset : Nat) : s.storageWords (.mapChain slot keys offset) = s.readMapChain slot keys offset :=
  rfl

theorem storageWords_transientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) :
    s.storageWords (.transientMapChain slot keys) = s.readTransientMapChain slot keys :=
  rfl

@[simp] theorem storageWords_writeMapChain (s : ContractState) (slot : Nat) (keys : List Nat)
    (offset : Nat) (value : Uint256) (key : StorageKey) :
    (s.writeMapChain slot keys offset value).storageWords key =
      if key = .mapChain slot keys offset then value else s.storageWords key := by
  simp [writeMapChain]

@[simp] theorem storageWords_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) (key : StorageKey) :
    (s.writeTransientMapChain slot keys value).storageWords key =
      if key = .transientMapChain slot keys then value else s.storageWords key := by
  simp [writeTransientMapChain]

/-! Read-after-write: same entry, and a general form that `simp` discharges
by deciding `slot' = slot ∧ keys' = keys ∧ offset' = offset`. -/

@[simp, storage_simps] theorem readMapChain_writeMapChain_same (s : ContractState)
    (slot : Nat) (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).readMapChain slot keys offset = value := by
  simp [readMapChain, storageMapChain, writeMapChain]

@[simp, storage_simps] theorem readMapChain_writeMapChain (s : ContractState)
    (slot : Nat) (keys : List Nat) (offset : Nat) (value : Uint256)
    (slot' : Nat) (keys' : List Nat) (offset' : Nat) :
    (s.writeMapChain slot keys offset value).readMapChain slot' keys' offset' =
      if slot' = slot ∧ keys' = keys ∧ offset' = offset then value
      else s.readMapChain slot' keys' offset' := by
  simp [readMapChain, storageMapChain, writeMapChain]

theorem readMapChain_writeMapChain_of_ne (s : ContractState)
    {slot slot' : Nat} {keys keys' : List Nat} {offset offset' : Nat}
    (h : StorageKey.mapChain slot' keys' offset' ≠ .mapChain slot keys offset)
    (value : Uint256) :
    (s.writeMapChain slot keys offset value).readMapChain slot' keys' offset' =
      s.readMapChain slot' keys' offset' := by
  simp only [readMapChain, storageMapChain, writeMapChain, storageWords_withStorageWords]
  simp [h]

/-- Different key paths never alias (key-path inequality, no hashing). -/
theorem readMapChain_writeMapChain_keys_ne (s : ContractState)
    {slot slot' : Nat} {keys keys' : List Nat} {offset offset' : Nat}
    (h : keys' ≠ keys) (value : Uint256) :
    (s.writeMapChain slot keys offset value).readMapChain slot' keys' offset' =
      s.readMapChain slot' keys' offset' :=
  readMapChain_writeMapChain_of_ne s (by intro hk; cases hk; exact h rfl) value

/-- Different word offsets (struct members) never alias. -/
theorem readMapChain_writeMapChain_offset_ne (s : ContractState)
    {slot slot' : Nat} {keys keys' : List Nat} {offset offset' : Nat}
    (h : offset' ≠ offset) (value : Uint256) :
    (s.writeMapChain slot keys offset value).readMapChain slot' keys' offset' =
      s.readMapChain slot' keys' offset' :=
  readMapChain_writeMapChain_of_ne s (by intro hk; cases hk; exact h rfl) value

/-- Different base slots (different mapping fields) never alias. -/
theorem readMapChain_writeMapChain_slot_ne (s : ContractState)
    {slot slot' : Nat} {keys keys' : List Nat} {offset offset' : Nat}
    (h : slot' ≠ slot) (value : Uint256) :
    (s.writeMapChain slot keys offset value).readMapChain slot' keys' offset' =
      s.readMapChain slot' keys' offset' :=
  readMapChain_writeMapChain_of_ne s (by intro hk; cases hk; exact h rfl) value

@[simp, storage_simps] theorem readTransientMapChain_writeTransientMapChain_same
    (s : ContractState) (slot : Nat) (keys : List Nat) (value : Uint256) :
    (s.writeTransientMapChain slot keys value).readTransientMapChain slot keys = value := by
  simp [readTransientMapChain, transientStorageMapChain, writeTransientMapChain]

@[simp, storage_simps] theorem readTransientMapChain_writeTransientMapChain
    (s : ContractState) (slot : Nat) (keys : List Nat) (value : Uint256)
    (slot' : Nat) (keys' : List Nat) :
    (s.writeTransientMapChain slot keys value).readTransientMapChain slot' keys' =
      if slot' = slot ∧ keys' = keys then value else s.readTransientMapChain slot' keys' := by
  simp [readTransientMapChain, transientStorageMapChain, writeTransientMapChain]

/-! Independence from every other channel. The hashed channel never writes a
scalar `.slot`, and scalar / address / simple-mapping / transient writes never
touch it. Mapping-vs-scalar separation (e.g. `receipts[user][epoch]` vs a plain
slot 206) is therefore constructor inequality, not a keccak fact. -/

@[simp, storage_simps] theorem storage_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storage = s.storage := by
  funext n; simp [storage, writeMapChain]

@[simp, storage_simps] theorem readSlot_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) (n : Nat) :
    (s.writeMapChain slot keys offset value).readSlot n = s.readSlot n := by
  simp [readSlot, storage, writeMapChain]

@[simp] theorem storageAddr_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storageAddr = s.storageAddr := by
  funext n; simp [storageAddr, writeMapChain]

@[simp] theorem transientStorage_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).transientStorage = s.transientStorage := by
  funext n; simp [transientStorage, writeMapChain]

@[simp] theorem storageMap_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storageMap = s.storageMap := by
  funext n k; simp [storageMap, writeMapChain]

@[simp] theorem storageMapUint_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storageMapUint = s.storageMapUint := by
  funext n k; simp [storageMapUint, writeMapChain]

@[simp] theorem storageMap2_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storageMap2 = s.storageMap2 := by
  funext n k1 k2; simp [storageMap2, writeMapChain]

@[simp] theorem transientStorageMapChain_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).transientStorageMapChain =
      s.transientStorageMapChain := by
  funext n ks; simp [transientStorageMapChain, writeMapChain]

@[simp] theorem readTransientMapChain_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) (slot' : Nat) (keys' : List Nat) :
    (s.writeMapChain slot keys offset value).readTransientMapChain slot' keys' =
      s.readTransientMapChain slot' keys' := by
  simp [readTransientMapChain, transientStorageMapChain, writeMapChain]

@[simp] theorem storage_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) :
    (s.writeTransientMapChain slot keys value).storage = s.storage := by
  funext n; simp [storage, writeTransientMapChain]

@[simp] theorem readSlot_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) (n : Nat) :
    (s.writeTransientMapChain slot keys value).readSlot n = s.readSlot n := by
  simp [readSlot, storage, writeTransientMapChain]

@[simp] theorem transientStorage_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) :
    (s.writeTransientMapChain slot keys value).transientStorage = s.transientStorage := by
  funext n; simp [transientStorage, writeTransientMapChain]

@[simp] theorem storageMapChain_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) :
    (s.writeTransientMapChain slot keys value).storageMapChain = s.storageMapChain := by
  funext n ks o; simp [storageMapChain, writeTransientMapChain]

@[simp] theorem readMapChain_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) (slot' : Nat) (keys' : List Nat) (offset' : Nat) :
    (s.writeTransientMapChain slot keys value).readMapChain slot' keys' offset' =
      s.readMapChain slot' keys' offset' := by
  simp [readMapChain, storageMapChain, writeTransientMapChain]

@[simp, storage_simps] theorem readMapChain_writeSlot (s : ContractState) (n : Nat)
    (v : Uint256) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeSlot n v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeSlot]

@[simp] theorem readMapChain_writeAddrSlot (s : ContractState) (n : Nat)
    (v : Address) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeAddrSlot n v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeAddrSlot]

@[simp] theorem readMapChain_writeTransient (s : ContractState) (n : Nat)
    (v : Uint256) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeTransient n v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeTransient]

@[simp] theorem readMapChain_writeMap (s : ContractState) (n : Nat) (k : Address)
    (v : Uint256) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeMap n k v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeMap]

@[simp] theorem readMapChain_writeMapUint (s : ContractState) (n : Nat) (k : Uint256)
    (v : Uint256) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeMapUint n k v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeMapUint]

@[simp] theorem readMapChain_writeMap2 (s : ContractState) (n : Nat) (k1 k2 : Address)
    (v : Uint256) (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeMap2 n k1 k2 v).readMapChain slot keys offset = s.readMapChain slot keys offset := by
  simp [readMapChain, storageMapChain, writeMap2]

@[simp] theorem readTransientMapChain_writeSlot (s : ContractState) (n : Nat)
    (v : Uint256) (slot : Nat) (keys : List Nat) :
    (s.writeSlot n v).readTransientMapChain slot keys = s.readTransientMapChain slot keys := by
  simp [readTransientMapChain, transientStorageMapChain, writeSlot]

@[simp] theorem readTransientMapChain_writeTransient (s : ContractState) (n : Nat)
    (v : Uint256) (slot : Nat) (keys : List Nat) :
    (s.writeTransient n v).readTransientMapChain slot keys =
      s.readTransientMapChain slot keys := by
  simp [readTransientMapChain, transientStorageMapChain, writeTransient]

@[simp] theorem storageArray_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) :
    (s.writeMapChain slot keys offset value).storageArray = s.storageArray := rfl
@[simp] theorem storageArray_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) :
    (s.writeTransientMapChain slot keys value).storageArray = s.storageArray := rfl

/-! Non-storage fields are untouched by both hashed-chain writes. -/
section MapChainContext
variable (s : ContractState) (slot : Nat) (keys : List Nat) (offset : Nat) (value : Uint256)
@[simp] theorem sender_writeMapChain :
    (s.writeMapChain slot keys offset value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeMapChain :
    (s.writeMapChain slot keys offset value).thisAddress = s.thisAddress := rfl
@[simp] theorem txOrigin_writeMapChain :
    (s.writeMapChain slot keys offset value).txOrigin = s.txOrigin := rfl
@[simp] theorem msgValue_writeMapChain :
    (s.writeMapChain slot keys offset value).msgValue = s.msgValue := rfl
@[simp] theorem selfBalance_writeMapChain :
    (s.writeMapChain slot keys offset value).selfBalance = s.selfBalance := rfl
@[simp] theorem blockTimestamp_writeMapChain :
    (s.writeMapChain slot keys offset value).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_writeMapChain :
    (s.writeMapChain slot keys offset value).blockNumber = s.blockNumber := rfl
@[simp] theorem chainId_writeMapChain :
    (s.writeMapChain slot keys offset value).chainId = s.chainId := rfl
@[simp] theorem blobBaseFee_writeMapChain :
    (s.writeMapChain slot keys offset value).blobBaseFee = s.blobBaseFee := rfl
@[simp] theorem baseFee_writeMapChain :
    (s.writeMapChain slot keys offset value).baseFee = s.baseFee := rfl
@[simp] theorem gasPrice_writeMapChain :
    (s.writeMapChain slot keys offset value).gasPrice = s.gasPrice := rfl
@[simp] theorem knownAddresses_writeMapChain :
    (s.writeMapChain slot keys offset value).knownAddresses = s.knownAddresses := rfl
@[simp] theorem events_writeMapChain :
    (s.writeMapChain slot keys offset value).events = s.events := rfl
@[simp] theorem calls_writeMapChain :
    (s.writeMapChain slot keys offset value).calls = s.calls := rfl
@[simp] theorem returndata_writeMapChain :
    (s.writeMapChain slot keys offset value).returndata = s.returndata := rfl
@[simp] theorem sender_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).thisAddress = s.thisAddress := rfl
@[simp] theorem msgValue_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).msgValue = s.msgValue := rfl
@[simp] theorem events_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).events = s.events := rfl
@[simp] theorem calls_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).calls = s.calls := rfl
@[simp] theorem returndata_writeTransientMapChain :
    (s.writeTransientMapChain slot keys value).returndata = s.returndata := rfl
end MapChainContext

/-! Hop namespacing of the hashed channels: a distinct-address callee sees its
own hashed entries (`.scoped callee`), the caller's are parked under
`.scoped caller`, and hashed writes never touch any parked world. -/

theorem enterHop_readMapChain (s : ContractState) (caller callee : Address) (slot : Nat)
    (keys : List Nat) (offset : Nat) :
    (s.enterHop caller callee).readMapChain slot keys offset =
      s.storageWords (.scoped callee.toNat (.mapChain slot keys offset)) :=
  rfl

theorem enterHop_readTransientMapChain (s : ContractState) (caller callee : Address)
    (slot : Nat) (keys : List Nat) :
    (s.enterHop caller callee).readTransientMapChain slot keys =
      s.storageWords (.scoped callee.toNat (.transientMapChain slot keys)) :=
  rfl

theorem exitHop_readMapChain (snap s' : ContractState) (caller callee : Address)
    (slot : Nat) (keys : List Nat) (offset : Nat) :
    (snap.exitHop s' caller callee).readMapChain slot keys offset =
      s'.storageWords (.scoped caller.toNat (.mapChain slot keys offset)) :=
  rfl

theorem exitHop_readTransientMapChain (snap s' : ContractState) (caller callee : Address)
    (slot : Nat) (keys : List Nat) :
    (snap.exitHop s' caller callee).readTransientMapChain slot keys =
      s'.storageWords (.scoped caller.toNat (.transientMapChain slot keys)) :=
  rfl

@[simp] theorem storageWords_scoped_writeMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (offset : Nat) (value : Uint256) (c : Nat) (k : StorageKey) :
    (s.writeMapChain slot keys offset value).storageWords (.scoped c k) =
      s.storageWords (.scoped c k) := by
  simp [writeMapChain]

@[simp] theorem storageWords_scoped_writeTransientMapChain (s : ContractState) (slot : Nat)
    (keys : List Nat) (value : Uint256) (c : Nat) (k : StorageKey) :
    (s.writeTransientMapChain slot keys value).storageWords (.scoped c k) =
      s.storageWords (.scoped c k) := by
  simp [writeTransientMapChain]

/-- Hop frame: if the callee body leaves the caller's parked hashed entry
    alone, the caller reads the same hashed entry after the hop. -/
theorem readMapChain_exitHop_enterHop_of_frame (s s' : ContractState)
    (caller callee : Address) (slot : Nat) (keys : List Nat) (offset : Nat)
    (hframe : s'.storageWords (.scoped caller.toNat (.mapChain slot keys offset)) =
      (s.enterHop caller callee).storageWords (.scoped caller.toNat (.mapChain slot keys offset))) :
    (s.exitHop s' caller callee).readMapChain slot keys offset =
      s.readMapChain slot keys offset := by
  rw [exitHop_readMapChain, hframe, enterHop_scoped_caller _ _ _ _ rfl]
  rfl

/-- The callee's hashed writes land in its own namespace: after entering a hop
    and writing an entry, the caller's parked world is unchanged. -/
theorem writeMapChain_enterHop_frame (s : ContractState) (caller callee : Address)
    (slot : Nat) (keys : List Nat) (offset : Nat) (value : Uint256)
    (slot' : Nat) (keys' : List Nat) (offset' : Nat) :
    (((s.enterHop caller callee).writeMapChain slot keys offset value).storageWords
        (.scoped caller.toNat (.mapChain slot' keys' offset'))) =
      s.readMapChain slot' keys' offset' := by
  rw [storageWords_scoped_writeMapChain, enterHop_scoped_caller _ _ _ _ rfl]
  rfl

@[simp] theorem storage_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address)
    (value : Uint256) : (s.writeMap2 slot key1 key2 value).storage = s.storage := by
  funext wordSlot
  simp [storage, writeMap2]

@[simp] theorem storageAddr_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address)
    (value : Uint256) : (s.writeMap2 slot key1 key2 value).storageAddr = s.storageAddr := by
  funext addrSlot
  simp [storageAddr, writeMap2]

@[simp] theorem storageMap_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address)
    (value : Uint256) : (s.writeMap2 slot key1 key2 value).storageMap = s.storageMap := by
  funext mapSlot mapKey
  simp [storageMap, writeMap2]

@[simp] theorem storageMapUint_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address)
    (value : Uint256) : (s.writeMap2 slot key1 key2 value).storageMapUint = s.storageMapUint := by
  funext mapSlot mapKey
  simp [storageMapUint, writeMap2]

@[simp] theorem storageMap2_writeMap2_same (s : ContractState) (slot : Nat)
    (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).storageMap2 slot key1 key2 = value := by
  simp [storageMap2, writeMap2]

@[simp] theorem sender_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).thisAddress = s.thisAddress := rfl
@[simp] theorem knownAddresses_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).knownAddresses = s.knownAddresses := rfl
@[simp] theorem msgValue_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).msgValue = s.msgValue := rfl
@[simp] theorem blockTimestamp_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).blockNumber = s.blockNumber := rfl
@[simp] theorem baseFee_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).baseFee = s.baseFee := rfl
@[simp] theorem gasPrice_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).gasPrice = s.gasPrice := rfl
@[simp] theorem events_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).events = s.events := rfl
@[simp] theorem codeSize_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).codeSize = s.codeSize := rfl
@[simp] theorem returndata_writeMap2 (s : ContractState) (slot : Nat) (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).returndata = s.returndata := rfl

@[expose] def readArray (s : ContractState) (slot : Nat) : List Uint256 :=
  s.storageArray slot

@[expose] def writeArray (s : ContractState) (slot : Nat) (values : List Uint256) : ContractState :=
  { s with storageArray := fun sl => if sl == slot then values else s.storageArray sl }

@[simp] theorem storage_writeArray (s : ContractState) (slot : Nat)
    (values : List Uint256) :
    (s.writeArray slot values).storage = s.storage := rfl

@[simp] theorem storageArray_writeArray_same (s : ContractState) (slot : Nat)
    (values : List Uint256) :
    (s.writeArray slot values).storageArray slot = values := by
  simp [writeArray]

@[simp] theorem storageArray_writeArray_other (s : ContractState)
    {slot slot' : Nat} (h : slot' ≠ slot) (values : List Uint256) :
    (s.writeArray slot values).storageArray slot' = s.storageArray slot' := by
  simp [writeArray, h]

@[simp] theorem storageArray_writeSlot (s : ContractState) (slot : Nat)
    (value : Uint256) :
    (s.writeSlot slot value).storageArray = s.storageArray := rfl

@[simp] theorem readMapChain_writeArray (s : ContractState) (n : Nat) (vs : List Uint256)
    (slot : Nat) (keys : List Nat) (offset : Nat) :
    (s.writeArray n vs).readMapChain slot keys offset = s.readMapChain slot keys offset := rfl

/-!
### Bulk lenses (C5)

Multi-slot writes used by the denotational layer (aliased packed fields,
word-spanning writes). Shapes match the historical raw record updates
exactly (`targets.contains`-guarded function update), so migrating a raw
site to a bulk lens is definitional. Like the single-slot lenses, these are
the only sanctioned multi-slot write surface over the storage channels.
-/

/-- Write `value` at every slot in `targets` (uint channel). -/
@[expose] def writeSlots (s : ContractState) (targets : List Nat) (value : Uint256) :
    ContractState :=
  { s with storageWords := fun key => match key with
      | .slot slot => if targets.contains slot then value else s.storageWords key
      | _ => s.storageWords key }

/-- Read-modify-write every slot in `targets` (uint channel). -/
@[expose] def modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) : ContractState :=
  { s with storageWords := fun key => match key with
      | .slot slot => if targets.contains slot then f (s.storageWords key) else s.storageWords key
      | _ => s.storageWords key }

/-- Physical batch write, retaining all legacy storage-channel projections
while synchronizing the self account. Duplicate targets remain aliases. -/
@[expose] def writePhysicalSlots (s : ContractState) (targets : List Nat) (value : Uint256) : ContractState :=
  { s with
    storageWords := fun key => match key with
      | .slot slot => if targets.contains slot then value else s.storageWords key
      | _ => s.storageWords key
    accountWorld := Verity.Core.AccountWorld.write s.accountWorld s.thisAddress
      ((s.accountWorld s.thisAddress).writeStorageValues targets (fun _ => value)) }

/-- Every physical transformed value is computed from the original world,
including duplicate targets, matching the atomic legacy bulk operation. -/
@[expose] def modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) : ContractState :=
  { s with
    storageWords := fun key => match key with
      | .slot slot => if targets.contains slot then f (s.storageWords key) else s.storageWords key
      | _ => s.storageWords key
    accountWorld := Verity.Core.AccountWorld.write s.accountWorld s.thisAddress
      ((s.accountWorld s.thisAddress).writeStorageValues targets
        (fun slot => f (s.storageWords (.slot slot)))) }

/-- Write `value` at every transient slot in `targets`. -/
@[expose] def writeTransientSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) : ContractState :=
  { s with storageWords := fun key => match key with
      | .transient slot => if targets.contains slot then value else s.storageWords key
      | _ => s.storageWords key }

/-- Read-modify-write every transient slot in `targets`. -/
@[expose] def modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) : ContractState :=
  { s with storageWords := fun key => match key with
      | .transient slot => if targets.contains slot then f (s.storageWords key) else s.storageWords key
      | _ => s.storageWords key }

/-- Write `value` at every address slot in `targets`. -/
@[expose] def writeAddrSlots (s : ContractState) (targets : List Nat) (value : Address) :
    ContractState :=
  { s with storageWords := fun key => match key with
      | .addr slot => if targets.contains slot then writeAddressWord (s.storageWords key) value
        else s.storageWords key
      | _ => s.storageWords key }

/-- Replace the whole uint channel through a transformer. The denotational
layer's flat-view rebuilds (mapping writes rendered through a `Nat → Nat`
storage view) are channel-wide, not slot-guarded; this is their sanctioned
surface. The C5 flip reimplements it as a `.slot`-key-restricted update. -/
@[expose] def withStorageChannel (s : ContractState)
    (f : (Nat → Uint256) → Nat → Uint256) : ContractState :=
  s.withStorageWords fun key => match key with
    | .slot slot => f s.storage slot
    | _ => s.storageWords key

private theorem mem_of_contains_true {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = true) : x ∈ xs :=
  (List.contains_iff_mem).mp h

private theorem not_mem_of_contains_false {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} (h : xs.contains x = false) : x ∉ xs := by
  intro hmem
  have := (List.contains_iff_mem).mpr hmem
  exact Bool.noConfusion (this.symm.trans h)

@[simp] theorem sender_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).thisAddress = s.thisAddress := rfl
@[simp] theorem selfBalance_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).selfBalance = s.selfBalance := rfl
@[simp] theorem calldata_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).calldata = s.calldata := rfl
@[simp] theorem calldataSize_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).calldataSize = s.calldataSize := rfl
@[simp] theorem msgValue_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).msgValue = s.msgValue := rfl

@[simp] theorem sender_writeAddrSlots (s : ContractState) (targets : List Nat)
    (value : Address) :
    (s.writeAddrSlots targets value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeAddrSlots (s : ContractState) (targets : List Nat)
    (value : Address) :
    (s.writeAddrSlots targets value).thisAddress = s.thisAddress := rfl
@[simp] theorem calldata_writeAddrSlots (s : ContractState) (targets : List Nat)
    (value : Address) :
    (s.writeAddrSlots targets value).calldata = s.calldata := rfl

@[simp] theorem sender_writeTransientSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeTransientSlots targets value).sender = s.sender := rfl
@[simp] theorem thisAddress_writeTransientSlots (s : ContractState)
    (targets : List Nat) (value : Uint256) :
    (s.writeTransientSlots targets value).thisAddress = s.thisAddress := rfl
@[simp] theorem calldata_writeTransientSlots (s : ContractState)
    (targets : List Nat) (value : Uint256) :
    (s.writeTransientSlots targets value).calldata = s.calldata := rfl

@[simp] theorem sender_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).sender = s.sender := rfl
@[simp] theorem thisAddress_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).thisAddress = s.thisAddress := rfl
@[simp] theorem calldata_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).calldata = s.calldata := rfl
@[simp] theorem codeSize_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).codeSize = s.codeSize := rfl
@[simp] theorem returndata_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).returndata = s.returndata := rfl

@[simp] theorem storageArray_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_writeAddrSlots (s : ContractState) (targets : List Nat)
    (value : Address) :
    (s.writeAddrSlots targets value).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_writeTransientSlots (s : ContractState)
    (targets : List Nat) (value : Uint256) :
    (s.writeTransientSlots targets value).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_modifyTransientSlots (s : ContractState)
    (targets : List Nat) (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_withStorageChannel (s : ContractState)
    (f : (Nat → Uint256) → Nat → Uint256) :
    (s.withStorageChannel f).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_writeMap (s : ContractState) (slot : Nat) (key : Address)
    (value : Uint256) :
    (s.writeMap slot key value).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_writeMapUint (s : ContractState) (slot : Nat)
    (key value : Uint256) :
    (s.writeMapUint slot key value).storageArray = s.storageArray := rfl

@[simp] theorem storageArray_writeMap2 (s : ContractState) (slot : Nat)
    (key1 key2 : Address) (value : Uint256) :
    (s.writeMap2 slot key1 key2 value).storageArray = s.storageArray := rfl

@[simp] theorem storage_writeSlots_mem (s : ContractState) (targets : List Nat)
    (value : Uint256) {slot : Nat} (h : targets.contains slot = true) :
    (s.writeSlots targets value).storage slot = value := by
  have hmem := mem_of_contains_true h
  simp [storage, writeSlots, hmem]

@[simp] theorem storage_writeSlots_not_mem (s : ContractState) (targets : List Nat)
    (value : Uint256) {slot : Nat} (h : targets.contains slot = false) :
    (s.writeSlots targets value).storage slot = s.storage slot := by
  have hmem := not_mem_of_contains_false h
  simp [storage, writeSlots, hmem]

@[simp] theorem storageAddr_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, writeSlots]

@[simp] theorem transientStorage_writeSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeSlots targets value).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, writeSlots]

@[simp] theorem storage_writeAddrSlots (s : ContractState) (targets : List Nat)
    (value : Address) :
    (s.writeAddrSlots targets value).storage = s.storage := by
  funext slot
  simp [storage, writeAddrSlots]

@[simp] theorem storageAddr_writeAddrSlots_mem (s : ContractState) (targets : List Nat)
    (value : Address) {slot : Nat} (h : targets.contains slot = true) :
    (s.writeAddrSlots targets value).storageAddr slot = value := by
  have hmem := mem_of_contains_true h
  simp [storageAddr, writeAddrSlots, hmem]

@[simp] theorem storageAddr_writeAddrSlots_not_mem (s : ContractState)
    (targets : List Nat) (value : Address) {slot : Nat}
    (h : targets.contains slot = false) :
    (s.writeAddrSlots targets value).storageAddr slot = s.storageAddr slot := by
  have hmem := not_mem_of_contains_false h
  simp [storageAddr, writeAddrSlots, hmem]

@[simp] theorem transientStorage_writeAddrSlots (s : ContractState)
    (targets : List Nat) (value : Address) :
    (s.writeAddrSlots targets value).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, writeAddrSlots]

@[simp] theorem storage_writeTransientSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writeTransientSlots targets value).storage = s.storage := by
  funext slot
  simp [storage, writeTransientSlots]

@[simp] theorem storageAddr_writeTransientSlots (s : ContractState)
    (targets : List Nat) (value : Uint256) :
    (s.writeTransientSlots targets value).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, writeTransientSlots]

@[simp] theorem transientStorage_writeTransientSlots_mem (s : ContractState)
    (targets : List Nat) (value : Uint256) {slot : Nat}
    (h : targets.contains slot = true) :
    (s.writeTransientSlots targets value).transientStorage slot = value := by
  have hmem := mem_of_contains_true h
  simp [transientStorage, writeTransientSlots, hmem]

@[simp] theorem transientStorage_writeTransientSlots_not_mem (s : ContractState)
    (targets : List Nat) (value : Uint256) {slot : Nat}
    (h : targets.contains slot = false) :
    (s.writeTransientSlots targets value).transientStorage slot =
      s.transientStorage slot := by
  have hmem := not_mem_of_contains_false h
  simp [transientStorage, writeTransientSlots, hmem]

@[simp] theorem storage_modifySlots_not_mem (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) {slot : Nat} (h : targets.contains slot = false) :
    (s.modifySlots targets f).storage slot = s.storage slot := by
  have hmem := not_mem_of_contains_false h
  simp [storage, modifySlots, hmem]

@[simp] theorem storage_modifySlots_mem (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) {slot : Nat} (h : targets.contains slot = true) :
    (s.modifySlots targets f).storage slot = f (s.storage slot) := by
  have hmem := mem_of_contains_true h
  simp [storage, modifySlots, hmem]

@[simp] theorem storageAddr_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, modifySlots]

@[simp] theorem transientStorage_modifySlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifySlots targets f).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, modifySlots]

/-! Physical-slot lenses agree with the legacy lenses on every storage channel;
they additionally synchronize the self account, which these views ignore. -/

@[simp] theorem sender_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).sender = s.sender := rfl
@[simp] theorem thisAddress_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).thisAddress = s.thisAddress := rfl
@[simp] theorem selfBalance_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).selfBalance = s.selfBalance := rfl
@[simp] theorem calldata_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).calldata = s.calldata := rfl
@[simp] theorem calldataSize_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).calldataSize = s.calldataSize := rfl
@[simp] theorem msgValue_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).msgValue = s.msgValue := rfl
@[simp] theorem codeSize_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).codeSize = s.codeSize := rfl
@[simp] theorem returndata_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).returndata = s.returndata := rfl
@[simp] theorem storageArray_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).storageArray = s.storageArray := rfl
@[simp] theorem sender_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).sender = s.sender := rfl
@[simp] theorem thisAddress_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).thisAddress = s.thisAddress := rfl
@[simp] theorem selfBalance_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).selfBalance = s.selfBalance := rfl
@[simp] theorem calldata_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).calldata = s.calldata := rfl
@[simp] theorem calldataSize_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).calldataSize = s.calldataSize := rfl
@[simp] theorem msgValue_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).msgValue = s.msgValue := rfl
@[simp] theorem codeSize_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).codeSize = s.codeSize := rfl
@[simp] theorem returndata_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).returndata = s.returndata := rfl
@[simp] theorem storageArray_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).storageArray = s.storageArray := rfl

@[simp] theorem storage_writePhysicalSlots_mem (s : ContractState) (targets : List Nat)
    (value : Uint256) {slot : Nat} (h : targets.contains slot = true) :
    (s.writePhysicalSlots targets value).storage slot = value := by
  have hmem := mem_of_contains_true h
  simp [storage, writePhysicalSlots, hmem]

@[simp] theorem storage_writePhysicalSlots_not_mem (s : ContractState) (targets : List Nat)
    (value : Uint256) {slot : Nat} (h : targets.contains slot = false) :
    (s.writePhysicalSlots targets value).storage slot = s.storage slot := by
  have hmem := not_mem_of_contains_false h
  simp [storage, writePhysicalSlots, hmem]

@[simp] theorem storageAddr_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, writePhysicalSlots]

@[simp] theorem transientStorage_writePhysicalSlots (s : ContractState) (targets : List Nat)
    (value : Uint256) :
    (s.writePhysicalSlots targets value).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, writePhysicalSlots]

@[simp] theorem storage_modifyPhysicalSlots_not_mem (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) {slot : Nat} (h : targets.contains slot = false) :
    (s.modifyPhysicalSlots targets f).storage slot = s.storage slot := by
  have hmem := not_mem_of_contains_false h
  simp [storage, modifyPhysicalSlots, hmem]

@[simp] theorem storage_modifyPhysicalSlots_mem (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) {slot : Nat} (h : targets.contains slot = true) :
    (s.modifyPhysicalSlots targets f).storage slot = f (s.storage slot) := by
  have hmem := mem_of_contains_true h
  simp [storage, modifyPhysicalSlots, hmem]

@[simp] theorem storageAddr_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, modifyPhysicalSlots]

@[simp] theorem transientStorage_modifyPhysicalSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyPhysicalSlots targets f).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, modifyPhysicalSlots]

@[simp] theorem storage_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).storage = s.storage := by
  funext slot
  simp [storage, modifyTransientSlots]

@[simp] theorem storageAddr_modifyTransientSlots (s : ContractState)
    (targets : List Nat) (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, modifyTransientSlots]

@[simp] theorem transientStorage_modifyTransientSlots_mem (s : ContractState)
    (targets : List Nat) (f : Uint256 → Uint256) {slot : Nat}
    (h : targets.contains slot = true) :
    (s.modifyTransientSlots targets f).transientStorage slot =
      f (s.transientStorage slot) := by
  have hmem := mem_of_contains_true h
  simp [transientStorage, modifyTransientSlots, hmem]

@[simp] theorem transientStorage_modifyTransientSlots_not_mem (s : ContractState)
    (targets : List Nat) (f : Uint256 → Uint256) {slot : Nat}
    (h : targets.contains slot = false) :
    (s.modifyTransientSlots targets f).transientStorage slot =
      s.transientStorage slot := by
  have hmem := not_mem_of_contains_false h
  simp [transientStorage, modifyTransientSlots, hmem]

@[simp] theorem sender_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).sender = s.sender := rfl
@[simp] theorem thisAddress_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).thisAddress = s.thisAddress := rfl
@[simp] theorem msgValue_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).msgValue = s.msgValue := rfl
@[simp] theorem selfBalance_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).selfBalance = s.selfBalance := rfl
@[simp] theorem blockTimestamp_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).blockTimestamp = s.blockTimestamp := rfl
@[simp] theorem blockNumber_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).blockNumber = s.blockNumber := rfl
@[simp] theorem chainId_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).chainId = s.chainId := rfl
@[simp] theorem blobBaseFee_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).blobBaseFee = s.blobBaseFee := rfl
@[simp] theorem calldataSize_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).calldataSize = s.calldataSize := rfl
@[simp] theorem events_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).events = s.events := rfl
@[simp] theorem memory_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).memory = s.memory := rfl
@[simp] theorem txOrigin_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).txOrigin = s.txOrigin := rfl
@[simp] theorem calldata_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).calldata = s.calldata := rfl
@[simp] theorem knownAddresses_modifyTransientSlots (s : ContractState)
    (targets : List Nat) (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).knownAddresses = s.knownAddresses := rfl
@[simp] theorem calls_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).calls = s.calls := rfl
@[simp] theorem codeSize_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).codeSize = s.codeSize := rfl
@[simp] theorem returndata_modifyTransientSlots (s : ContractState) (targets : List Nat)
    (f : Uint256 → Uint256) :
    (s.modifyTransientSlots targets f).returndata = s.returndata := rfl

@[simp] theorem storage_withStorageChannel (s : ContractState)
    (f : (Nat → Uint256) → Nat → Uint256) :
    (s.withStorageChannel f).storage = f s.storage := by
  funext slot
  simp [storage, withStorageChannel]

@[simp] theorem storageAddr_withStorageChannel (s : ContractState)
    (f : (Nat → Uint256) → Nat → Uint256) :
    (s.withStorageChannel f).storageAddr = s.storageAddr := by
  funext slot
  simp [storageAddr, withStorageChannel]

@[simp] theorem transientStorage_withStorageChannel (s : ContractState)
    (f : (Nat → Uint256) → Nat → Uint256) :
    (s.withStorageChannel f).transientStorage = s.transientStorage := by
  funext slot
  simp [transientStorage, withStorageChannel]

/-- Canonical full-state constructor from explicit storage channels. Clients
building a world from externally supplied channel functions (interpreter
harnesses, counterexample states) go through this instead of a raw record
literal, so the C5 flip can rebuild the internal representation from the
given channels in one place. Non-storage fields start at their defaults and
are customized by the caller with an ordinary record update. -/
def ofChannels
    (uintChannel : Nat → Uint256)
    (transientChannel : Nat → Uint256 := fun _ => 0)
    (addrChannel : Nat → Address := fun _ => 0)
    (mapChannel : Nat → Address → Uint256 := fun _ _ => 0)
    (mapUintChannel : Nat → Uint256 → Uint256 := fun _ _ => 0)
    (map2Channel : Nat → Address → Address → Uint256 := fun _ _ _ => 0)
    (arrayChannel : Nat → List Uint256 := fun _ => [])
    (sender : Address := 0)
    (thisAddress : Address := 0)
    (msgValue : Uint256 := 0)
    (blockTimestamp : Uint256 := 0)
    (mapChainChannel : Nat → List Nat → Nat → Uint256 := fun _ _ _ => 0)
    (transientMapChainChannel : Nat → List Nat → Uint256 := fun _ _ => 0) : ContractState :=
  { storageWords := fun key => match key with
      | .slot slot => uintChannel slot
      | .contractSlot _ _ => 0
      | .scoped _ _ => 0
      | .transient slot => transientChannel slot
      | .addr slot => addressToWord (addrChannel slot)
      | .map slot key => mapChannel slot key
      | .mapUint slot key => mapUintChannel slot key
      | .map2 slot key1 key2 => map2Channel slot key1 key2
      | .mapChain slot keys offset => mapChainChannel slot keys offset
      | .transientMapChain slot keys => transientMapChainChannel slot keys
    storageArray := arrayChannel
    sender := sender
    thisAddress := thisAddress
    msgValue := msgValue
    blockTimestamp := blockTimestamp
    knownAddresses := fun _ => Verity.Core.FiniteAddressSet.empty }

@[storage_simps] theorem readSlot_writeSlot_same (s : ContractState) (slot : Nat) (v : Uint256) :
    (s.writeSlot slot v).readSlot slot = v := by
  simp [readSlot, storage, writeSlot]

@[storage_simps] theorem readSlot_writeSlot_other (s : ContractState) {slot slot' : Nat}
    (h : slot' ≠ slot) (v : Uint256) :
    (s.writeSlot slot v).readSlot slot' = s.readSlot slot' := by
  simp [readSlot, storage, writeSlot, h]

@[storage_simps] theorem readContractSlot_zero (s : ContractState) (slot : Nat) :
    s.readContractSlot 0 slot = s.readSlot slot := by
  simp [readContractSlot]

@[storage_simps] theorem readContractSlot_writeContractSlot_same
    (s : ContractState) (contract slot : Nat) (v : Uint256) :
    (s.writeContractSlot contract slot v).readContractSlot contract slot = v := by
  by_cases h : contract = 0
  · subst contract
    simp [readContractSlot, readSlot, storage, writeContractSlot, writeSlot]
  · simp [readContractSlot, contractStorage, writeContractSlot, h]

@[storage_simps] theorem readContractSlot_writeContractSlot_other_contract
    (s : ContractState) {contract contract' slot : Nat} (h : contract' ≠ contract)
    (v : Uint256) :
    (s.writeContractSlot contract slot v).readContractSlot contract' slot =
      s.readContractSlot contract' slot := by
  by_cases hc : contract = 0
  · subst contract
    have hc' : contract' ≠ 0 := h
    simp [readContractSlot, contractStorage, writeContractSlot, writeSlot, hc']
  · by_cases hc' : contract' = 0
    · subst contract'
      simp [readContractSlot, writeContractSlot, readSlot, storage, hc]
    · simp [readContractSlot, contractStorage, writeContractSlot, hc, hc', h]

@[storage_simps] theorem readAddrSlot_writeAddrSlot_same (s : ContractState) (slot : Nat)
    (v : Address) : (s.writeAddrSlot slot v).readAddrSlot slot = v := by
  simp [readAddrSlot, storageAddr, writeAddrSlot]

/-- Address-slot get-put holds even when the canonical backing word has
nonzero bits above the 160-bit address payload. -/
@[storage_simps] theorem writeAddrSlot_readAddrSlot (s : ContractState) (slot : Nat) :
    s.writeAddrSlot slot (s.readAddrSlot slot) = s := by
  cases s
  simp only [writeAddrSlot, readAddrSlot, storageAddr]
  congr
  funext key
  by_cases h : key = StorageKey.addr slot
  · subst key
    have hself : (StorageKey.addr slot == StorageKey.addr slot) = true := by simp
    rw [ite_eq_left hself]
    exact writeAddressWord_wordToAddress _
  · simp [h]

@[storage_simps] theorem readAddrSlot_writeAddrSlot_other (s : ContractState)
    {slot slot' : Nat} (h : slot' ≠ slot) (v : Address) :
    (s.writeAddrSlot slot v).readAddrSlot slot' = s.readAddrSlot slot' := by
  simp [readAddrSlot, storageAddr, writeAddrSlot, h]

@[storage_simps] theorem readTransient_writeTransient_same (s : ContractState) (slot : Nat)
    (v : Uint256) : (s.writeTransient slot v).readTransient slot = v := by
  simp [readTransient, transientStorage, writeTransient]

@[storage_simps] theorem readTransient_writeTransient_other (s : ContractState)
    {slot slot' : Nat} (h : slot' ≠ slot) (v : Uint256) :
    (s.writeTransient slot v).readTransient slot' = s.readTransient slot' := by
  simp [readTransient, transientStorage, writeTransient, h]

@[storage_simps] theorem readMap_writeMap_same (s : ContractState) (slot : Nat) (key : Address)
    (v : Uint256) : (s.writeMap slot key v).readMap slot key = v := by
  simp [readMap, storageMap, writeMap]

@[storage_simps] theorem readMap_writeMap_other_key (s : ContractState) (slot : Nat)
    {key key' : Address} (h : key' ≠ key) (v : Uint256) :
    (s.writeMap slot key v).readMap slot key' = s.readMap slot key' := by
  simp [readMap, storageMap, writeMap, h]

@[storage_simps] theorem readMapUint_writeMapUint_same (s : ContractState) (slot : Nat)
    (key : Uint256) (v : Uint256) :
    (s.writeMapUint slot key v).readMapUint slot key = v := by
  simp [readMapUint, storageMapUint, writeMapUint]

@[storage_simps] theorem readMap2_writeMap2_same (s : ContractState) (slot : Nat)
    (key1 key2 : Address) (v : Uint256) :
    (s.writeMap2 slot key1 key2 v).readMap2 slot key1 key2 = v := by
  simp [readMap2, storageMap2, writeMap2]

@[storage_simps] theorem readArray_writeArray_same (s : ContractState) (slot : Nat)
    (vs : List Uint256) : (s.writeArray slot vs).readArray slot = vs := by
  simp [readArray, writeArray]

@[storage_simps] theorem readArray_writeArray_other (s : ContractState) {slot slot' : Nat}
    (h : slot' ≠ slot) (vs : List Uint256) :
    (s.writeArray slot vs).readArray slot' = s.readArray slot' := by
  simp [readArray, writeArray, h]

-- C5 step 2: the lenses are no longer default-simp transparent.  Proofs
-- normalize lens reads over lens writes through the `storage_simps` simp set
-- (laws only — it deliberately does NOT unfold lenses to the raw record
-- representation, so it survives the C5 step-3 flip).  Proofs that genuinely
-- need the current raw representation unfold a specific lens by name
-- (`simp [ContractState.writeSlot]`); those sites are the step-3 burn-down.

/-- `returndatasize()` as a machine word: the exact buffer's length when there
    is one, else `32 * length` of the word buffer, wrapped to a word. -/
def returndataSize (s : ContractState) : Nat :=
  (((s.rawReturndata.map List.length).getD (32 * s.returndata.length) : Nat) : Uint256).val

/-- Word produced by the optional-bool return check the compiler emits for
    ERC-20 style callees, `or(eq(returndatasize(), 0), and(eq(returndatasize(),
    32), eq(mload(out), 1)))`: a callee that returns nothing is treated as
    success, one that returns a single word must return `true`. -/
def returndataOptionalBool (s : ContractState) (outOffset : Nat) : Nat :=
  if s.returndataSize = 0 then 1
  else if s.returndataSize = 32 ∧ (s.memory outOffset).val = 1 then 1
  else 0

end ContractState

-- Default zero state — all storage zero, empty addresses, no events.
-- Use `{ defaultState with sender := Address.ofNat 0xA11CE }` to customize fields.
def defaultState : ContractState where
  storageWords := fun _ => 0
  storageArray := fun _ => []
  sender := 0
  thisAddress := 0
  txOrigin := 0
  msgValue := 0
  selfBalance := 0
  blockTimestamp := 0
  blockNumber := 0
  chainId := 0
  knownAddresses := fun _ => Core.FiniteAddressSet.empty

-- Repr instance for ContractState (simplified for readability)
instance : Repr ContractState where
  reprPrec s _ := s!"ContractState(sender={repr s.sender}, thisAddress={repr s.thisAddress})"

/-- A plain message reverts as Solidity's `Error(string)`. -/
instance : Coe String Verity.Core.RevertPayload := ⟨Verity.Core.RevertPayload.errorString⟩

-- Contract execution result (explicit success/failure). A revert carries the
-- payload whose ABI bytes (`RevertPayload.encode`) the call returns.
inductive ContractResult (α : Type) where
  | success : α → ContractState → ContractResult α
  | revert : Verity.Core.RevertPayload → ContractState → ContractResult α
  deriving Repr

namespace ContractResult

-- Projections for backward compatibility with proofs.
-- WARNING: `fst` returns `default` on revert — proofs using `fst` must
-- independently establish that the result is `success`.
-- Prefer `getValue?` for new code.
@[expose] def fst {α : Type} [Inhabited α] : ContractResult α → α
  | success a _ => a
  | revert _ _ => default

-- On revert, returns the state carried in the `ContractResult`.
-- When results are produced via `Contract.run`, this is always the original
-- pre-call snapshot (rollback-by-construction; see issue #254).
@[expose] def snd {α : Type} : ContractResult α → ContractState
  | success _ s => s
  | revert _ s => s

-- Reduction rules for projections applied to constructors.
-- These ensure that when simp produces `ContractResult.success ...`, further
-- `.fst`/`.snd` applications are automatically reduced.
@[simp] theorem fst_success [Inhabited α] (a : α) (s : ContractState) :
  (ContractResult.success a s).fst = a := rfl

@[simp] theorem snd_success (a : α) (s : ContractState) :
  (ContractResult.success a s).snd = s := rfl

@[simp] theorem snd_revert (msg : Verity.Core.RevertPayload) (s : ContractState) :
  (ContractResult.revert (α := α) msg s).snd = s := rfl

end ContractResult

-- The contract monad with explicit success/failure
abbrev Contract (α : Type) := ContractState → ContractResult α

-- Monad operations for Contract
@[expose] def pure {α : Type} (a : α) : Contract α :=
  fun s => ContractResult.success a s

@[expose] def bind {α β : Type} (ma : Contract α) (f : α → Contract β) : Contract β :=
  fun s => match ma s with
    | ContractResult.success a s' => f a s'
    | ContractResult.revert msg s' => ContractResult.revert msg s'

-- Convenience: run a Contract with EVM-like revert semantics.
-- Any revert is normalized to the pre-call snapshot `s`.
@[expose] def Contract.run {α : Type} (c : Contract α) (s : ContractState) : ContractResult α :=
  match c s with
  | ContractResult.success a s' => ContractResult.success a s'
  | ContractResult.revert msg _ => ContractResult.revert msg s

/-- Execute `attempt` with per-call rollback semantics and, on revert, run
`handler` from the original pre-call snapshot, whose EIP-211 buffer holds the
revert payload's bytes (`withCaughtRevert`). Successful attempts keep their
post-state and do not invoke the handler. -/
def Contract.tryCatch {α : Type} (attempt : Contract α)
    (handler : Verity.Core.RevertPayload → Contract Unit) :
    Contract Unit :=
  fun s =>
    match Contract.run attempt s with
    | ContractResult.success _ s' => ContractResult.success () s'
    | ContractResult.revert msg rollback => handler msg (rollback.withCaughtRevert msg)

/-- Modeled try/catch over a hop (`selfCall` or a callee body). The attempt
    runs with `Contract.run` snapshot rollback. On revert the handler starts
    at that snapshot, with the payload's bytes in the EIP-211 buffer
    (`withCaughtRevert`). A revert inside `onSuccess` is **not** caught and
    propagates with that continuation's state. The handler receives the
    attempt's revert payload (`tryCall … catch err => …` binds it). -/
def Contract.tryWith {α : Type} (attempt : Contract α)
    (onSuccess : α → Contract Unit) (onFailure : Verity.Core.RevertPayload → Contract Unit) :
    Contract Unit :=
  fun s =>
    match Contract.run attempt s with
    | ContractResult.success v s' => onSuccess v s'
    | ContractResult.revert msg rollback => onFailure msg (rollback.withCaughtRevert msg)

/-- CALL-shaped same-contract hop (`this.f(...)`). Installs a new frame with
    `sender := thisAddress`, `msgValue := 0`, and empty returndata. Success
    commits callee storage and pops the frame (caller `sender`/`this`/`msgValue`
    restored). Revert restores the pre-call snapshot so an enclosing try/catch
    can handle it. Distinct from DELEGATECALL (`selfDelegateEntry`). -/
def Contract.selfCall {α : Type} (body : Contract α) : Contract α := fun s =>
  let snapSender := s.sender
  let snapThis := s.thisAddress
  let snapValue := s.msgValue
  let entry : ContractState :=
    { s with sender := snapThis, msgValue := 0, returndata := [], rawReturndata := none }
  match body entry with
  | ContractResult.success v s' =>
      ContractResult.success v
        { s' with sender := snapSender, thisAddress := snapThis, msgValue := snapValue }
  | ContractResult.revert msg _ => ContractResult.revert msg s

/-- Distinct-address CALL-shaped hop in the single-`ContractState` executable
    plane. Scalar slots are namespaced via `StorageKey.contractSlot` and every
    other word-valued channel via `StorageKey.scoped` (`storageArray` stays
    global); success
    commits the callee world and restores caller context; revert restores the
    pre-call snapshot. Same-address hops reuse `selfCall`. -/
def Contract.hopCall {α : Type} (callee : Address) (body : Contract α) : Contract α :=
  fun s =>
    if s.thisAddress = callee then Contract.selfCall body s
    else
      match body (s.enterHop s.thisAddress callee) with
      | ContractResult.success v s' =>
          ContractResult.success v (s.exitHop s' s.thisAddress callee)
      | ContractResult.revert msg _ => ContractResult.revert msg s

/-- View hop: run the callee body, then discard its storage writes.
    Journal, events, and returndata still record the attempt. -/
def Contract.hopCallView {α : Type} (callee : Address) (body : Contract α) : Contract α :=
  fun s =>
    if s.thisAddress = callee then
      let entry : ContractState :=
        { s with sender := s.thisAddress, msgValue := 0, returndata := [], rawReturndata := none }
      match body entry with
      | ContractResult.success v s' =>
          ContractResult.success v
            { s with
              returndata := s'.returndata
              rawReturndata := s'.rawReturndata
              calls := s'.calls
              events := s'.events }
      | ContractResult.revert msg _ => ContractResult.revert msg s
    else
      match body (s.enterHop s.thisAddress callee) with
      | ContractResult.success v s' =>
          ContractResult.success v
            { s with
              returndata := s'.returndata
              rawReturndata := s'.rawReturndata
              calls := s'.calls
              events := s'.events }
      | ContractResult.revert msg _ => ContractResult.revert msg s

/-- Distinct-address hop: run the callee body at `enterHop` and commit via `exitHop`. -/
theorem Contract.hopCall_of_ne {α : Type} (callee : Address) (body : Contract α)
    (s : ContractState) (h : s.thisAddress ≠ callee) :
    Contract.hopCall callee body s =
      match body (s.enterHop s.thisAddress callee) with
      | ContractResult.success v s' =>
          ContractResult.success v (s.exitHop s' s.thisAddress callee)
      | ContractResult.revert msg _ => ContractResult.revert msg s := by
  unfold Contract.hopCall
  split
  · rename_i heq
    exact (h heq).elim
  · rfl

/-- Distinct-address view hop: run the body, keep caller storage. -/
theorem Contract.hopCallView_of_ne {α : Type} (callee : Address) (body : Contract α)
    (s : ContractState) (h : s.thisAddress ≠ callee) :
    Contract.hopCallView callee body s =
      match body (s.enterHop s.thisAddress callee) with
      | ContractResult.success v s' =>
          ContractResult.success v
            { s with
              returndata := s'.returndata
              rawReturndata := s'.rawReturndata
              calls := s'.calls
              events := s'.events }
      | ContractResult.revert msg _ => ContractResult.revert msg s := by
  unfold Contract.hopCallView
  split
  · rename_i heq
    exact (h heq).elim
  · rfl

set_option warning.simp.varHead false in
@[simp] theorem Contract.eq_of_run_success {α : Type} {c : Contract α} {s : ContractState}
    {a : α} {s' : ContractState} (h : c.run s = ContractResult.success a s') :
    c s = ContractResult.success a s' := by
  unfold Contract.run at h
  cases hcs : c s with
  | success a0 s0 =>
    simp [hcs] at h
    rcases h with ⟨ha, hs⟩
    subst ha
    subst hs
    rfl
  | revert msg s0 =>
    simp [hcs] at h

/-- A reverting prefix makes the whole bind revert to the pre-call snapshot. -/
theorem bind_run_revert {α β : Type} (ma : Contract α) (f : α → Contract β)
    (s : ContractState) (msg : Verity.Core.RevertPayload)
    (h : ma.run s = ContractResult.revert msg s) :
    (bind ma f).run s = ContractResult.revert msg s := by
  unfold Contract.run at h
  cases hma : ma s with
  | success _ _ =>
      simp [hma] at h
  | revert msg' _ =>
      simp [bind, Contract.run, hma] at h ⊢
      subst h
      rfl

/-- If `ma` succeeds without changing state, `run (bind ma f)` is `run (f a)`. -/
theorem bind_run_success {α β : Type} (ma : Contract α) (f : α → Contract β)
    (s : ContractState) (a : α)
    (h : ma.run s = ContractResult.success a s) :
    (bind ma f).run s = (f a).run s := by
  unfold Contract.run at h
  cases hma : ma s with
  | success a' s' =>
      simp [hma] at h
      rcases h with ⟨rfl, rfl⟩
      simp [bind, Contract.run, hma]
  | revert _ _ =>
      simp [hma] at h

@[simp] theorem pure_run (a : α) (state : ContractState) :
  (pure a : Contract α).run state = ContractResult.success a state := rfl

@[simp] theorem tryCatch_success_run
    (attempt : Contract α) (handler : Verity.Core.RevertPayload → Contract Unit) (state state' : ContractState)
    (value : α)
    (h : attempt.run state = ContractResult.success value state') :
    (Contract.tryCatch attempt handler).run state = ContractResult.success () state' := by
  unfold Contract.tryCatch Contract.run at *
  simp [h]

@[simp] theorem tryCatch_revert_run
    (attempt : Contract α) (handler : Verity.Core.RevertPayload → Contract Unit) (state : ContractState)
    (msg : Verity.Core.RevertPayload)
    (h : attempt.run state = ContractResult.revert msg state) :
    (Contract.tryCatch attempt handler).run state =
      Contract.run (fun _ => handler msg (state.withCaughtRevert msg)) state := by
  unfold Contract.tryCatch Contract.run at *
  simp [h]

/-- Caught failure runs the handler from the pre-call snapshot, with the payload
in the returndata buffer. -/
theorem caught_failure_starts_at_snapshot {α : Type}
    (attempt : Contract α) (onSuccess : α → Contract Unit)
    (onFailure : Verity.Core.RevertPayload → Contract Unit) (s : ContractState) (msg : Verity.Core.RevertPayload)
    (h : attempt.run s = ContractResult.revert msg s) :
    Contract.tryWith attempt onSuccess onFailure s = onFailure msg (s.withCaughtRevert msg) := by
  unfold Contract.tryWith
  rw [h]

/-- A revert inside the success continuation is not caught. -/
theorem success_body_failure_not_caught {α : Type}
    (attempt : Contract α) (onSuccess : α → Contract Unit)
    (onFailure : Verity.Core.RevertPayload → Contract Unit) (s s' s'' : ContractState)
    (v : α) (msg : Verity.Core.RevertPayload)
    (h : attempt.run s = ContractResult.success v s')
    (hfail : onSuccess v s' = ContractResult.revert msg s'') :
    Contract.tryWith attempt onSuccess onFailure s =
      ContractResult.revert msg s'' := by
  unfold Contract.tryWith
  rw [h]
  exact hfail

/-- Successful hop plus successful continuation commit the continuation state. -/
theorem try_success_commits {α : Type}
    (attempt : Contract α) (onSuccess : α → Contract Unit)
    (onFailure : Verity.Core.RevertPayload → Contract Unit) (s s' s'' : ContractState) (v : α)
    (h : attempt.run s = ContractResult.success v s')
    (hok : onSuccess v s' = ContractResult.success () s'') :
    Contract.tryWith attempt onSuccess onFailure s =
      ContractResult.success () s'' := by
  unfold Contract.tryWith
  rw [h]
  exact hok

-- Helper: check if result is success
@[expose] def ContractResult.isSuccess {α : Type} : ContractResult α → Bool
  | success _ _ => true
  | revert _ _ => false

-- Helper: extract value from success (unsafe, for testing)
def ContractResult.getValue? {α : Type} : ContractResult α → Option α
  | success a _ => some a
  | revert _ _ => none

-- Helper: extract state from result.
def ContractResult.getState {α : Type} : ContractResult α → ContractState
  | success _ s => s
  | revert _ s => s

-- Backward compatibility helpers for proofs (extracts from success case)
-- These helpers assume the contract succeeds and extract the result/state
namespace Contract

def runValue {α : Type} [Inhabited α] (c : Contract α) (s : ContractState) : α :=
  match c s with
  | ContractResult.success a _ => a
  | ContractResult.revert _ _ => default

@[expose] def runState {α : Type} (c : Contract α) (s : ContractState) : ContractState :=
  match c s with
  | ContractResult.success _ s' => s'
  | ContractResult.revert _ _ => s

@[simp] theorem runState_eq_snd_run {α : Type} (c : Contract α) (s : ContractState) :
    c.runState s = (c.run s).snd := by
  unfold Contract.runState Contract.run ContractResult.snd
  cases h : c s <;> simp

end Contract

-- Storage operations for Uint256 (routed through the canonical lens API)
@[expose] def getStorage (s : StorageSlot Uint256) : Contract Uint256 :=
  fun state => ContractResult.success (state.readSlot s.slot) state

@[expose] def setStorage (s : StorageSlot Uint256) (value : Uint256) : Contract Unit :=
  fun state => ContractResult.success () (state.writeSlot s.slot value)

@[expose] def getTransientStorage (s : StorageSlot Uint256) : Contract Uint256 :=
  fun state => ContractResult.success (state.readTransient s.slot) state

@[expose] def setTransientStorage (s : StorageSlot Uint256) (value : Uint256) : Contract Unit :=
  fun state => ContractResult.success () (state.writeTransient s.slot value)

def getPackedStorage (s : StorageSlot Uint256) (offset width : Nat) : Contract Uint256 :=
  fun state =>
    ContractResult.success
      ((state.readSlot s.slot).val / (2 ^ offset : Nat) % (2 ^ width : Nat)) state

def setPackedStorage (s : StorageSlot Uint256) (offset width : Nat) (value : Uint256) : Contract Unit :=
  fun state =>
    let current := (state.readSlot s.slot).val
    let updated := (current / (2 ^ (offset + width) : Nat) * (2 ^ (offset + width) : Nat) +
      current % (2 ^ offset : Nat) +
      (value.val % (2 ^ width : Nat)) * (2 ^ offset : Nat) : Nat)
    ContractResult.success () (state.writeSlot s.slot updated)

def getPackedTransientStorage (s : StorageSlot Uint256) (offset width : Nat) : Contract Uint256 :=
  fun state =>
    ContractResult.success
      ((state.readTransient s.slot).val / (2 ^ offset : Nat) % (2 ^ width : Nat)) state

def setPackedTransientStorage (s : StorageSlot Uint256) (offset width : Nat)
    (value : Uint256) : Contract Unit :=
  fun state =>
    let current := (state.readTransient s.slot).val
    let updated := (current / (2 ^ (offset + width) : Nat) * (2 ^ (offset + width) : Nat) +
      current % (2 ^ offset : Nat) +
      (value.val % (2 ^ width : Nat)) * (2 ^ offset : Nat) : Nat)
    ContractResult.success () (state.writeTransient s.slot updated)

@[simp] theorem getStorage_run (s : StorageSlot Uint256) (state : ContractState) :
  (getStorage s).run state = ContractResult.success (state.storage s.slot) state := rfl

@[simp] theorem getStorage_run_snd (s : StorageSlot Uint256) (state : ContractState) :
  ((getStorage s).run state).snd = state := rfl

@[simp] theorem setStorage_run (s : StorageSlot Uint256) (value : Uint256) (state : ContractState) :
  (setStorage s value).run state = ContractResult.success () (state.writeSlot s.slot value) := rfl

@[simp] theorem getTransientStorage_run (s : StorageSlot Uint256) (state : ContractState) :
  (getTransientStorage s).run state = ContractResult.success (state.transientStorage s.slot) state := rfl

@[simp] theorem getTransientStorage_run_snd (s : StorageSlot Uint256) (state : ContractState) :
  ((getTransientStorage s).run state).snd = state := rfl

@[simp] theorem setTransientStorage_run (s : StorageSlot Uint256) (value : Uint256) (state : ContractState) :
  (setTransientStorage s value).run state = ContractResult.success () (state.writeTransient s.slot value) := rfl

-- Storage operations for Address (routed through the canonical lens API)
@[expose] def getStorageAddr (s : StorageSlot Address) : Contract Address :=
  fun state => ContractResult.success (state.readAddrSlot s.slot) state

@[expose] def setStorageAddr (s : StorageSlot Address) (value : Address) : Contract Unit :=
  fun state => ContractResult.success () (state.writeAddrSlot s.slot value)

@[simp] theorem getStorageAddr_run (s : StorageSlot Address) (state : ContractState) :
  (getStorageAddr s).run state = ContractResult.success (state.storageAddr s.slot) state := rfl

@[simp] theorem getStorageAddr_run_snd (s : StorageSlot Address) (state : ContractState) :
  ((getStorageAddr s).run state).snd = state := rfl

@[simp] theorem setStorageAddr_run (s : StorageSlot Address) (value : Address) (state : ContractState) :
  (setStorageAddr s value).run state = ContractResult.success () (state.writeAddrSlot s.slot value) := rfl

-- Mapping operations (Address → Uint256), routed through the canonical lens API.
-- `setMapping` additionally tracks the key in `knownAddresses` (sum properties).
@[expose] def getMapping (s : StorageSlot (Address → Uint256)) (key : Address) : Contract Uint256 :=
  fun state => ContractResult.success (state.readMap s.slot key) state

@[expose] def setMapping (s : StorageSlot (Address → Uint256)) (key : Address) (value : Uint256) : Contract Unit :=
  fun state => ContractResult.success () { state.writeMap s.slot key value with
    knownAddresses := fun slot =>
      if slot == s.slot then
        (state.knownAddresses slot).insert key
      else
        state.knownAddresses slot
  }

@[simp] theorem getMapping_run (s : StorageSlot (Address → Uint256)) (key : Address) (state : ContractState) :
  (getMapping s key).run state = ContractResult.success (state.storageMap s.slot key) state := rfl

@[simp] theorem setMapping_run (s : StorageSlot (Address → Uint256)) (key : Address) (value : Uint256) (state : ContractState) :
  (setMapping s key value).run state = ContractResult.success () { state.writeMap s.slot key value with
    knownAddresses := fun slot =>
      if slot == s.slot then
        (state.knownAddresses slot).insert key
      else
        state.knownAddresses slot
  } := rfl

/-! ### Mapping reads and writes through a distinct-address hop (G14)

An ERC-20 `balanceOf(holder)` answered by a linked token body is a
`getMapping` run inside `Contract.hopCallView token`. The callee sees its own
mapping world (`enterHop` loads `.scoped token`), so the value read is the
token's parked entry `.scoped token (.map slot holder)`, and the caller's
storage is untouched. A committed mutating hop parks every plain non-slot
write of the callee back under `.scoped callee`. -/

/-- Successful distinct-address mutating hop: the result state is `exitHop`. -/
theorem Contract.hopCall_success_of_ne {α : Type} (callee : Address) (body : Contract α)
    (s s' : ContractState) (v : α) (h : s.thisAddress ≠ callee)
    (hbody : body (s.enterHop s.thisAddress callee) = ContractResult.success v s') :
    Contract.hopCall callee body s =
      ContractResult.success v (s.exitHop s' s.thisAddress callee) := by
  rw [Contract.hopCall_of_ne callee body s h, hbody]

/-- After a successful distinct-address hop, the callee's parked word for any
plain non-slot key (`.map`, `.map2`, `.mapUint`, `.mapChain`, `.addr`, ...) is
the value that key had at the end of the callee body. -/
theorem Contract.hopCall_scoped_callee {α : Type} (callee : Address) (body : Contract α)
    (s s' : ContractState) (v : α) (h : s.thisAddress ≠ callee)
    (hbody : body (s.enterHop s.thisAddress callee) = ContractResult.success v s')
    (k : StorageKey) (hk : k.isPlainNonSlot = true) :
    ((Contract.hopCall callee body s).getState).storageWords (.scoped callee.toNat k) =
      s'.storageWords k := by
  rw [Contract.hopCall_success_of_ne callee body s s' v h hbody]
  exact ContractState.exitHop_scoped_callee s s' s.thisAddress callee k hk

/-- `balanceOf`-shaped view hop: reading `slot[key]` inside
`hopCallView callee` returns the callee's parked mapping entry and leaves the
caller's state unchanged except for the cleared returndata buffers. -/
theorem Contract.hopCallView_getMapping (callee : Address)
    (slot : StorageSlot (Address → Uint256)) (key : Address)
    (s : ContractState) (h : s.thisAddress ≠ callee) :
    Contract.hopCallView callee (getMapping slot key) s =
      ContractResult.success (s.storageWords (.scoped callee.toNat (.map slot.slot key)))
        { s with returndata := [], rawReturndata := none } := by
  rw [Contract.hopCallView_of_ne callee _ s h]
  rfl

-- Typed address-valued mapping helpers on top of the word-backed storage model.
@[expose] def getMappingAddr (s : StorageSlot (Address → Uint256)) (key : Address) : Contract Address :=
  fun state => ContractResult.success (wordToAddress (state.readMap s.slot key)) state

@[expose] def setMappingAddr (s : StorageSlot (Address → Uint256)) (key value : Address) : Contract Unit :=
  setMapping s key (addressToWord value)

@[simp] theorem getMappingAddr_run (s : StorageSlot (Address → Uint256)) (key : Address)
    (state : ContractState) :
  (getMappingAddr s key).run state =
    ContractResult.success (wordToAddress (state.storageMap s.slot key)) state := rfl

@[simp] theorem setMappingAddr_run (s : StorageSlot (Address → Uint256)) (key value : Address)
    (state : ContractState) :
  (setMappingAddr s key value).run state =
    (setMapping s key (addressToWord value)).run state := rfl

-- Double mapping operations (Address → Address → Uint256) (#154)
@[expose] def getMapping2 (s : StorageSlot (Address → Address → Uint256)) (key1 key2 : Address) : Contract Uint256 :=
  fun state => ContractResult.success (state.readMap2 s.slot key1 key2) state

/-- Same as `hopCallView_getMapping` for the `getMapping2` (allowance) channel. -/
theorem Contract.hopCallView_getMapping2 (callee : Address)
    (slot : StorageSlot (Address → Address → Uint256)) (key1 key2 : Address)
    (s : ContractState) (h : s.thisAddress ≠ callee) :
    Contract.hopCallView callee (getMapping2 slot key1 key2) s =
      ContractResult.success
        (s.storageWords (.scoped callee.toNat (.map2 slot.slot key1 key2)))
        { s with returndata := [], rawReturndata := none } := by
  rw [Contract.hopCallView_of_ne callee _ s h]
  rfl

@[expose] def setMapping2 (s : StorageSlot (Address → Address → Uint256)) (key1 key2 : Address) (value : Uint256) : Contract Unit :=
  fun state => ContractResult.success () (state.writeMap2 s.slot key1 key2 value)

-- Full-result simp lemmas for double mappings
@[simp] theorem getMapping2_run (s : StorageSlot (Address → Address → Uint256)) (key1 key2 : Address) (state : ContractState) :
  (getMapping2 s key1 key2).run state = ContractResult.success (state.storageMap2 s.slot key1 key2) state := rfl

@[simp] theorem setMapping2_run (s : StorageSlot (Address → Address → Uint256)) (key1 key2 : Address) (value : Uint256) (state : ContractState) :
  (setMapping2 s key1 key2 value).run state = ContractResult.success ()
    (state.writeMap2 s.slot key1 key2 value) := rfl

-- Uint256-keyed mapping operations (#154)
@[expose] def getMappingUint (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) : Contract Uint256 :=
  fun state => ContractResult.success (state.readMapUint s.slot key) state

@[expose] def setMappingUint (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) (value : Uint256) : Contract Unit :=
  fun state => ContractResult.success () (state.writeMapUint s.slot key value)

-- Full-result simp lemmas for uint mappings
@[simp] theorem getMappingUint_run (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) (state : ContractState) :
  (getMappingUint s key).run state = ContractResult.success (state.storageMapUint s.slot key) state := rfl

@[simp] theorem setMappingUint_run (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) (value : Uint256) (state : ContractState) :
  (setMappingUint s key value).run state = ContractResult.success ()
    (state.writeMapUint s.slot key value) := rfl

@[expose] def getMappingUintAddr (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) : Contract Address :=
  fun state => ContractResult.success (wordToAddress (state.readMapUint s.slot key)) state

@[expose] def setMappingUintAddr (s : StorageSlot (Uint256 → Uint256)) (key : Uint256) (value : Address) :
    Contract Unit :=
  setMappingUint s key (addressToWord value)

@[simp] theorem getMappingUintAddr_run (s : StorageSlot (Uint256 → Uint256)) (key : Uint256)
    (state : ContractState) :
  (getMappingUintAddr s key).run state =
    ContractResult.success (wordToAddress (state.storageMapUint s.slot key)) state := rfl

@[simp] theorem setMappingUintAddr_run (s : StorageSlot (Uint256 → Uint256)) (key : Uint256)
    (value : Address) (state : ContractState) :
  (setMappingUintAddr s key value).run state =
    (setMappingUint s key (addressToWord value)).run state := rfl

/-! ### Typed StorageSlot Lens Read-After-Write and Interaction Lemmas -/

@[simp, storage_simps] theorem ContractState.readUint_writeSlot_same
    (s : ContractState) (slot : StorageSlot Uint256) (v : Uint256) :
    (s.writeSlot slot.slot v).readUint slot = v := by
  simp [ContractState.readUint]

@[simp, storage_simps] theorem ContractState.readUint_writeSlot_ne
    (s : ContractState) {slot slot' : StorageSlot Uint256}
    (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    (s.writeSlot slot.slot v).readUint slot' = s.readUint slot' := by
  simp [ContractState.readUint, h]

@[simp, storage_simps] theorem ContractState.readUint_writeAddrSlot
    (s : ContractState) (n : Nat) (v : Address) (slot : StorageSlot Uint256) :
    (s.writeAddrSlot n v).readUint slot = s.readUint slot := by
  simp [ContractState.readUint]

@[simp, storage_simps] theorem ContractState.readUint_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256) (slot : StorageSlot Uint256) :
    (s.writeMap n k v).readUint slot = s.readUint slot := by
  simp [ContractState.readUint]

@[simp, storage_simps] theorem ContractState.readUint_writeMap2
    (s : ContractState) (n : Nat) (k1 k2 : Address) (v : Uint256) (slot : StorageSlot Uint256) :
    (s.writeMap2 n k1 k2 v).readUint slot = s.readUint slot := by
  simp [ContractState.readUint, ContractState.storage, ContractState.writeMap2]

@[simp] theorem ContractState.readUint_set_knownAddresses
    (s : ContractState) (ka : Nat → FiniteAddressSet) (slot : StorageSlot Uint256) :
    ({ s with knownAddresses := ka } : ContractState).readUint slot = s.readUint slot := rfl

@[simp] theorem ContractState.readUint_set_events
    (s : ContractState) (e : List Event) (slot : StorageSlot Uint256) :
    ({ s with events := e } : ContractState).readUint slot = s.readUint slot := rfl

@[simp, storage_simps] theorem ContractState.readAddr_writeAddrSlot_same
    (s : ContractState) (slot : StorageSlot Address) (v : Address) :
    (s.writeAddrSlot slot.slot v).readAddr slot = v := by
  simp [ContractState.readAddr]

@[simp, storage_simps] theorem ContractState.readAddr_writeAddrSlot_ne
    (s : ContractState) {slot slot' : StorageSlot Address}
    (v : Address) (h : slot'.slot ≠ slot.slot) :
    (s.writeAddrSlot slot.slot v).readAddr slot' = s.readAddr slot' := by
  simp [ContractState.readAddr, h]

@[simp, storage_simps] theorem ContractState.readAddr_writeSlot
    (s : ContractState) (n : Nat) (v : Uint256) (slot : StorageSlot Address) :
    (s.writeSlot n v).readAddr slot = s.readAddr slot := by
  simp [ContractState.readAddr]

@[simp, storage_simps] theorem ContractState.readAddr_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256) (slot : StorageSlot Address) :
    (s.writeMap n k v).readAddr slot = s.readAddr slot := by
  simp [ContractState.readAddr]

@[simp, storage_simps] theorem ContractState.readAddr_writeMap2
    (s : ContractState) (n : Nat) (k1 k2 : Address) (v : Uint256) (slot : StorageSlot Address) :
    (s.writeMap2 n k1 k2 v).readAddr slot = s.readAddr slot := by
  simp [ContractState.readAddr]

@[simp] theorem ContractState.readAddr_set_knownAddresses
    (s : ContractState) (ka : Nat → FiniteAddressSet) (slot : StorageSlot Address) :
    ({ s with knownAddresses := ka } : ContractState).readAddr slot = s.readAddr slot := rfl

@[simp] theorem ContractState.readAddr_set_events
    (s : ContractState) (e : List Event) (slot : StorageSlot Address) :
    ({ s with events := e } : ContractState).readAddr slot = s.readAddr slot := rfl

@[simp, storage_simps] theorem ContractState.readMap_writeMap_same_slot
    (s : ContractState) (slot : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256) :
    (s.writeMap slot.slot k v).readMap slot k = v := by
  simp [ContractState.readMap]

@[simp, storage_simps] theorem ContractState.readMap_writeMap_ne_slot
    (s : ContractState) {slot slot' : StorageSlot (Address → Uint256)}
    (k k' : Address) (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    (s.writeMap slot.slot k v).readMap slot' k' = s.readMap slot' k' := by
  simp [ContractState.readMap, ContractState.storageMap, ContractState.writeMap, h]

@[simp, storage_simps] theorem ContractState.readMap_writeMap_ne_key
    (s : ContractState) (slot : StorageSlot (Address → Uint256))
    {k k' : Address} (v : Uint256) (h : k' ≠ k) :
    (s.writeMap slot.slot k v).readMap slot k' = s.readMap slot k' := by
  simp [ContractState.readMap, h]

@[simp, storage_simps] theorem ContractState.readMap_writeSlot
    (s : ContractState) (n : Nat) (v : Uint256)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    (s.writeSlot n v).readMap slot k = s.readMap slot k := by
  simp [ContractState.readMap]

@[simp, storage_simps] theorem ContractState.readMap_writeAddrSlot
    (s : ContractState) (n : Nat) (v : Address)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    (s.writeAddrSlot n v).readMap slot k = s.readMap slot k := by
  simp [ContractState.readMap]

@[simp, storage_simps] theorem ContractState.readMap_writeMap2
    (s : ContractState) (n : Nat) (k1 k2 : Address) (v : Uint256)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    (s.writeMap2 n k1 k2 v).readMap slot k = s.readMap slot k := by
  simp [ContractState.readMap]

@[simp] theorem ContractState.readMap_set_knownAddresses
    (s : ContractState) (ka : Nat → FiniteAddressSet)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    ({ s with knownAddresses := ka } : ContractState).readMap slot k = s.readMap slot k := rfl

@[simp] theorem ContractState.readMap_set_events
    (s : ContractState) (e : List Event)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    ({ s with events := e } : ContractState).readMap slot k = s.readMap slot k := rfl

@[simp, storage_simps] theorem ContractState.readMap2_writeMap2_same_slot
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    (k1 k2 : Address) (v : Uint256) :
    (s.writeMap2 slot.slot k1 k2 v).readMap2 slot k1 k2 = v := by
  simp [ContractState.readMap2]

@[simp, storage_simps] theorem ContractState.readMap2_writeMap2_ne_slot
    (s : ContractState) {slot slot' : StorageSlot (Address → Address → Uint256)}
    (k1 k2 k1' k2' : Address) (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    (s.writeMap2 slot.slot k1 k2 v).readMap2 slot' k1' k2' = s.readMap2 slot' k1' k2' := by
  simp [ContractState.readMap2, ContractState.storageMap2, ContractState.writeMap2, h]

@[simp, storage_simps] theorem ContractState.readMap2_writeMap2_ne_key1
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    {k1 k1' : Address} (k2 k2' : Address) (v : Uint256) (h : k1' ≠ k1) :
    (s.writeMap2 slot.slot k1 k2 v).readMap2 slot k1' k2' = s.readMap2 slot k1' k2' := by
  simp [ContractState.readMap2, ContractState.storageMap2, ContractState.writeMap2, h]

@[simp, storage_simps] theorem ContractState.readMap2_writeMap2_ne_key2
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    (k1 : Address) {k2 k2' : Address} (v : Uint256) (h : k2' ≠ k2) :
    (s.writeMap2 slot.slot k1 k2 v).readMap2 slot k1 k2' = s.readMap2 slot k1 k2' := by
  simp [ContractState.readMap2, ContractState.storageMap2, ContractState.writeMap2, h]

@[simp, storage_simps] theorem ContractState.readMap2_writeSlot
    (s : ContractState) (n : Nat) (v : Uint256)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    (s.writeSlot n v).readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp [ContractState.readMap2]

@[simp, storage_simps] theorem ContractState.readMap2_writeAddrSlot
    (s : ContractState) (n : Nat) (v : Address)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    (s.writeAddrSlot n v).readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp [ContractState.readMap2]

@[simp, storage_simps] theorem ContractState.readMap2_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    (s.writeMap n k v).readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp [ContractState.readMap2]

@[simp] theorem ContractState.readMap2_set_knownAddresses
    (s : ContractState) (ka : Nat → FiniteAddressSet)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    ({ s with knownAddresses := ka } : ContractState).readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := rfl

@[simp] theorem ContractState.readMap2_set_events
    (s : ContractState) (e : List Event)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    ({ s with events := e } : ContractState).readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := rfl

@[simp] theorem ContractState.readUint_mk_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256)
    (storageArray : Nat → List Uint256)
    (sender thisAddress txOrigin : Address)
    (msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice calldataSize : Uint256)
    (calldata : List Nat) (selector : Nat) (memory : Nat → Uint256)
    (byteMemory : Compiler.CompilationModel.DenoteMemory.Memory)
    (knownAddresses : Nat → FiniteAddressSet) (events : List Event)
    (calls : List ExternalCall) (codeSize : Nat → Uint256)
    (accountWorld : Verity.Core.AccountWorld) (returndata : List Nat)
    (rawReturndata rawReturn : Option (List UInt8)) (blockHashes : Nat → Option Uint256)
    (slot : StorageSlot Uint256) :
    (ContractState.mk (s.writeMap n k v).storageWords storageArray sender thisAddress txOrigin
      msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice
      calldataSize calldata selector memory byteMemory knownAddresses events calls
      codeSize accountWorld returndata rawReturndata rawReturn blockHashes).readUint slot =
        s.readUint slot :=
  ContractState.readUint_writeMap s n k v slot

@[simp] theorem ContractState.readAddr_mk_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256)
    (storageArray : Nat → List Uint256)
    (sender thisAddress txOrigin : Address)
    (msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice calldataSize : Uint256)
    (calldata : List Nat) (selector : Nat) (memory : Nat → Uint256)
    (byteMemory : Compiler.CompilationModel.DenoteMemory.Memory)
    (knownAddresses : Nat → FiniteAddressSet) (events : List Event)
    (calls : List ExternalCall) (codeSize : Nat → Uint256)
    (accountWorld : Verity.Core.AccountWorld) (returndata : List Nat)
    (rawReturndata rawReturn : Option (List UInt8)) (blockHashes : Nat → Option Uint256)
    (slot : StorageSlot Address) :
    (ContractState.mk (s.writeMap n k v).storageWords storageArray sender thisAddress txOrigin
      msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice
      calldataSize calldata selector memory byteMemory knownAddresses events calls
      codeSize accountWorld returndata rawReturndata rawReturn blockHashes).readAddr slot =
        s.readAddr slot :=
  ContractState.readAddr_writeMap s n k v slot

@[simp] theorem ContractState.readMap_mk_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256)
    (storageArray : Nat → List Uint256)
    (sender thisAddress txOrigin : Address)
    (msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice calldataSize : Uint256)
    (calldata : List Nat) (selector : Nat) (memory : Nat → Uint256)
    (byteMemory : Compiler.CompilationModel.DenoteMemory.Memory)
    (knownAddresses : Nat → FiniteAddressSet) (events : List Event)
    (calls : List ExternalCall) (codeSize : Nat → Uint256)
    (accountWorld : Verity.Core.AccountWorld) (returndata : List Nat)
    (rawReturndata rawReturn : Option (List UInt8)) (blockHashes : Nat → Option Uint256)
    (slot : StorageSlot (Address → Uint256)) (k' : Address) :
    (ContractState.mk (s.writeMap n k v).storageWords storageArray sender thisAddress txOrigin
      msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice
      calldataSize calldata selector memory byteMemory knownAddresses events calls
      codeSize accountWorld returndata rawReturndata rawReturn blockHashes).readMap slot k' =
        (s.writeMap n k v).readMap slot k' := rfl

@[simp] theorem ContractState.readMap2_mk_writeMap
    (s : ContractState) (n : Nat) (k : Address) (v : Uint256)
    (storageArray : Nat → List Uint256)
    (sender thisAddress txOrigin : Address)
    (msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice calldataSize : Uint256)
    (calldata : List Nat) (selector : Nat) (memory : Nat → Uint256)
    (byteMemory : Compiler.CompilationModel.DenoteMemory.Memory)
    (knownAddresses : Nat → FiniteAddressSet) (events : List Event)
    (calls : List ExternalCall) (codeSize : Nat → Uint256)
    (accountWorld : Verity.Core.AccountWorld) (returndata : List Nat)
    (rawReturndata rawReturn : Option (List UInt8)) (blockHashes : Nat → Option Uint256)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    (ContractState.mk (s.writeMap n k v).storageWords storageArray sender thisAddress txOrigin
      msgValue selfBalance blockTimestamp blockNumber chainId blobBaseFee baseFee gasPrice
      calldataSize calldata selector memory byteMemory knownAddresses events calls
      codeSize accountWorld returndata rawReturndata rawReturn blockHashes).readMap2 slot k1 k2 =
        s.readMap2 slot k1 k2 :=
  ContractState.readMap2_writeMap s n k v slot k1 k2

@[simp] theorem readUint_setStorage_same
    (s : ContractState) (slot : StorageSlot Uint256) (v : Uint256) :
    ((setStorage slot v).run s).snd.readUint slot = v := by
  simp

@[simp] theorem readUint_setStorage_ne
    (s : ContractState) {slot slot' : StorageSlot Uint256}
    (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    ((setStorage slot v).run s).snd.readUint slot' = s.readUint slot' := by
  simp [h]

@[simp] theorem readAddr_setStorageAddr_same
    (s : ContractState) (slot : StorageSlot Address) (v : Address) :
    ((setStorageAddr slot v).run s).snd.readAddr slot = v := by
  simp

@[simp] theorem readAddr_setStorageAddr_ne
    (s : ContractState) {slot slot' : StorageSlot Address}
    (v : Address) (h : slot'.slot ≠ slot.slot) :
    ((setStorageAddr slot v).run s).snd.readAddr slot' = s.readAddr slot' := by
  simp [h]

@[simp] theorem readMap_setMapping_same
    (s : ContractState) (slot : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256) :
    ((setMapping slot k v).run s).snd.readMap slot k = v := by
  simp

@[simp] theorem readMap_setMapping_ne_slot
    (s : ContractState) {slot slot' : StorageSlot (Address → Uint256)}
    (k k' : Address) (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    ((setMapping slot k v).run s).snd.readMap slot' k' = s.readMap slot' k' := by
  simp [h]

@[simp] theorem readMap_setMapping_ne_key
    (s : ContractState) (slot : StorageSlot (Address → Uint256))
    {k k' : Address} (v : Uint256) (h : k' ≠ k) :
    ((setMapping slot k v).run s).snd.readMap slot k' = s.readMap slot k' := by
  simp [h]

@[simp] theorem readMap2_setMapping2_same
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    (k1 k2 : Address) (v : Uint256) :
    ((setMapping2 slot k1 k2 v).run s).snd.readMap2 slot k1 k2 = v := by
  simp

@[simp] theorem readMap2_setMapping2_ne_slot
    (s : ContractState) {slot slot' : StorageSlot (Address → Address → Uint256)}
    (k1 k2 k1' k2' : Address) (v : Uint256) (h : slot'.slot ≠ slot.slot) :
    ((setMapping2 slot k1 k2 v).run s).snd.readMap2 slot' k1' k2' = s.readMap2 slot' k1' k2' := by
  simp [h]

@[simp] theorem readMap2_setMapping2_ne_key1
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    {k1 k1' : Address} (k2 k2' : Address) (v : Uint256) (h : k1' ≠ k1) :
    ((setMapping2 slot k1 k2 v).run s).snd.readMap2 slot k1' k2' = s.readMap2 slot k1' k2' := by
  simp [h]

@[simp] theorem readMap2_setMapping2_ne_key2
    (s : ContractState) (slot : StorageSlot (Address → Address → Uint256))
    (k1 : Address) {k2 k2' : Address} (v : Uint256) (h : k2' ≠ k2) :
    ((setMapping2 slot k1 k2 v).run s).snd.readMap2 slot k1 k2' = s.readMap2 slot k1 k2' := by
  simp [h]

@[simp] theorem readUint_setStorageAddr
    (s : ContractState) (slotAddr : StorageSlot Address) (v : Address)
    (slot : StorageSlot Uint256) :
    ((setStorageAddr slotAddr v).run s).snd.readUint slot = s.readUint slot := by
  simp

@[simp] theorem readUint_setMapping
    (s : ContractState) (slotMap : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256)
    (slot : StorageSlot Uint256) :
    ((setMapping slotMap k v).run s).snd.readUint slot = s.readUint slot := by
  simp

@[simp] theorem readUint_setMapping2
    (s : ContractState) (slotMap2 : StorageSlot (Address → Address → Uint256))
    (k1 k2 : Address) (v : Uint256) (slot : StorageSlot Uint256) :
    ((setMapping2 slotMap2 k1 k2 v).run s).snd.readUint slot = s.readUint slot := by
  simp

@[simp] theorem readAddr_setStorage
    (s : ContractState) (slotUint : StorageSlot Uint256) (v : Uint256)
    (slot : StorageSlot Address) :
    ((setStorage slotUint v).run s).snd.readAddr slot = s.readAddr slot := by
  simp

@[simp] theorem readAddr_setMapping
    (s : ContractState) (slotMap : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256)
    (slot : StorageSlot Address) :
    ((setMapping slotMap k v).run s).snd.readAddr slot = s.readAddr slot := by
  simp

@[simp] theorem readAddr_setMapping2
    (s : ContractState) (slotMap2 : StorageSlot (Address → Address → Uint256))
    (k1 k2 : Address) (v : Uint256) (slot : StorageSlot Address) :
    ((setMapping2 slotMap2 k1 k2 v).run s).snd.readAddr slot = s.readAddr slot := by
  simp

@[simp] theorem readMap_setStorage
    (s : ContractState) (slotUint : StorageSlot Uint256) (v : Uint256)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    ((setStorage slotUint v).run s).snd.readMap slot k = s.readMap slot k := by
  simp

@[simp] theorem readMap_setStorageAddr
    (s : ContractState) (slotAddr : StorageSlot Address) (v : Address)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    ((setStorageAddr slotAddr v).run s).snd.readMap slot k = s.readMap slot k := by
  simp

@[simp] theorem readMap_setMapping2
    (s : ContractState) (slotMap2 : StorageSlot (Address → Address → Uint256))
    (k1 k2 : Address) (v : Uint256)
    (slot : StorageSlot (Address → Uint256)) (k : Address) :
    ((setMapping2 slotMap2 k1 k2 v).run s).snd.readMap slot k = s.readMap slot k := by
  simp

@[simp] theorem readMap2_setStorage
    (s : ContractState) (slotUint : StorageSlot Uint256) (v : Uint256)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    ((setStorage slotUint v).run s).snd.readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp

@[simp] theorem readMap2_setStorageAddr
    (s : ContractState) (slotAddr : StorageSlot Address) (v : Address)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    ((setStorageAddr slotAddr v).run s).snd.readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp

@[simp] theorem readMap2_setMapping
    (s : ContractState) (slotMap : StorageSlot (Address → Uint256)) (k : Address) (v : Uint256)
    (slot : StorageSlot (Address → Address → Uint256)) (k1 k2 : Address) :
    ((setMapping slotMap k v).run s).snd.readMap2 slot k1 k2 = s.readMap2 slot k1 k2 := by
  simp

/-- Replace the element at an index, or `none` when the index is out of bounds.
    Public because the `setStorageArrayElement` equations below are stated through it. -/
def storageArraySetAt : List Uint256 → Nat → Uint256 → Option (List Uint256)
  | [], _, _ => none
  | _ :: rest, 0, value => some (value :: rest)
  | head :: rest, idx + 1, value => do
      let updatedRest ← storageArraySetAt rest idx value
      some (head :: updatedRest)

/-- Drop the last element, or `none` on the empty list.
    Public because the `popStorageArray` equations below are stated through it. -/
def storageArrayDropLast? : List Uint256 → Option (List Uint256)
  | [] => none
  | [_] => some []
  | head :: rest => do
      let updatedRest ← storageArrayDropLast? rest
      some (head :: updatedRest)

/-- The storage-array write helper is `List.set` within bounds and fails out of bounds. Public, so
code outside this file can discharge the hypotheses of `setStorageArrayElement_run_some` and
`setStorageArrayElement_run_none`. -/
theorem storageArraySetAt_eq (ws : List Uint256) (i : Nat) (v : Uint256) :
    storageArraySetAt ws i v = if i < ws.length then some (ws.set i v) else none := by
  induction ws generalizing i with
  | nil => simp [storageArraySetAt]
  | cons h t ih =>
    cases i with
    | zero => simp [storageArraySetAt]
    | succ i =>
      simp only [storageArraySetAt, ih, List.length_cons]
      by_cases hi : i < t.length <;> simp [hi, Bind.bind, Option.bind]

/-- The storage-array pop helper is `List.dropLast` on a non-empty array and fails on an empty
one. Public, for the hypotheses of `popStorageArray_run_some` and `popStorageArray_run_none`. -/
theorem storageArrayDropLast?_eq (ws : List Uint256) :
    storageArrayDropLast? ws = if ws = [] then none else some ws.dropLast := by
  induction ws with
  | nil => simp [storageArrayDropLast?]
  | cons h t ih =>
    cases t with
    | nil => simp [storageArrayDropLast?]
    | cons h2 t2 =>
      simp only [storageArrayDropLast?] at ih ⊢
      simp [ih, Bind.bind, Option.bind]

class StorageArrayElem (α : Type) where
  toWord : α → Uint256
  fromWord : Uint256 → α

instance : StorageArrayElem Uint256 where
  toWord value := value
  fromWord value := value

instance : StorageArrayElem Address where
  toWord value := addressToWord value
  fromWord value := wordToAddress value

instance : StorageArrayElem Bool where
  toWord value := boolToWord value
  fromWord value := value != 0

instance : StorageArrayElem (UIntN bits) where
  toWord value := Verity.Core.UIntN.toUint256 value
  fromWord value := Verity.Core.UIntN.ofUint256 bits value

-- Storage dynamic-array operations (#1571), routed through the canonical lens API
@[expose] def getStorageArrayLength {α : Type} (s : StorageSlot (List α)) : Contract Uint256 :=
  fun state => ContractResult.success (((state.readArray s.slot).length : Nat) : Uint256) state

def getStorageArrayElement {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (index : Uint256) : Contract α :=
  fun state =>
    match (state.readArray s.slot)[index.val]? with
    | some value => ContractResult.success (StorageArrayElem.fromWord value) state
    | none => ContractResult.revert "Storage array index out of bounds" state

/-- Fixed-array source semantics: the declared length is authoritative and
    unmaterialized elements are Solidity's zero value. -/
def getFixedStorageArrayElement {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (size : Nat) (index : Uint256) : Contract α :=
  fun state =>
    if index.val < size then
      let value := (state.readArray s.slot)[index.val]?.getD 0
      ContractResult.success (StorageArrayElem.fromWord value) state
    else
      ContractResult.revert "Storage array index out of bounds" state

@[expose] def pushStorageArray {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (value : α) : Contract Unit :=
  fun state =>
    ContractResult.success ()
      (state.writeArray s.slot (state.readArray s.slot ++ [StorageArrayElem.toWord value]))

def popStorageArray {α : Type} (s : StorageSlot (List α)) : Contract Unit :=
  fun state =>
    match storageArrayDropLast? (state.readArray s.slot) with
    | some updated => ContractResult.success () (state.writeArray s.slot updated)
    | none => ContractResult.revert "Storage array pop on empty array" state

def setStorageArrayElement {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (index : Uint256) (value : α) : Contract Unit :=
  fun state =>
    match storageArraySetAt (state.readArray s.slot) index.val (StorageArrayElem.toWord value) with
    | some updated => ContractResult.success () (state.writeArray s.slot updated)
    | none => ContractResult.revert "Storage array index out of bounds" state

/-- Update a fixed array after materializing its zero-initialized extent. -/
def setFixedStorageArrayElement {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (size : Nat) (index : Uint256) (value : α) : Contract Unit :=
  fun state =>
    if index.val < size then
      let taken := (state.readArray s.slot).take size
      let materialized := taken ++ List.replicate (size - taken.length) 0
      match storageArraySetAt materialized index.val (StorageArrayElem.toWord value) with
      | some updated => ContractResult.success () (state.writeArray s.slot updated)
      | none => ContractResult.revert "Storage array index out of bounds" state
    else
      ContractResult.revert "Storage array index out of bounds" state

@[simp] theorem getStorageArrayLength_run {α : Type} (s : StorageSlot (List α)) (state : ContractState) :
  (getStorageArrayLength s).run state =
    ContractResult.success (((state.storageArray s.slot).length : Nat) : Uint256) state := rfl

@[simp] theorem getStorageArrayElement_run_some {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (index : Uint256)
    (state : ContractState) (value : Uint256)
    (h : (state.storageArray s.slot)[index.val]? = some value) :
    (getStorageArrayElement s index).run state =
      ContractResult.success (StorageArrayElem.fromWord value) state := by
  simp [Contract.run, getStorageArrayElement, ContractState.readArray, h]

@[simp] theorem getStorageArrayElement_run_none {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (index : Uint256)
    (state : ContractState)
    (h : (state.storageArray s.slot)[index.val]? = none) :
    (getStorageArrayElement s index).run state =
      ContractResult.revert "Storage array index out of bounds" state := by
  simp [Contract.run, getStorageArrayElement, ContractState.readArray, h]

@[simp] theorem pushStorageArray_run {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α)) (value : α)
    (state : ContractState) :
  (pushStorageArray s value).run state = ContractResult.success () { state with
    storageArray := fun slot =>
      if slot == s.slot then state.storageArray s.slot ++ [StorageArrayElem.toWord value]
      else state.storageArray slot
  } := rfl

@[simp] theorem popStorageArray_run_some {α : Type} (s : StorageSlot (List α)) (state : ContractState)
    (updated : List Uint256)
    (h : storageArrayDropLast? (state.storageArray s.slot) = some updated) :
    (popStorageArray s).run state = ContractResult.success () { state with
      storageArray := fun slot => if slot == s.slot then updated else state.storageArray slot
    } := by
  simp [Contract.run, popStorageArray, ContractState.readArray, ContractState.writeArray, h]

@[simp] theorem popStorageArray_run_none {α : Type} (s : StorageSlot (List α)) (state : ContractState)
    (h : storageArrayDropLast? (state.storageArray s.slot) = none) :
    (popStorageArray s).run state =
      ContractResult.revert "Storage array pop on empty array" state := by
  simp [Contract.run, popStorageArray, ContractState.readArray, h]

@[simp] theorem setStorageArrayElement_run_some {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α))
    (index : Uint256) (value : α) (state : ContractState) (updated : List Uint256)
    (h : storageArraySetAt (state.storageArray s.slot) index.val (StorageArrayElem.toWord value) = some updated) :
    (setStorageArrayElement s index value).run state = ContractResult.success () { state with
      storageArray := fun slot => if slot == s.slot then updated else state.storageArray slot
    } := by
  simp [Contract.run, setStorageArrayElement, ContractState.readArray, ContractState.writeArray, h]

@[simp] theorem setStorageArrayElement_run_none {α : Type} [StorageArrayElem α]
    (s : StorageSlot (List α))
    (index : Uint256) (value : α) (state : ContractState)
    (h : storageArraySetAt (state.storageArray s.slot) index.val (StorageArrayElem.toWord value) = none) :
    (setStorageArrayElement s index value).run state =
      ContractResult.revert "Storage array index out of bounds" state := by
  simp [Contract.run, setStorageArrayElement, ContractState.readArray, h]

-- Event emission (#153)
@[expose] def emitEvent (name : String) (args : List Uint256) (indexedArgs : List Uint256 := []) : Contract Unit :=
  fun state => ContractResult.success () { state with
    events := state.events ++ [{ name := name, args := args, indexedArgs := indexedArgs }]
  }

@[simp] theorem emitEvent_run (name : String) (args : List Uint256) (indexedArgs : List Uint256) (state : ContractState) :
  (emitEvent name args indexedArgs).run state = ContractResult.success () { state with
    events := state.events ++ [{ name := name, args := args, indexedArgs := indexedArgs }]
  } := rfl

-- Read-only context accessors
@[expose] def msgSender : Contract Address :=
  fun state => ContractResult.success state.sender state

@[expose] def contractAddress : Contract Address :=
  fun state => ContractResult.success state.thisAddress state

/-- `tx.origin` — the EOA at the root of the call chain.  Distinct
    from `msgSender`/`caller` when the call passes through a contract
    intermediary.  ERC-4337 v0.9's `nonReentrant` modifier uses
    `tx.origin == msg.sender` together with `extcodesize(msg.sender) ==
    0` to reject every contract caller. -/
@[expose] def txOrigin : Contract Address :=
  fun state => ContractResult.success state.txOrigin state

@[expose] def msgValue : Contract Uint256 :=
  fun state => ContractResult.success state.msgValue state

@[expose] def selfBalance : Contract Uint256 :=
  fun state => ContractResult.success state.selfBalance state

@[expose] def blockTimestamp : Contract Uint256 :=
  fun state => ContractResult.success state.blockTimestamp state

@[expose] def blockNumber : Contract Uint256 :=
  fun state => ContractResult.success state.blockNumber state

@[expose] protected def blobbasefee : Contract Uint256 :=
  fun state => ContractResult.success state.blobBaseFee state

@[expose] def baseFee : Contract Uint256 :=
  fun state => ContractResult.success state.baseFee state

@[expose] def gasPrice : Contract Uint256 :=
  fun state => ContractResult.success state.gasPrice state

@[expose] def chainid : Contract Uint256 :=
  fun state => ContractResult.success state.chainId state

@[simp] theorem msgSender_run (state : ContractState) :
  msgSender.run state = ContractResult.success state.sender state := rfl

@[simp] theorem contractAddress_run (state : ContractState) :
  contractAddress.run state = ContractResult.success state.thisAddress state := rfl

@[simp] theorem txOrigin_run (state : ContractState) :
  txOrigin.run state = ContractResult.success state.txOrigin state := rfl

@[simp] theorem msgValue_run (state : ContractState) :
  msgValue.run state = ContractResult.success state.msgValue state := rfl

@[simp] theorem selfBalance_run (state : ContractState) :
  selfBalance.run state = ContractResult.success state.selfBalance state := rfl

@[simp] theorem blockTimestamp_run (state : ContractState) :
  blockTimestamp.run state = ContractResult.success state.blockTimestamp state := rfl

@[simp] theorem blockNumber_run (state : ContractState) :
  blockNumber.run state = ContractResult.success state.blockNumber state := rfl

@[simp] theorem blobbasefee_run (state : ContractState) :
  Verity.blobbasefee.run state = ContractResult.success state.blobBaseFee state := rfl

@[simp] theorem baseFee_run (state : ContractState) :
  baseFee.run state = ContractResult.success state.baseFee state := rfl

@[simp] theorem gasPrice_run (state : ContractState) :
  gasPrice.run state = ContractResult.success state.gasPrice state := rfl

@[simp] theorem chainid_run (state : ContractState) :
  chainid.run state = ContractResult.success state.chainId state := rfl

-- Require guard (explicit failure on condition = false)
@[expose] def require (condition : Bool) (message : String) : Contract Unit :=
  fun s => if condition
           then ContractResult.success () s
           else ContractResult.revert (.errorString message) s

/-- Revert with an explicit payload (`Panic(uint256)`, a custom error, raw bytes). -/
@[expose] def revertWith {α : Type} (payload : Verity.Core.RevertPayload) : Contract α :=
  fun s => ContractResult.revert payload s

/-- `require` with an explicit revert payload. -/
@[expose] def requireWith (condition : Bool) (payload : Verity.Core.RevertPayload) : Contract Unit :=
  fun s => if condition
           then ContractResult.success () s
           else ContractResult.revert payload s

@[simp] theorem require_run (condition : Bool) (message : String) (s : ContractState) :
    (require condition message).run s =
      if condition then .success () s else .revert message s := by
  cases condition <;> rfl

@[simp] theorem getStorage_bind_require_run_snd (slot : StorageSlot Uint256)
    (condition : Uint256 → Bool) (message : String) (s : ContractState) :
    ((Verity.bind (getStorage slot) (fun value => require (condition value) message)).run s).snd = s := by
  by_cases h : condition (s.readSlot slot.slot) = true <;>
    simp [Verity.bind, getStorage, require, Contract.run, h]

/-- Reentrancy guard primitive.
Uses `lockSlot` as a mutex (`0` = unlocked, nonzero = locked), sets it before
running `body`, and clears it on both success and revert paths. -/
def nonReentrant (lockSlot : StorageSlot Uint256) (body : Contract α) : Contract α :=
  fun s =>
    if s.storage lockSlot.slot == 0 then
      let sLocked := (setStorage lockSlot 1).runState s
      match body sLocked with
      | ContractResult.success a s' =>
          ContractResult.success a ((setStorage lockSlot 0).runState s')
      | ContractResult.revert msg s' =>
          ContractResult.revert msg ((setStorage lockSlot 0).runState s')
    else
      ContractResult.revert "ReentrancyGuard: reentrant call" s

-- Simp lemmas for require
@[simp] theorem require_true (msg : String) (s : ContractState) :
  (require true msg).run s = ContractResult.success () s := rfl

@[simp] theorem require_false (msg : String) (s : ContractState) :
  (require false msg).run s = ContractResult.revert msg s := rfl

theorem require_succeeds (cond : Bool) (msg : String) (s : ContractState) :
  cond = true → (require cond msg).run s = ContractResult.success () s := by
  intro h; subst h; rfl

@[simp] theorem nonReentrant_locked_reverts
    (lockSlot : StorageSlot Uint256) (body : Contract α) (s : ContractState)
    (hLocked : s.storage lockSlot.slot ≠ 0) :
    (nonReentrant lockSlot body).run s =
      ContractResult.revert "ReentrancyGuard: reentrant call" s := by
  have hNe : (s.storage lockSlot.slot == 0) = false := by
    simp [hLocked]
  simp [Contract.run, nonReentrant, hNe]

/-- EIP-1153 transient-storage reentrancy guard primitive.

Uses the transient-storage slot at `lockOffset` as a mutex (`0` = unlocked,
nonzero = locked), sets it before running `body`, and clears it on both
success and revert paths. Mirrors OpenZeppelin's `ReentrancyGuardTransient`.

The transient-storage variant is preferred over storage-slot
`nonReentrant` for new contracts: it is automatically cleared at the end
of every transaction, eliminating the upgrade-related storage-layout
concerns of storage-slot guards. -/
def nonReentrantTransient (lockOffset : Uint256) (body : Contract α) : Contract α :=
  fun s =>
    if s.transientStorage (lockOffset : Nat) == 0 then
      let sLocked := s.writeTransient (lockOffset : Nat) 1
      match body sLocked with
      | ContractResult.success a s' =>
          ContractResult.success a (s'.writeTransient (lockOffset : Nat) 0)
      | ContractResult.revert msg s' =>
          ContractResult.revert msg (s'.writeTransient (lockOffset : Nat) 0)
    else
      ContractResult.revert "ReentrancyGuardTransient: reentrant call" s

@[simp] theorem nonReentrantTransient_locked_reverts
    (lockOffset : Uint256) (body : Contract α) (s : ContractState)
    (hLocked : s.transientStorage (lockOffset : Nat) ≠ 0) :
    (nonReentrantTransient lockOffset body).run s =
      ContractResult.revert "ReentrancyGuardTransient: reentrant call" s := by
  have hNe : (s.transientStorage (lockOffset : Nat) == 0) = false := by
    simp [hLocked]
  simp [Contract.run, nonReentrantTransient, hNe]

theorem nonReentrantTransient_revert_preserves_state
    (lockOffset : Uint256) (body : Contract α) (s : ContractState)
    (hLocked : s.transientStorage (lockOffset : Nat) ≠ 0) :
    ((nonReentrantTransient lockOffset body).run s).snd = s := by
  rw [nonReentrantTransient_locked_reverts lockOffset body s hLocked]
  rfl

-- Regression for #254: mutations before a revert do not leak through `run`.
theorem run_revert_rolls_back_storage (value : Uint256) (s : ContractState) :
  ((bind (setStorage ⟨0⟩ value) (fun _ => require false "revert")).run s) =
    ContractResult.revert "revert" s := by
  rfl

-- Monad instance for do-notation
instance : Monad Contract where
  pure := pure
  bind := bind

/-!
## Contract Monad Laws

The Contract monad satisfies all three monad laws, ensuring that do-notation
rewrites performed by Lean during elaboration preserve program semantics.
This eliminates a trust assumption noted in issue #146.
-/

-- Left identity: bind (pure a) f = f a
@[simp] theorem Contract.bind_pure_left (a : α) (f : α → Contract β) :
    bind (pure a) f = f a := rfl

-- Right identity: bind m pure = m
@[simp] theorem Contract.bind_pure_right (m : Contract α) :
    bind m pure = m := by
  funext s
  simp only [bind, pure]
  cases m s with
  | success a s' => rfl
  | revert msg s' => rfl

-- Associativity: bind (bind m f) g = bind m (fun x => bind (f x) g)
@[simp] theorem Contract.bind_assoc (m : Contract α) (f : α → Contract β) (g : β → Contract γ) :
    bind (bind m f) g = bind m (fun x => bind (f x) g) := by
  funext s
  simp only [bind]
  cases m s with
  | success a s' => rfl
  | revert msg s' => rfl

end Verity

end
