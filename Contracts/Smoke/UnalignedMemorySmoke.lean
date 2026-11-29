import Contracts.Common
import Contracts.ProofKit

/-!
# Unaligned memory: the EDSL against the EVM byte layout

Executable regression checks that EDSL memory (`mstore`, `mloadLive`, `keccak256Live`,
`calldatacopyLive`, and the calldata of `evmStaticCallWords`) agrees with EVM memory when
writes and reads are not on one 32-byte grid. The reference (`RefMem`) is an explicit
byte array, independent of `ContractState.memory` and `ContractState.byteMemory`.

- `keccakTwoByteOverlap`: `mstore p a; mstore (p+2) b; keccak256(p, 66)` hashes
  `a[0..2] ‖ b ‖ 0x00 × 32`, the EIP-712 `0x1901 ‖ ds ‖ h` shape.
- `mloadStraddle`: `mload(p+4)` after `mstore p a; mstore (p+32) c` is `a[4..32] ‖ c[0..4]`.
- `eip1271Frame`: the selector-prefixed `isValidSignature(bytes,bytes)` frame of Safe's
  `checkNSignatures` (`v = 0`) reaches the callee as the EVM bytes.
- `calldataCut`: a call sends exactly `inSize` bytes, not the whole last word.
- `UnalignedMemorySmoke`: the same shapes as contract code, proved (`hashOverlap_is_keccak`)
  and run compiled against Solidity (`test/UnalignedMemorySmoke.t.sol`).
-/

namespace Contracts.Smoke.UnalignedMemory

open Contracts
open Verity hiding pure bind

/-- Reference EVM memory: one byte per address, zero past what is written. -/
abbrev RefMem := Array UInt8

/-- A fresh reference memory of `n` zero bytes. -/
def RefMem.zero (n : Nat) : RefMem := Array.replicate n 0

/-- Reference `MSTORE`: the 32 big-endian bytes of `value` at `offset..offset+32`. -/
def RefMem.mstore (memory : RefMem) (offset value : Nat) : RefMem :=
  (List.range 32).foldl
    (fun acc i => acc.set! (offset + i) (UInt8.ofNat (value / 256 ^ (31 - i))))
    memory

/-- Reference memory bytes `offset..offset+size`, zero past the end. -/
def RefMem.slice (memory : RefMem) (offset size : Nat) : List UInt8 :=
  (List.range size).map fun i => memory.getD (offset + i) 0

/-- Big-endian value of a byte list. -/
def beValue (bytes : List UInt8) : Nat :=
  bytes.foldl (fun acc byte => acc * 256 + byte.toNat) 0

/-- Reference `MLOAD`. -/
def RefMem.mload (memory : RefMem) (offset : Nat) : Nat :=
  beValue (memory.slice offset 32)

/-- Reference `KECCAK256` of `size` bytes at `offset`. -/
def RefMem.keccak (memory : RefMem) (offset size : Nat) : Nat :=
  KeccakEngine.byteArrayToNatBE
    (KeccakEngine.keccak256 ⟨(memory.slice offset size).toArray⟩)

/-- Reference `CALLDATACOPY` from the byte string `calldata` (zero past its end). -/
def RefMem.calldatacopy (memory : RefMem) (calldata : List UInt8)
    (dest source size : Nat) : RefMem :=
  (List.range size).foldl
    (fun acc i => acc.set! (dest + i) (calldata.getD (source + i) 0)) memory

/-- `size` bytes split into 32-byte big-endian words, the last zero-padded. -/
def wordsOf (bytes : List UInt8) : List Nat :=
  (List.range ((bytes.length + 31) / 32)).map fun i =>
    beValue ((List.range 32).map fun j => bytes.getD (32 * i + j) 0)

/-- Big-endian bytes of `value` in `width` bytes. -/
def beBytes (width value : Nat) : List UInt8 :=
  (List.range width).map fun i => UInt8.ofNat (value / 256 ^ (width - 1 - i))

/-- A word whose bytes are `base, base+1, …, base+31` (mod 256): every byte distinct. -/
def patternWord (base : Nat) : Nat :=
  beValue ((List.range 32).map fun i => UInt8.ofNat (base + i))

/-- The value and final state of a successful run. -/
def runOk {α : Type} (program : Contract α) (state : ContractState) :
    Option (α × ContractState) :=
  match program state with
  | .success value post => some (value, post)
  | .revert _ _ => none

/-- Free-memory pointer of every scenario. -/
def p : Nat := 128

def a : Nat := patternWord 0x01
def b : Nat := patternWord 0x41
def c : Nat := patternWord 0x81

/-! ## (a) Keccak over a two-byte overlap -/

/-- EDSL: `mstore p a; mstore (p+2) b; keccak256(p, 66)`. -/
def keccakTwoByteOverlap : Contract Uint256 := do
  Contracts.mstore (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat a)
  Contracts.mstore (Verity.Core.Uint256.ofNat (p + 2)) (Verity.Core.Uint256.ofNat b)
  keccak256Live (Verity.Core.Uint256.ofNat p) 66

/-- EVM: the same three instructions on byte memory. -/
def keccakTwoByteOverlapRef : Nat :=
  ((RefMem.zero 512).mstore p a |>.mstore (p + 2) b).keccak p 66

-- Instrument check: the reference hashes `a[0..2] ‖ b ‖ 0x00 × 32`.
#guard ((RefMem.zero 512).mstore p a |>.mstore (p + 2) b).slice p 66 ==
  (beBytes 32 a).take 2 ++ beBytes 32 b ++ List.replicate 32 0

-- Instrument check: on one 32-byte grid the EDSL and the reference already agree.
#guard (runOk (do
    Contracts.mstore (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat a)
    Contracts.mstore (Verity.Core.Uint256.ofNat (p + 32)) (Verity.Core.Uint256.ofNat b)
    keccak256Live (Verity.Core.Uint256.ofNat p) 64) defaultState).map (·.1.val) ==
  some (((RefMem.zero 512).mstore p a |>.mstore (p + 32) b).keccak p 64)

#guard (runOk keccakTwoByteOverlap defaultState).map (·.1.val) == some keccakTwoByteOverlapRef

/-! ## (b) `mload` straddling two words -/

/-- EDSL: `mstore p a; mstore (p+32) c; mload(p+4)`. -/
def mloadStraddle : Contract Uint256 := do
  Contracts.mstore (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat a)
  Contracts.mstore (Verity.Core.Uint256.ofNat (p + 32)) (Verity.Core.Uint256.ofNat c)
  mloadLive (Verity.Core.Uint256.ofNat (p + 4))

/-- EVM: `a[4..32] ‖ c[0..4]`. -/
def mloadStraddleRef : Nat :=
  ((RefMem.zero 512).mstore p a |>.mstore (p + 32) c).mload (p + 4)

#guard (runOk mloadStraddle defaultState).map (·.1.val) == some mloadStraddleRef

/-! ## (c) Safe's EIP-1271 `isValidSignature(bytes,bytes)` call frame -/

/-- `bytes4(0x20c13b0b)` left-aligned. -/
def eip1271Magic : Nat := 0x20c13b0b * 2 ^ 224
/-- `bytes2(0x1901)` left-aligned. -/
def eip712Prefix : Nat := 0x1901 * 2 ^ 240
def domainSeparator : Nat := patternWord 0xC0
def safeTxHash : Nat := patternWord 0xE0
/-- Contract-signature length (bytes), its padded length, and its calldata source. -/
def csLen : Nat := 65
def padded : Nat := (csLen + 31) / 32 * 32
def csSource : Nat := 36

/-- Caller calldata: selector and words, as `ContractState` holds them. -/
def callerSelector : Nat := 0x12345678
def callerWords : List Nat := [patternWord 0x10, patternWord 0x30, patternWord 0x50]

/-- The EVM calldata bytes of the caller: `bytes4(selector) ‖ words`. -/
def callerCalldataBytes : List UInt8 :=
  beBytes 4 callerSelector ++ callerWords.flatMap (beBytes 32)

/-- The caller state: fresh memory, calldata as above. -/
def callerState : ContractState :=
  { defaultState with
    selector := callerSelector, calldata := callerWords
    calldataSize := Verity.Core.Uint256.ofNat callerCalldataBytes.length }

/-- The frame's `(offset, value)` stores, in Safe's order. -/
def frameStores : List (Nat × Nat) :=
  [ (0, eip1271Magic), (4, 64), (36, 192), (68, 66), (164, 0), (100, eip712Prefix)
  , (102, domainSeparator), (134, safeTxHash), (196, csLen), (196 + padded, 0) ]

/-- Frame size: selector, two heads, two lengths, 66 + `csLen` padded bytes. -/
def frameSize : Nat := 228 + padded

/-- EDSL: build the frame at `p`, copy the contract signature, `staticcall`; returns the
calldata the callee received (the journal entry). -/
def eip1271Frame : Contract (List Nat) := do
  frameStores.forM fun (offset, value) =>
    Contracts.mstore (Verity.Core.Uint256.ofNat (p + offset)) (Verity.Core.Uint256.ofNat value)
  calldatacopyLive (Verity.Core.Uint256.ofNat (p + 228)) (Verity.Core.Uint256.ofNat csSource)
    (Verity.Core.Uint256.ofNat csLen)
  let _ ← evmStaticCallWords Compiler.CompilationModel.DenoteFunctionCalls.identityAdversary
    0 0x5afe (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat frameSize) 0 0
  fun state => .success ((state.calls.getLast?.map (·.calldata)).getD []) state

/-- EVM: the frame's bytes, split into the callee's calldata words. -/
def eip1271FrameRef : List Nat :=
  let built := frameStores.foldl (fun m (offset, value) => m.mstore (p + offset) value)
    (RefMem.zero 1024)
  let copied := built.calldatacopy callerCalldataBytes (p + 228) csSource csLen
  wordsOf (copied.slice p frameSize)

-- Instrument check: the reference frame carries `0x1901 ‖ ds ‖ h` as its first `bytes`.
#guard (frameStores.foldl (fun m (offset, value) => m.mstore (p + offset) value)
    (RefMem.zero 1024)).slice (p + 100) 66 ==
  beBytes 2 0x1901 ++ beBytes 32 domainSeparator ++ beBytes 32 safeTxHash

#guard (runOk eip1271Frame callerState).map (·.1) == some eip1271FrameRef

/-! ## (d) A call sends exactly `inSize` bytes -/

/-- EDSL: a full word at `p`, then a `staticcall` sending its first 4 bytes. -/
def calldataCut : Contract (List Nat) := do
  Contracts.mstore (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat a)
  let _ ← evmStaticCallWords Compiler.CompilationModel.DenoteFunctionCalls.identityAdversary
    0 0x5afe (Verity.Core.Uint256.ofNat p) 4 0 0
  fun state => .success ((state.calls.getLast?.map (·.calldata)).getD []) state

-- The callee sees `a`'s first 4 bytes, zero-padded, not the rest of the word.
#guard (runOk calldataCut defaultState).map (·.1) ==
  some (wordsOf (((RefMem.zero 512).mstore p a).slice p 4))

end Contracts.Smoke.UnalignedMemory

namespace Contracts.Smoke

open Contracts Contracts.ProofKit
open Verity hiding pure bind

-- Unaligned `mstore`, `mload` and `keccak256` in contract code
-- (`test/UnalignedMemorySmoke.t.sol` runs the compiled code against Solidity).
verity_contract UnalignedMemorySmoke where
  storage

  function hashOverlap (a : Uint256, b : Uint256) local_obligations [overlap_hash_scratch := assumed "writes a and b two bytes apart in scratch memory at 0 to hash 34 bytes"] : Uint256 := do
    mstore 0 a
    mstore 2 b
    let digest := keccak256 0 34
    return digest

  function loadStraddle (a : Uint256, c : Uint256) local_obligations [straddle_load_scratch := assumed "writes a and c to scratch memory at 0 and 32 and loads the word at 4"] : Uint256 := do
    mstore 0 a
    mstore 32 c
    let w := mload 4
    return w

/-- `hashOverlap a b` returns `keccak256(bytes2(a) ‖ b)`: the first two bytes of `a`, then `b`,
from any state. -/
theorem hashOverlap_is_keccak (a b : Uint256) (s : ContractState) :
    ∃ s', UnalignedMemorySmoke.hashOverlap a b s = .success (Verity.Core.Uint256.ofNat
      (keccakBytes ((toBE 32 a.val).take 2 ++ toBE 32 b.val))) s' := by
  unfold UnalignedMemorySmoke.hashOverlap
  rw [bind_step (mstore_eq _ _ _), bind_step (mstore_eq _ _ _), bind_step
    (keccak256Live_physical _ _ _
      (Compiler.CompilationModel.PhysicalMemory.writePhysicalMemoryValue_coherent _ _ _)
      (by decide))]
  rw [show (0 : Uint256).val = 0 from rfl, show (2 : Uint256).val = 2 from rfl,
    show (34 : Uint256).val = 34 from rfl]
  refine ⟨(s.writePhysicalMemoryValue 0 a).writePhysicalMemoryValue 2 b, ?_⟩
  have hslice : physicalSlice
      ((s.writePhysicalMemoryValue 0 a).writePhysicalMemoryValue 2 b) 0 34 =
      (toBE 32 a.val).take 2 ++ toBE 32 b.val := by
    rw [show (34 : Nat) = 2 + 32 from rfl, physicalSlice_add,
      physicalSlice_writePhysicalMemoryValue_at,
      physicalSlice_writePhysicalMemoryValue_outside _ _ _ _ _ (by omega),
      ← physicalSlice_take _ 0 2 30, physicalSlice_writePhysicalMemoryValue_at]
  rw [← hslice]
  rfl

end Contracts.Smoke
