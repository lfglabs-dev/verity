import Contracts.Common

/-!
# Byte memory in generated proofs: elaboration budget

Regression check for the cost of the proofs `verity_contract` generates when a function
writes byte memory. The generated `_view_frame` theorem of a view compares its post-state
with its pre-state by unfolding; that comparison fails at the word view `memory`.
- `scratchHash` (internal view) and `domainHash` (view) hash EIP-712 style buffers built
  with aligned and unaligned `mstore`s: over the default `maxHeartbeats` while
  `installPhysicalMemory` was a record update (each write's fields are projections of the
  write below, so the comparison is exponential in the number of `mstore`s).
- `frameHash` (view) builds Safe's EIP-1271 call frame, ten `mstore`s: over the default
  `maxHeartbeats` while the view frame proof could unfold `wordValue` (the bytes of the
  word view, read through every write below).
- `checkFrames` is the shape of Safe's `checkNSignatures`: unaligned `mstore`s and a
  `calldatacopy` in one branch inside a `forEach`, then a `staticcall` on that frame.

The contract elaborates within the default `maxHeartbeats`.
-/

namespace Contracts.Smoke

open Contracts
open Verity hiding pure bind contractAddress chainid
open Verity.EVM.Uint256

verity_contract MemoryFrameElaborationSmoke where
  storage
    owners : Address → Uint256 := slot 0

  function internal view scratchHash ()
    local_obligations [scratch_hash := assumed "hashes a buffer built in free memory at mload 64"]
    : Bytes32 := do
    let c ← chainid
    let self ← contractAddress
    let p := mload 64
    -- abi.encode(typehash, chainid, this) in free memory
    mstore p 4660
    mstore (add p 32) c
    mstore (add p 64) (addressToWord self)
    let d := keccak256 p 96
    return d

  function view domainHash (h : Uint256)
    local_obligations [domain_hash := assumed "hashes a tag, ds and h built in free memory"]
    : Bytes32 := do
    let ds ← scratchHash
    let p := mload 64
    -- tag word, then ds and h at unaligned offsets
    mstore p 6401
    mstore (add p 2) ds
    mstore (add p 34) h
    let d := keccak256 p 66
    return d

  function view frameHash ()
    local_obligations [frame_hash := assumed "hashes a call frame built in free memory"]
    : Bytes32 := do
    let a ← chainid
    let self ← contractAddress
    let b := addressToWord self
    let p := mload 64
    -- selector-prefixed frame with unaligned words
    mstore p 4660
    mstore (add p 4) a
    mstore (add p 36) 192
    mstore (add p 68) 66
    mstore (add p 164) 0
    mstore (add p 100) 6401
    mstore (add p 102) b
    mstore (add p 134) a
    mstore (add p 196) b
    mstore (add p 228) 0
    let d := keccak256 p 260
    return d

  function reentrancy_trusted checkFrames (count : Uint256, base : Uint256, h : Uint256)
    local_obligations [frame_scratch := assumed "builds each call frame in free memory at mload 64",
      frame_call := assumed "the staticcall result is the adversary model's"]
    : Unit := do
    let mut last := 0
    forEach "i" count (do
      let pos := add base (mul 65 i)
      let r := calldataload pos
      let s := calldataload (add pos 32)
      let v := and (calldataload (add pos 33)) 255
      let mut current := 0
      if v == 0 then
        current := r
        let len := calldataload (add base s)
        let q := mload 64
        let padded := mul (div (add len 31) 32) 32
        -- selector-prefixed frame with unaligned words
        mstore q 7
        mstore (add q 4) 64
        mstore (add q 36) 192
        mstore (add q 68) 66
        mstore (add q 164) 0
        mstore (add q 100) h
        mstore (add q 102) s
        mstore (add q 134) r
        mstore (add q 196) len
        mstore (add q (add 196 padded)) 0
        calldatacopy (add q 228) (add base (add s 32)) len
        let ok := staticcall 0 current q (add 228 padded) 0 0
        require (ok == 1) "call failed"
      else
        current := r
      let known ← getMapping owners (wordToAddress current)
      require (current > last && known != 0) "unknown"
      last := current)

end Contracts.Smoke
