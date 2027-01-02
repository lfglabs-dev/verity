// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.9.0;

// Differential mock, compiled by solc only (never imported): `ReentrantCallbackHook` for
// value-bearing calls (`reentrant-value-callback-v1` in Denote). The fallback is payable, so a
// `CALL` with value reaches it; the callback it makes into its caller carries no value. Slot 0
// holds the callback selector, slot 1 the argument count (0..3), slots 2..4 the argument words,
// slot 5 the flags, and slot 6 counts the answered calls.
//
// Flags:
//   bit 0 (1): revert with no data after a successful callback (or inert call).
//   bit 1 (2): inert callee (skip calling back, still count the call, then return/revert).
//   bit 2 (4): read-only view responder (write no storage, return `arg0` as one 32-byte word).
//   bit 3 (8): consume all the gas it is given (`invalid()`): an exceptional halt with empty
//              return data.
//   bit 4 (16): return data: instead of empty success data (inert, or after a committed
//              callback), return `(flags >> 8) % 256` bytes whose `i`-th word is
//              `(flags >> 16) + i`; with bit 6 (64) each word is first shifted left by
//              128 bits, and with bit 5 (32) it is then complemented.
//   bit 7 (128): pay the caller: after counting the call, send slot 7 wei to the caller with
//              empty calldata (its `receive`) before calling back (or answering inertly); a
//              failed payment reverts with no data. Slot 7 is not a constructor argument: the
//              harness writes it and funds the account (`check_self_balance_order.py`).
//
// A failed callback is bubbled with its exact return data. Either revert rolls back the counter
// and everything the callback wrote.
contract ReentrantValueCallbackHook {
    constructor(
        uint256 selector,
        uint256 argumentCount,
        uint256 arg0,
        uint256 arg1,
        uint256 arg2,
        uint256 flags
    ) {
        require(selector < 2 ** 32 && argumentCount <= 3);
        assembly {
            sstore(0, selector)
            sstore(1, argumentCount)
            sstore(2, arg0)
            sstore(3, arg1)
            sstore(4, arg2)
            sstore(5, flags)
        }
    }

    fallback() external payable {
        assembly {
            let selector := sload(0)
            let argumentCount := sload(1)
            let arg0 := sload(2)
            let arg1 := sload(3)
            let arg2 := sload(4)
            let flags := sload(5)
            if and(flags, 4) {
                mstore(0, arg0)
                return(0, 32)
            }
            if and(flags, 8) { invalid() }
            sstore(6, add(sload(6), 1))
            if and(flags, 128) {
                if iszero(call(gas(), caller(), sload(7), 0, 0, 0, 0)) { revert(0, 0) }
            }
            if iszero(and(flags, 2)) {
                mstore(0, shl(224, selector))
                mstore(4, arg0)
                mstore(36, arg1)
                mstore(68, arg2)
                let ok := call(gas(), caller(), 0, 0, add(4, mul(32, argumentCount)), 0, 0)
                if iszero(ok) {
                    returndatacopy(0, 0, returndatasize())
                    revert(0, returndatasize())
                }
            }
            if and(flags, 1) { revert(0, 0) }
            if and(flags, 16) {
                let size := and(shr(8, flags), 0xff)
                let base := shr(16, flags)
                for { let i := 0 } lt(mul(i, 32), size) { i := add(i, 1) } {
                    let word := add(base, i)
                    if and(flags, 64) { word := shl(128, word) }
                    if and(flags, 32) { word := not(word) }
                    mstore(mul(i, 32), word)
                }
                return(0, size)
            }
            return(0, 0)
        }
    }
}
