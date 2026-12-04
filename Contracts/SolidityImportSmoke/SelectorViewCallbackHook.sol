// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Differential mock, compiled by solc only (never imported). `ReentrantCallbackHook` with one
// extra read-only view entry, so one account can answer a typed `view` call by `STATICCALL` with
// a multi-word tuple and a later `CALL` by calling its caller back. Slots 0..6 are the
// `ReentrantCallbackHook` layout and behave exactly as there (callback selector, argument count,
// arguments, flags, answered-call counter). Slot 7 holds the view selector (0: no view entry),
// slot 8 the view answer length (0..64), slots 9 and 10 the two view answer words.
//
// A value-free call whose first four calldata bytes equal a nonzero slot 7 is the view entry: it
// writes nothing (so `STATICCALL` gets it as well) and returns the first `slot 8` bytes of
// `(slot 9, slot 10)`, except when its first argument word equals this account's own address:
// then it returns the 64 bytes `(1, 0)`. So a callback that this account makes into its caller
// and that asks this account back through the view entry about itself is answered `(1, 0)`.
// Every other call is answered as by `ReentrantCallbackHook`.
contract SelectorViewCallbackHook {
    constructor(
        uint256 selector,
        uint256 argumentCount,
        uint256 arg0,
        uint256 arg1,
        uint256 arg2,
        uint256 flags,
        uint256 viewSelector,
        uint256 viewLength,
        uint256 viewWord0,
        uint256 viewWord1
    ) {
        require(selector < 2 ** 32 && argumentCount <= 3);
        require(viewSelector < 2 ** 32 && viewLength <= 64);
        assembly {
            sstore(0, selector)
            sstore(1, argumentCount)
            sstore(2, arg0)
            sstore(3, arg1)
            sstore(4, arg2)
            sstore(5, flags)
            sstore(7, viewSelector)
            sstore(8, viewLength)
            sstore(9, viewWord0)
            sstore(10, viewWord1)
        }
    }

    fallback() external {
        assembly {
            let viewSelector := sload(7)
            if and(iszero(iszero(viewSelector)), eq(shr(224, calldataload(0)), viewSelector)) {
                switch eq(calldataload(4), address())
                case 1 {
                    mstore(0, 1)
                    mstore(32, 0)
                    return(0, 64)
                }
                default {
                    mstore(0, sload(9))
                    mstore(32, sload(10))
                    return(0, sload(8))
                }
            }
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
            sstore(6, add(sload(6), 1))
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
