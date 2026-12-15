// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Fixture exercising terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`):
// whole-scratch memory ownership below 0x1000, computed bounded offsets via `byte(and(x, 1), ...)`,
// `mstore8`, `calldatacopy` from `bytes calldata`, arbitrary-length `keccak256`, early `return(0, 32)`
// inside `if` and Yul helpers, and `revert(0, 0)` / `revert(0, 32)`.
contract YulTerminalAssemblyFixture {
    function nestedPair(uint256 value) external pure returns (uint256, uint256) {
        assembly {
            function finish(word) {
                mstore(0x80, word)
                mstore(0xa0, add(word, 1))
                if iszero(word) { revert(0x80, 64) }
                return(0x80, 64)
            }
            function outer(word) { finish(word) }
            outer(value)
            return(0, 64)
        }
    }

    function readFrame(uint256 value) external pure returns (uint256) {
        assembly {
            function readArgument() -> result {
                result := calldataload(4)
                if iszero(eq(shr(224, calldataload(0)), 0xa39e8da4)) { revert(0, 0) }
                if iszero(eq(calldatasize(), 36)) { revert(0, 0) }
            }
            mstore(0x80, readArgument())
            return(0x80, 32)
        }
    }

    function digestWord(uint256 value) external pure returns (uint256) {
        assembly {
            mstore(0x80, value)
            mstore(0xa0, keccak256(0x80, 32))
            return(0xa0, 32)
        }
    }

    function nestedReturn(uint256 value) external pure returns (uint256) {
        assembly {
            function finish(word) {
                mstore(0x80, word)
                return(0x80, 32)
            }
            function outer(word) {
                finish(word)
            }
            function single(_verity_arg_0) -> result {
                _verity_arg_0 := add(_verity_arg_0, 1)
                mstore(0x80, _verity_arg_0)
                return(0x80, 32)
            }
            function pair(word) -> first, second {
                mstore(0x80, add(word, 2))
                return(0x80, 32)
            }
            if eq(value, 1) { let answer := single(41) }
            if eq(value, 2) { let left, right := pair(40) }
            if value { outer(value) }
            mstore(0x80, 9)
            return(0x80, 32)
        }
    }

    function verifyLike(bytes32 pk, bytes32 msgHash, bytes calldata sig) external pure returns (bool) {
        assembly ("memory-safe") {
            function hashPair(a, b, flip) -> h {
                let off0 := byte(and(flip, 1), 0x283a000000000000000000000000000000000000000000000000000000000000)
                let off1 := byte(and(xor(flip, 1), 1), 0x283a000000000000000000000000000000000000000000000000000000000000)
                mstore(off0, a)
                mstore(off1, b)
                h := keccak256(0, 0x4c)
            }

            if iszero(eq(sig.length, 64)) {
                mstore(0, 0)
                return(0, 32)
            }

            // Overwrite 0x40 (free memory pointer) without restoration and write >= 0x80.
            mstore(0x00, pk)
            mstore(0x20, msgHash)
            mstore(0x40, sig.length)
            let b := and(byte(0, msgHash), 3)
            calldatacopy(sub(0x62, b), add(sig.offset, 4), 18)
            mstore8(sub(0x83, b), 0xaa)
            mstore(0xa0, hashPair(pk, msgHash, b))

            let digest := keccak256(0x60, 0x60)
            mstore(0, iszero(iszero(digest)))
            return(0, 32)
        }
    }

    function revertBounded(uint256 x) external pure returns (uint256) {
        assembly {
            if iszero(x) {
                revert(0, 0)
            }
            mstore(0x00, x)
            if eq(x, 1) {
                revert(0, 32)
            }
            return(0, 32)
        }
    }
}
