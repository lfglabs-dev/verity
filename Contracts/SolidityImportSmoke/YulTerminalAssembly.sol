// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Fixture exercising terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`):
// whole-scratch memory ownership below 0x1000, computed bounded offsets via `byte(and(x, 1), ...)`,
// `mstore8`, `calldatacopy` from `bytes calldata`, arbitrary-length `keccak256`, early `return(0, 32)`
// inside `if` and Yul helpers, and `revert(0, 0)` / `revert(0, 32)`.
contract YulTerminalAssemblyFixture {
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
            mstore8(0x80, 0xaa)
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
