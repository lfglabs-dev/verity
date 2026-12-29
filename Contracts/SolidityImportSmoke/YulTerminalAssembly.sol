// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// Fixture exercising terminal inline-assembly roots (`lowerTerminalAssemblyRoot?`):
// whole-scratch memory ownership below 0x1000, computed bounded offsets via `byte(and(x, 1), ...)`,
// `mstore8`, `calldatacopy` from `bytes calldata`, arbitrary-length `keccak256`, early `return(0, 32)`
// inside `if` and Yul helpers, `revert(0, 0)` / `revert(0, 32)`, and Yul helpers that halt the
// whole call with a multi-word `return` or `revert` from several helper frames down.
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

    // The memory `verifyLike` builds, observable: both digests are returned.
    function foldDigest(bytes32 a, bytes32 b, bytes calldata data) external pure returns (bytes32, bytes32) {
        assembly {
            function hashPair(x, y, flip) -> h {
                let off0 := byte(and(flip, 1), 0x283a000000000000000000000000000000000000000000000000000000000000)
                let off1 := byte(and(xor(flip, 1), 1), 0x283a000000000000000000000000000000000000000000000000000000000000)
                mstore(off0, x)
                mstore(off1, y)
                h := keccak256(0, 0x4c)
            }
            if iszero(eq(data.length, 64)) {
                mstore(0, data.length)
                revert(0, 0x20)
            }
            mstore(0x00, a)
            mstore(0x20, b)
            mstore(0x40, data.length)
            let k := and(byte(0, b), 3)
            calldatacopy(sub(0x62, k), add(data.offset, 4), 18)
            mstore8(0x80, 0xaa)
            mstore(0xa0, hashPair(a, b, k))
            mstore(0xe0, keccak256(0x60, 0x60))
            mstore(0x100, keccak256(0x3b, 0x47))
            return(0xe0, 0x40)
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

    // `finish` halts the call from two helper frames down, with a two-word `return` or `revert`;
    // for a small `x` the frames return and the root halts itself.
    function nestedHalt(uint256 x) external pure returns (uint256, uint256) {
        assembly {
            function finish(w) {
                mstore(0x80, w)
                mstore(0xa0, add(w, 1))
                if and(w, 1) { revert(0x80, 0x40) }
                return(0x80, 0x40)
            }
            function outer(w) {
                if gt(w, 9) { finish(w) }
            }
            outer(x)
            mstore(0x00, x)
            mstore(0x20, 7)
            return(0x00, 0x40)
        }
    }

    // The same through helpers whose results are assigned: a halt in `check` skips both assignments.
    // The root returns the last three words of the memory a terminal root may touch.
    function haltingValue(uint256 x) external pure returns (uint256, uint256, uint256) {
        assembly {
            function check(w) -> r {
                if lt(w, 3) { revert(0, 0) }
                if eq(w, 3) {
                    mstore(0x80, 101)
                    mstore(0xa0, 102)
                    mstore(0xc0, 103)
                    return(0x80, 0x60)
                }
                r := mul(w, 2)
            }
            function split(w) -> a, b {
                a := check(w)
                b := add(a, w)
            }
            let a, b := split(x)
            mstore(0x0fa0, a)
            mstore(0x0fc0, b)
            mstore(0x0fe0, x)
            return(0x0fa0, 0x60)
        }
    }

    // A helper that reassigns its parameter, called twice.
    function reassignedParameter(uint256 x) external pure returns (uint256) {
        assembly {
            function bump(w) -> r {
                w := add(w, 1)
                r := mul(w, w)
            }
            mstore(0x80, bump(add(bump(x), x)))
            return(0x80, 0x20)
        }
    }

    // Sixteen nested helper frames, the deepest chain the importer admits.
    function deepChain(uint256 x) external pure returns (uint256) {
        assembly {
            function link1(w) -> r { r := link2(add(w, 1)) }
            function link2(w) -> r { r := link3(add(w, 2)) }
            function link3(w) -> r { r := link4(add(w, 3)) }
            function link4(w) -> r { r := link5(add(w, 4)) }
            function link5(w) -> r { r := link6(add(w, 5)) }
            function link6(w) -> r { r := link7(add(w, 6)) }
            function link7(w) -> r { r := link8(add(w, 7)) }
            function link8(w) -> r { r := link9(add(w, 8)) }
            function link9(w) -> r { r := link10(add(w, 9)) }
            function link10(w) -> r { r := link11(add(w, 10)) }
            function link11(w) -> r { r := link12(add(w, 11)) }
            function link12(w) -> r { r := link13(add(w, 12)) }
            function link13(w) -> r { r := link14(add(w, 13)) }
            function link14(w) -> r { r := link15(add(w, 14)) }
            function link15(w) -> r { r := link16(add(w, 15)) }
            function link16(w) -> r { if eq(w, 127) { revert(0, 0) } r := mul(w, 3) }
            mstore(0x80, link1(x))
            return(0x80, 0x20)
        }
    }
}
