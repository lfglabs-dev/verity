// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

library DigitText {
    function digitsAfterFirst(uint256 v) internal pure returns (uint256 r) {
        unchecked {
            if (v >= 10 ** 64) { v /= 10 ** 64; r += 64; }
            if (v >= 10 ** 32) { v /= 10 ** 32; r += 32; }
            if (v >= 10 ** 16) { v /= 10 ** 16; r += 16; }
            if (v >= 10 ** 8) { v /= 10 ** 8; r += 8; }
            if (v >= 10 ** 4) { v /= 10 ** 4; r += 4; }
            if (v >= 10 ** 2) { v /= 10 ** 2; r += 2; }
            if (v >= 10 ** 1) { r += 1; }
        }
    }

    function decimal(uint256 v) internal pure returns (string memory) {
        unchecked {
            uint256 length = digitsAfterFirst(v) + 1;
            string memory buffer = new string(length);
            uint256 ptr;
            assembly ("memory-safe") { ptr := add(buffer, add(32, length)) }
            while (true) {
                ptr--;
                assembly ("memory-safe") { mstore8(ptr, add(48, mod(v, 10))) }
                v /= 10;
                if (v == 0) break;
            }
            return buffer;
        }
    }
}

/// `mstore8` where the model tracks memory: the scratch words, words above `mload(0x40)` and the
/// payload of a byte buffer. Every root observes the written bytes with the words around them.
contract YulByteStore {
    function scratchLoad(uint256 a) external pure returns (uint256 r) {
        assembly {
            mstore(0, a)
            mstore8(31, 7)
            r := mload(0)
        }
    }

    function scratchHash(uint256 a) external pure returns (uint256 r) {
        assembly {
            mstore(0, a)
            mstore(32, a)
            mstore8(32, a)
            mstore8(63, 0x1ff)
            r := keccak256(0, 64)
        }
    }

    function scratchReturn(uint256 a) external pure returns (uint256) {
        assembly {
            mstore(0, a)
            mstore8(0, 0xab)
            return(0, 32)
        }
    }

    function scratchRevert(uint256 a) external pure {
        assembly {
            mstore8(0, a)
            mstore8(1, 2)
            mstore8(2, 3)
            mstore8(3, 4)
            revert(0, 4)
        }
    }

    function freeMemoryHash(uint256 a) external pure returns (bytes32 r) {
        assembly {
            let m := mload(0x40)
            mstore(m, a)
            mstore8(add(m, 5), a)
            mstore8(add(m, 32), 0xff)
            r := keccak256(m, 33)
        }
    }

    function arenaWords(uint256 a) external pure returns (uint256 r) {
        assembly {
            let p := mload(0x40)
            mstore(0x40, add(p, 0x40))
            mstore(p, a)
            mstore(add(p, 32), not(a))
            mstore8(add(p, 3), 0x5a)
            mstore8(add(p, 35), a)
            r := add(mload(p), mul(3, mload(add(p, 32))))
        }
    }

    function bufferEnds(uint256 a) external pure returns (bytes memory) {
        unchecked {
            uint256 n = 40;
            bytes memory b = new bytes(n);
            assembly {
                mstore8(add(b, 32), a)
                mstore8(add(b, 63), 5)
                mstore8(add(b, 64), 6)
                mstore8(add(b, 71), a)
            }
            return b;
        }
    }

    function decimalText(uint256 a) external pure returns (string memory) {
        return DigitText.decimal(a);
    }

    function decimalOffset(uint256 a) external pure returns (string memory) {
        return string.concat(DigitText.decimal((a & 0xffffffff) + 17), "/", DigitText.decimal(a >> 9));
    }

    /// The neighbours of `a`, wrapping at both ends of the word range.
    function decimalNeighbours(uint256 a) external pure returns (string memory) {
        unchecked {
            return string.concat(DigitText.decimal(a - 1), "<", DigitText.decimal(a + 1));
        }
    }

    function decimalNext(uint256 a) external pure returns (string memory) {
        return DigitText.decimal(a + 1);
    }

    /// Three unrelated digit counts.
    function decimalList(uint256 a) external pure returns (string memory) {
        unchecked {
            string memory x = DigitText.decimal(a);
            string memory y = DigitText.decimal(a * 3);
            return string.concat(x, ",", y, ",", DigitText.decimal(a ^ 0xffff));
        }
    }

    /// A different sum of `a` in every iteration: one pass over the body has to cover them all.
    function decimalSeries(uint256 a) external pure returns (uint256 r) {
        unchecked {
            for (uint256 i = 0; i < 24; i++) {
                r = r * 31 + uint256(keccak256(bytes(DigitText.decimal(a + i * i))));
            }
        }
    }
}
