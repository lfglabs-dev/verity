// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

library CheckedOffsetMath {
    function add(uint256 a, uint256 b) internal pure returns (uint256) {
        uint256 c = a + b; require(c >= a); return c;
    }
}

/// Bounded Yul byte-buffer cursors (`let cur := add(buf, add(off, 0x20))`) with bounded `mload`
/// and `keccak256` over `bytes memory` payloads (via-IR and legacy).
contract YulBytesCursorLoadKeccak {
    using CheckedOffsetMath for uint256;
    function _revertBounds() internal pure { revert("OOB"); }

    function extractWordsAndHash(bytes memory buf, bytes32 offWord, uint256 minOff, address expected)
        external pure returns (bytes32 r, bytes32 sOut, uint256 qx, uint256 qy, bytes32 h, address maskedAddr, bool addrNeq, uint8 b0, uint8 b1)
    {
        bytes32 s = offWord;
        if (uint256(s) < minOff) _revertBounds();
        if (uint256(s).add(128) > buf.length) _revertBounds();
        /// @solidity memory-safe-assembly
        assembly {
            let cur := add(buf, add(s, 0x20))
            r := mload(cur)
            s := mload(add(cur, 0x20))
            qx := mload(add(cur, 0x40))
            qy := mload(add(cur, 0x60))
            h := keccak256(add(cur, 0x40), 0x40)
            maskedAddr := and(keccak256(add(cur, 0x40), 0x40), 0xffffffffffffffffffffffffffffffffffffffff)
            b0 := byte(0, mload(add(cur, 0x60)))
            b1 := shr(0xf8, mload(cur))
        }
        sOut = s; addrNeq = (maskedAddr != expected);
    }

    function commutedAndChained(bytes memory buf, uint256 off, uint256 len)
        external pure returns (bytes32 w1, bytes32 w2, bytes32 w3, bytes32 h1, bytes32 h2, bytes32 hFull, bytes32 hZero)
    {
        if (off + 64 > buf.length) revert("OOB");
        require(len <= 32);
        bytes32 hDirect;
        /// @solidity memory-safe-assembly
        assembly {
            let c1 := add(add(buf, 0x20), off)
            let c2 := add(add(buf, off), 0x20)
            let c3 := add(add(off, 0x20), buf)
            let c4 := add(c1, 0x20)
            w1 := mload(c1)
            w2 := mload(add(0x20, c2))
            w3 := mload(c4)
            h1 := keccak256(c3, 0x40)
            hDirect := keccak256(add(buf, add(off, 0x20)), 0x40)
            h2 := keccak256(add(0x20, c1), len)
            hFull := keccak256(add(buf, 0x20), mload(buf))
            hZero := keccak256(c1, 0)
        }
        require(h1 == hDirect);
    }

    function cursorSurvivesReassign(bytes memory a, bytes memory b, uint256 off)
        external pure returns (bytes32 w1, bytes32 w2, bytes32 h, uint256 newALen)
    {
        require(off + 64 <= a.length);
        require(off + 64 <= b.length);
        assembly {
            let cur := add(a, add(off, 0x20))
            a := b
            w1 := mload(cur)
            w2 := mload(add(cur, 0x20))
            h := keccak256(cur, 0x40)
        }
        newALen = a.length;
    }

    function dirtyAddressFromKeccak(bytes memory buf, bytes32 offWord, address expected)
        external pure returns (bool neq, bool eqv, address derived, bytes memory enc, bytes32 sOut)
    {
        bytes32 s = offWord;
        if (uint256(s).add(128) > buf.length) _revertBounds();
        address d;
        /// @solidity memory-safe-assembly
        assembly {
            let cur := add(buf, add(s, 0x20))
            s := mload(add(cur, 0x20))
            d := keccak256(add(cur, 0x40), 0x40)
        }
        neq = (d != expected); eqv = (d == expected); derived = d; enc = abi.encode(d); sOut = s;
    }
}
