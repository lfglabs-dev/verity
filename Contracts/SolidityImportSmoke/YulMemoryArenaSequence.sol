// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Single-slot `SequenceFixture` for mutation testing of inline-assembly scratch memory arena (#3045).
contract SequenceFixture {
    uint256 stored;

    function _scratchStart() internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
        }
    }

    function _resetScratch(uint256 ptr) internal pure {
        assembly ("memory-safe") {
            mstore(0x40, ptr)
        }
    }

    function _allocWords(uint256 n) internal pure returns (uint256 ptr) {
        assembly ("memory-safe") {
            ptr := mload(0x40)
            mstore(0x40, add(ptr, shl(5, n)))
        }
    }

    function _allocZeroedNode() internal pure returns (uint256 node) {
        assembly ("memory-safe") {
            node := mload(0x40)
            mstore(0x40, add(node, 0x80))
            calldatacopy(node, calldatasize(), 0x80)
        }
    }

    function _alignEven() internal pure {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(0x40, add(ptr, and(ptr, 1)))
        }
    }

    function _readWord(uint256 base, uint256 offset) private pure returns (uint256 v) {
        assembly ("memory-safe") {
            v := mload(add(base, offset))
        }
    }

    function _writeWord(uint256 base, uint256 offset, uint256 v) private pure {
        assembly ("memory-safe") {
            mstore(add(base, offset), v)
        }
    }

    function change(uint256 x) external {
        uint256 mode = x % 4;
        uint256 saved = _scratchStart();
        if (mode == 0) {
            // Dirty-arena reuse + zero-fill check
            uint256 n1 = _allocZeroedNode();
            _writeWord(n1, 0x00, x + 0x1111);
            _writeWord(n1, 0x60, x + 0x2222);
            _resetScratch(saved);
            uint256 n2 = _allocZeroedNode();
            stored = ((stored * 131) + _readWord(n2, 0x00) + _readWord(n2, 0x60) + (n2 != 0 ? 7 : 0)) % 1_000_003;
        } else if (mode == 1) {
            // Multi-allocation bump + distinct-block read/write
            uint256 a = _allocWords(2);
            uint256 b = _allocWords(2);
            _writeWord(a, 0x00, x + 3);
            _writeWord(a, 0x20, x + 7);
            _writeWord(b, 0x00, x * 5 + 9);
            stored = ((stored ^ _readWord(a, 0x00)) + _readWord(a, 0x20) + _readWord(b, 0x00) + (b - a)) % 1_000_003;
        } else if (mode == 2) {
            // Unaligned overlap + even alignment
            assembly ("memory-safe") {
                let p := mload(0x40)
                mstore(0x40, add(p, 3))
            }
            _alignEven();
            uint256 buf = _allocWords(2);
            _writeWord(buf, 0x00, 0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20);
            _writeWord(buf, 0x20, x);
            stored = (stored + (_readWord(buf, 1) & 0xffff) + (buf & 1)) % 1_000_003;
        } else {
            uint256 cds;
            assembly ("memory-safe") {
                cds := calldatasize()
            }
            stored = (stored + cds + x) % 1_000_003;
        }
        _resetScratch(saved);
    }

    function fail() external {
        stored = 99;
        require(stored < 1, "rollback arena write");
    }

    function read() external view returns (uint256) {
        return stored;
    }
}
