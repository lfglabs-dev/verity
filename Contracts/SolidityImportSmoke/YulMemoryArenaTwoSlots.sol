// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Two-slot state-count-invariance twin for inline-assembly scratch memory arena (#3045).
contract YulMemoryArenaTwoSlots {
    uint256 public storedDigest;
    uint256 public unusedExtraSlot;

    function scratchStart() internal pure returns (uint256 ptr) {
        assembly ("memory-safe") { ptr := mload(0x40) }
    }

    function resetScratch(uint256 ptr) internal pure {
        assembly ("memory-safe") { mstore(0x40, ptr) }
    }

    function allocNode() internal pure returns (uint256 node) {
        assembly ("memory-safe") {
            node := mload(0x40)
            mstore(0x40, add(node, 0x80))
            calldatacopy(node, calldatasize(), 0x80)
        }
    }

    function alignEven() internal pure {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore(0x40, add(ptr, and(ptr, 1)))
        }
    }

    function readWord(uint256 base, uint256 offset) private pure returns (uint256 v) {
        assembly ("memory-safe") { v := mload(add(base, offset)) }
    }

    function writeWord(uint256 base, uint256 offset, uint256 v) private pure {
        assembly ("memory-safe") { mstore(add(base, offset), v) }
    }

    function runArena(uint256 a, uint256 b) external returns (uint256 out) {
        uint256 saved = scratchStart();
        alignEven();
        uint256 n = allocNode();
        writeWord(n, 0x00, a);
        writeWord(n, 0x20, b);
        out = (readWord(n, 0x00) ^ readWord(n, 0x20)) + readWord(n, 0x40);
        resetScratch(saved);
        storedDigest = out;
    }

    function inspectCalldataSize(uint256 x) external pure returns (uint256 sz) {
        uint256 saved = scratchStart();
        uint256 n = allocNode();
        writeWord(n, 0x00, x);
        assembly ("memory-safe") { sz := add(calldatasize(), mload(n)) }
        resetScratch(saved);
    }
}
