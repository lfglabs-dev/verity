// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Inline-assembly `staticcall(..., 0x00, 0x20)` over unwritten scratch `0x00` with
/// `returndatasize() >= 0x20` guards; `marks[key] = key` leaves nonzero scratch before each block.
contract GuardedStaticcallScratchFixture {
    mapping(uint256 => uint256) private marks;
    uint256 private hits;
    function probeEqAnd(address target, uint256 key, bytes memory payload) external returns (bool result) {
        marks[key] = key;
        result = _probeEqAnd(target, payload);
        if (result) hits += 1;
    }
    function probeGtIf(address target, uint256 key, bytes memory payload) external returns (bool ok, uint256 word) {
        marks[key] = key;
        assembly ("memory-safe") {
            ok := staticcall(gas(), target, add(payload, 0x20), mload(payload), 0x00, 0x20)
            if gt(returndatasize(), 0x1f) { word := mload(0x00) }
        }
    }
    function probeIszeroLtAnd(address target, uint256 key, bytes memory payload) external returns (bool ok) {
        marks[key] = key;
        assembly ("memory-safe") {
            let s := staticcall(gas(), target, add(payload, 0x20), mload(payload), 0x00, 0x20)
            ok := and(s, and(iszero(lt(returndatasize(), 0x20)), eq(mload(0x00), 1)))
        }
    }
    function probeIfEqOverwrite(address target, uint256 key, bytes memory payload)
        external returns (bool ok, uint256 word, uint256 overwritten)
    {
        marks[key] = key;
        assembly ("memory-safe") {
            ok := staticcall(gas(), target, add(payload, 0x20), mload(payload), 0x00, 0x20)
            if iszero(ok) { let p := mload(0x40) returndatacopy(p, 0, returndatasize()) revert(p, returndatasize()) }
            if eq(0x20, returndatasize()) { word := mload(0x00) }
            mstore(0x00, key)
            overwritten := mload(0x00)
        }
    }
    function probeViewScratchIn(address target, uint256 arg) external view returns (bool result) {
        assembly ("memory-safe") {
            mstore(0x20, arg)
            result := staticcall(gas(), target, 0x20, 0x20, 0x00, 0x20)
            result := and(result, and(lt(0x1f, returndatasize()), eq(mload(0x00), 1)))
        }
    }
    function probeIdentity(uint256 key, bytes memory payload) external returns (bool eqOne, uint256 word) {
        marks[key] = key;
        assembly ("memory-safe") {
            let ok := staticcall(gas(), 0x04, add(payload, 0x20), mload(payload), 0x00, 0x20)
            eqOne := and(ok, and(eq(returndatasize(), 0x20), eq(mload(0x00), 1)))
            if gt(returndatasize(), 0x1f) { word := mload(0x00) }
        }
    }
    function read(uint256 key) external view returns (uint256, uint256) { return (hits, marks[key]); }
    function _probeEqAnd(address target, bytes memory payload) internal view returns (bool result) {
        assembly ("memory-safe") {
            result := staticcall(gas(), target, add(payload, 0x20), mload(payload), 0x00, 0x20)
            result := and(result, and(eq(returndatasize(), 0x20), eq(mload(0x00), 1)))
        }
    }
}
