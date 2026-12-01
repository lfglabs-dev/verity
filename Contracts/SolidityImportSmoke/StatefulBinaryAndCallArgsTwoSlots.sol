// SPDX-License-Identifier: MIT
pragma solidity >=0.8.34 <0.9.0;

uint256 constant FACTOR = 10_000;

/// Two-slot state-count-invariance twin for #3050.
contract StatefulBinaryAndCallArgsTwoSlots {
    uint256 public index = FACTOR;
    uint256 public shadowSlot;

    function _step(uint256 delta) internal returns (uint256) {
        index += delta;
        return index;
    }

    function _ceilDiv(uint256 x, uint256 y) internal pure returns (uint256 z) {
        unchecked {
            z = x != 0 ? ((x - 1) / y) + 1 : 0;
        }
    }

    function scaleDown(uint256 a) external returns (uint256) {
        return (a * FACTOR) / _step(1);
    }

    function scaleUp(uint256 b) external returns (uint256) {
        return _ceilDiv(b * _step(2), FACTOR);
    }

    function pairOrder(uint256 x) external returns (uint256) {
        uint256 y = x + 1;
        return _ceilDiv(index * _step(3), y);
    }
}
