// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

contract GeneralWhileStateCountTwoSlots {
    uint256 private slotA;
    uint256 private slotB;

    function _isDone(uint256 rem) internal pure returns (bool) {
        return rem == 0;
    }

    function _readShifted(uint256 base, uint256 idx) internal pure returns (uint256) {
        return base + idx * 3;
    }

    function _scanHelper(uint256 depth, uint256 sentinel, uint256 skipIdx)
        internal
        pure
        returns (uint256)
    {
        uint256 acc = 0;
        while (!_isDone(depth)) {
            uint256 w = _readShifted(10, --depth);
            if (depth == skipIdx) {
                continue;
            }
            if (w == sentinel) {
                return acc + 1000 + depth;
            }
            acc += w;
        }
        return acc;
    }

    function executeLoops(uint256 x, uint256 floorVal) external returns (uint256) {
        uint256 h = x;
        uint256 acc = _scanHelper(x % 8, 999, 2);
        while (h > floorVal + 1) {
            --h;
            if (h == 1) {
                continue;
            }
            acc += h;
        }
        slotA = acc;
        return acc;
    }
}
