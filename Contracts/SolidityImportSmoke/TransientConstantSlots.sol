// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

import {BASE as HI} from "./TransientConstantSlotHigh.sol";
import {BASE as LO} from "./TransientConstantSlotLow.sol";

/// Two constants with one declared name as transient slots: only the one at `2^128` or above
/// is apart from the linear transient variables.
contract TransientConstantSlots {
    uint256 private transient _count;

    function high(uint256 v) external returns (uint256 count) {
        _count = v + 1;
        assembly ("memory-safe") {
            tstore(HI, v)
        }
        return _count;
    }

    function low(uint256 v) external returns (uint256 count) {
        _count = v + 1;
        assembly ("memory-safe") {
            tstore(LO, v)
        }
        return _count;
    }
}
