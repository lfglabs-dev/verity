// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Range-checked narrowing in a library (`if (v > max) revert E(bits, v); return uintN(v);`),
/// a named return that falls through, and a modifier around a function with a return value.
library NarrowCast {
    error Overflowed(uint8 bits, uint256 value);

    function toU32(uint256 value) internal pure returns (uint32) {
        if (value > type(uint32).max) revert Overflowed(32, value);
        return uint32(value);
    }
}

contract Guarded {
    error TooLarge(uint256 value);

    modifier atMost(uint256 x, uint256 limit) {
        if (x > limit) revert TooLarge(x);
        _;
    }

    function narrow(uint256 x) external pure returns (uint256) {
        return NarrowCast.toU32(x);
    }

    function narrowPlus(uint256 x) external pure returns (uint256) {
        uint256 y = NarrowCast.toU32(x);
        return y + 1;
    }

    function named(uint256 x) external pure returns (uint256 r) {
        r = x;
    }

    function captured(uint256 x) external pure atMost(x, 10) returns (uint256) {
        return 7;
    }
}
