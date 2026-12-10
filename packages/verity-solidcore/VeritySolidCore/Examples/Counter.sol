// SPDX-License-Identifier: MIT
pragma solidity ^0.8.35;

contract Counter {
    uint256 public total;
    error TooLarge(uint256 v);

    function add(uint256 v) external returns (uint256) {
        if (v > 1000) revert TooLarge(v);
        total = total + v;
        return total;
    }
}
