// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

function scaled(uint256 a) pure returns (uint256) {
    unchecked {
        return a * 3 + 1;
    }
}
