// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// A contract with `receive()`: the raw dispatch path does not model it, so an import that claims a
/// complete surface must refuse rather than fold it into the fallback.
contract ReceiveContract {
    receive() external payable {}

    function named(uint256 x) external pure returns (uint256) {
        return x;
    }
}
