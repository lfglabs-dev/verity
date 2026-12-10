// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// (a) A `uint256` state variable, a view getter, and a setter with a checked add and a
/// custom-error `require`. `Unused` is declared but never referenced: the certificate only
/// compares the errors the certified code uses.
contract Counter {
    error Unused(address who);
    error TooLarge(uint256 value);

    uint256 public count;

    function get() external view returns (uint256) {
        return count;
    }

    function add(uint256 delta) external {
        require(delta < 1000, TooLarge(delta));
        count = count + delta;
    }
}
