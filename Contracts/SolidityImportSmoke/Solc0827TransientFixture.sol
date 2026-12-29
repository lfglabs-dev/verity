// SPDX-License-Identifier: MIT
pragma solidity =0.8.27;

/// solc 0.8.27 parses a `transient` state variable and lays it out, but generates no code for
/// the contract (`UnimplementedFeatureError`), even for a function that never touches it.
contract Solc0827TransientFixture {
    uint256 public total;
    uint256 transient lock;

    function bump(uint256 delta) external returns (uint256) {
        total += delta;
        return total;
    }

    function locked() external view returns (uint256) {
        return lock;
    }
}
