// SPDX-License-Identifier: MIT
pragma solidity =0.8.24;

/// Minimal exact-pragma fixture accepted only by pinned solc 0.8.24 (`cancun`).
contract Solc0824CancunFixture {
    mapping(address => uint256) public balances;
    uint256 public total;

    function deposit(uint256 delta) external returns (uint256) {
        balances[msg.sender] += delta;
        total += delta;
        return balances[msg.sender];
    }
}
