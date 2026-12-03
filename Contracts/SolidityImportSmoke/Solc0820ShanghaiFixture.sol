// SPDX-License-Identifier: MIT
pragma solidity =0.8.20;

/// Minimal exact-pragma fixture accepted only by pinned solc 0.8.20 (`shanghai`).
contract Solc0820ShanghaiFixture {
    mapping(address => uint256) public balances;
    uint256 public total;

    function deposit(uint256 delta) external returns (uint256) {
        balances[msg.sender] += delta;
        total += delta;
        return balances[msg.sender];
    }
}
