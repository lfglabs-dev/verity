// SPDX-License-Identifier: MIT
pragma solidity =0.8.27;

/// Minimal exact-pragma fixture accepted only by pinned solc 0.8.27. `require(bool, Error)`
/// compiles on its legacy pipeline (new in 0.8.27) as well as via-IR (since 0.8.26).
contract Solc0827CancunFixture {
    error ZeroDelta(address who, uint256 total);

    mapping(address => uint256) public balances;
    uint256 public total;

    function deposit(uint256 delta) external returns (uint256) {
        require(delta != 0, ZeroDelta(msg.sender, total));
        balances[msg.sender] += delta;
        total += delta;
        return balances[msg.sender];
    }
}
