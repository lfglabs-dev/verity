// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

/// Minimal exact-pragma fixture exercising pinned solc 0.8.30 (`prague`) across
/// legacy and via-IR pipelines: persistent mapping storage, EIP-1153 transient
/// state variables, and checked 256-bit arithmetic.
contract Solc0830PragueFixture {
    mapping(address => uint256) public counters;
    uint256 private transient transientStep;

    function accumulate(uint256 delta) external returns (uint256) {
        transientStep += delta;
        counters[msg.sender] += transientStep;
        return counters[msg.sender];
    }

    function readStep() external view returns (uint256) {
        return transientStep;
    }
}
