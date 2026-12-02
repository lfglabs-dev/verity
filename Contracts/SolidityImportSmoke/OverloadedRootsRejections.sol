// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Minimal #3052 reproduction and rejection boundary fixtures for overloaded roots.

contract OverloadExample {
    mapping(address => uint256) public balances;

    function credit(address to, uint256 amount) public {
        balances[to] += amount;
    }

    function credit(address to, uint256 amount, uint256 bonus) external {
        credit(to, amount + bonus);
    }
}

contract FallbackWholeContractRejection {
    uint256 public counter;

    function increment() external {
        counter += 1;
    }

    receive() external payable {}
}
