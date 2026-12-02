// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Overloaded external/public entry points in a single contract import (#3052), declaring
// exactly one state variable (`ledger`) for 1->2 state-count invariance checks.

abstract contract OverloadedRootsOneSlotBase {
    function compute(uint256 x) public pure virtual returns (uint256) {
        return x + 1;
    }

    function compute(uint256 x, uint256 y) external pure returns (uint256) {
        return x * 3 + y;
    }

    function ledger() external pure returns (uint256) {
        return 42;
    }
}

contract OverloadedRootsOneSlot is OverloadedRootsOneSlotBase {
    struct Record {
        uint256 id;
        address account;
    }

    mapping(address => uint256) public ledger;

    function credit(address to, uint256 amount) public {
        ledger[to] += amount;
    }

    function credit(address to, uint256 amount, uint256 bonus) external {
        credit(to, amount + bonus);
    }

    function safeTransferFrom(address from, address to, uint256 amount, bytes memory data) public returns (uint256) {
        require(ledger[from] >= amount, "insufficient");
        ledger[from] -= amount;
        ledger[to] += amount + data.length;
        return ledger[to];
    }

    function safeTransferFrom(address from, address to, uint256 amount) external returns (uint256) {
        return safeTransferFrom(from, to, amount, "");
    }

    function applyRecord(Record calldata rec) public returns (uint256) {
        ledger[rec.account] += rec.id;
        return ledger[rec.account];
    }

    function applyRecord(Record calldata rec, uint256 multiplier) external returns (uint256) {
        ledger[rec.account] += rec.id * multiplier;
        return ledger[rec.account];
    }

    function applyRecord(uint256 flatAmount) external view returns (uint256) {
        return flatAmount + 9;
    }

    function compute(uint256 x) public pure override returns (uint256) {
        return super.compute(x) + x * 10;
    }
}
