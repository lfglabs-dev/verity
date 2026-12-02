// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

// Paired two-slot counterpart of `OverloadedRootsOneSlot.sol`: adds one unrelated state
// variable and one unused function; every imported overload body must remain identical.

abstract contract OverloadedRootsTwoSlotsBase {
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

contract OverloadedRootsTwoSlots is OverloadedRootsTwoSlotsBase {
    struct Record {
        uint256 id;
        address account;
    }

    mapping(address => uint256) public ledger;
    uint256 private unusedSlot;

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

    function touchUnused(uint256 x) external {
        unusedSlot = x;
    }
}
