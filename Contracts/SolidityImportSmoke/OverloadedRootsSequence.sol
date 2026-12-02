// SPDX-License-Identifier: MIT
pragma solidity 0.8.34;

/// Unified overloaded external/public entry-point differential fixture (#3052).
/// Combines overloaded internal forwarding (`credit` 3-arg -> 2-arg), ERC-721-style
/// `safeTransferFrom` 3-arg -> 4-arg `bytes` overloads, struct/tuple `(uint256,address)`
/// overloads, C3-inherited + overridden `compute` overloads, derived `public` mapping
/// getter `balances(address)` overloaded with inherited `balances()`, and batched
/// self-`delegatecall` (`multicall`) across overloaded selectors.
abstract contract OverloadedRootsSequenceBase {
    function compute(uint256 x) public pure virtual returns (uint256) {
        return x + 1;
    }

    function compute(uint256 x, uint256 y) external pure returns (uint256) {
        return x * 3 + y;
    }

    function balances() external pure returns (uint256) {
        return 42;
    }
}

contract OverloadedRootsSequenceFixture is OverloadedRootsSequenceBase {
    struct Record {
        uint256 id;
        address account;
    }

    error InsufficientBalance(address account, uint256 have, uint256 need);
    event Credited(address indexed account, uint256 added);

    mapping(address => uint256) public balances;
    uint256 private transferCount;

    function credit(address to, uint256 amount) public {
        balances[to] += amount;
        emit Credited(to, amount);
    }

    function credit(address to, uint256 amount, uint256 bonus) external {
        credit(to, amount + bonus);
    }

    function safeTransferFrom(
        address from,
        address to,
        uint256 amount,
        bytes memory data
    ) public returns (uint256) {
        if (balances[from] < amount) {
            revert InsufficientBalance(from, balances[from], amount);
        }
        balances[from] -= amount;
        balances[to] += amount + data.length;
        transferCount += 1;
        return balances[to];
    }

    function safeTransferFrom(address from, address to, uint256 amount) external returns (uint256) {
        return safeTransferFrom(from, to, amount, "");
    }

    function applyRecord(Record calldata rec) public returns (uint256) {
        balances[rec.account] += rec.id;
        return balances[rec.account];
    }

    function applyRecord(Record calldata rec, uint256 multiplier) external returns (uint256) {
        balances[rec.account] += rec.id * multiplier;
        return balances[rec.account];
    }

    function applyRecord(uint256 flatAmount) external view returns (uint256) {
        return transferCount + flatAmount;
    }

    function compute(uint256 x) public pure override returns (uint256) {
        return super.compute(x) + x * 10;
    }

    function multicall(bytes[] calldata data) external returns (uint256 executed) {
        for (uint256 i = 0; i < data.length; i++) {
            (bool success, bytes memory result) = address(this).delegatecall(data[i]);
            if (!success) {
                assembly ("memory-safe") {
                    revert(add(result, 0x20), mload(result))
                }
            }
            executed += 1;
        }
    }

    function readSummary(address a, address b) external view returns (uint256, uint256, uint256) {
        return (balances[a], balances[b], transferCount);
    }
}
