// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `break` and `continue` in `for` loops of root functions (not only of inlined helpers):
// a jump in the first, a middle or the last iteration or never, nested in `if` / `else`
// branches and in blocks, `continue` and `break` in one loop, a jump of an inner loop that
// must not leave the outer one, a `return` beside `continue`, and a batch over a calldata
// `address[]` whose body makes typed external calls (a `view` quote and a state-changing
// claim on a real counterparty contract), skipping empty positions and stopping once the
// counterparty's capacity is spent.

interface ILoopJumpVault {
    function quota(address who) external view returns (uint256);
    function claim(address who, uint256 amount) external returns (uint256);
}

contract RootLoopJumpVault is ILoopJumpVault {
    uint256 private capacity;
    uint256 private calls;

    constructor(uint256 capacity_) {
        capacity = capacity_;
    }

    function quota(address who) external view returns (uint256) {
        if (uint160(who) % 11 == 3) revert("quota refused");
        return capacity;
    }

    function claim(address who, uint256 amount) external returns (uint256) {
        if (amount > capacity) revert("over capacity");
        capacity -= amount;
        calls += 1;
        return amount * 2 + (uint160(who) % 5);
    }
}

contract RootLoopJumpFixture {
    error EmptyBatch();

    event Visited(uint256 index, uint256 value);
    event Moved(address indexed user, uint256 shares, uint256 assets);

    mapping(address => uint256) private balances;
    address private vault;
    uint256 private hits;
    uint256 private total;
    uint256 private last;
    uint256 private cap;

    function setVault(address vault_) external {
        vault = vault_;
    }

    function setCap(uint256 cap_) external {
        cap = cap_;
    }

    function credit(address user, uint256 amount) external {
        balances[user] += amount;
    }

    // `break` at iteration `stop` (first, middle, last, or never when `stop >= n`).
    function breakAt(uint256 n, uint256 stop) external {
        for (uint256 i = 0; i < n; ++i) {
            if (i == stop) break;
            hits += 1;
            emit Visited(i, hits);
        }
        last = n * 1000 + stop;
    }

    // `continue` at iteration `skip`.
    function continueAt(uint256 n, uint256 skip) external {
        for (uint256 i; i < n; i++) {
            if (i == skip) {
                continue;
            }
            total += i + 1;
            emit Visited(i, total);
        }
    }

    // Both jumps in one loop over calldata, in `else` branches and a nested block.
    function sumUntil(uint256[] calldata xs) external returns (uint256) {
        uint256 sum;
        uint256 seen;
        for (uint256 i = 0; i < xs.length; ++i) {
            if (xs[i] != 0) {
                seen += 1;
            } else {
                continue;
            }
            {
                sum += xs[i];
                if (sum > cap) {
                    last = i;
                    break;
                } else {
                    emit Visited(i, sum);
                }
            }
            hits += 1;
        }
        total = sum;
        return seen * 1000 + sum;
    }

    // An inner `break` leaves only the inner loop; an outer `continue` skips its rest.
    function nested(uint256 n, uint256 m, uint256 stop) external returns (uint256 count) {
        for (uint256 i = 0; i < n; ++i) {
            if (i == 1) continue;
            for (uint256 j = 0; j < m; ++j) {
                if (j == stop) break;
                count += 1;
            }
            count += 100;
        }
        hits = count;
    }

    // A `return` beside `continue`.
    function findAfter(uint256 n, uint256 skip, uint256 target) external returns (uint256) {
        for (uint256 i = 0; i < n; ++i) {
            if (i == skip) continue;
            hits += 1;
            if (i == target) return i * 10 + 1;
        }
        return 7;
    }

    // A batch over users: skip empty positions, stop once the vault's quota is spent.
    function migrate(address[] calldata users) external {
        if (vault == address(0)) revert EmptyBatch();
        ILoopJumpVault v = ILoopJumpVault(vault);
        for (uint256 i; i < users.length; ++i) {
            address user = users[i];
            uint256 shares = balances[user];
            if (shares == 0) continue;
            uint256 room = v.quota(user);
            if (room == 0) break;
            if (shares > room) shares = room;
            balances[user] -= shares;
            uint256 assets = v.claim(user, shares);
            total += assets;
            emit Moved(user, shares, assets);
        }
    }

    function read(address user) external view returns (uint256, uint256, uint256, uint256) {
        return (balances[user], hits, total, last);
    }
}

// Shapes that keep a located rejection.
contract RootLoopJumpUnsupported {
    uint256 private hits;

    // `break` in a root `while` loop.
    function whileBreak(uint256 n) external {
        uint256 i;
        while (i < n) {
            if (i == 2) break;
            i++;
        }
        hits = i;
    }

    // `break` in a loop over a counter declared before it (its exit value would differ).
    function predeclaredBreak(uint256 n) external {
        uint256 i;
        for (i = 0; i < n; ++i) {
            if (i == 2) break;
        }
        hits = i;
    }

    // `continue` in a loop that increments its counter at the end of the body.
    function bodyStepContinue(uint256 n) external {
        for (uint256 i = 0; i < n;) {
            if (i == 2) {
                unchecked { ++i; }
                continue;
            }
            hits += 1;
            unchecked { ++i; }
        }
    }
}
