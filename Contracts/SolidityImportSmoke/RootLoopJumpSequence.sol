// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

// `break` and `continue` in counter `for` loops of root functions: a jump in the first, a
// middle or the last iteration or never, nested in `if` / `else` branches and in blocks,
// `continue` and `break` in one loop, a jump of an inner loop that must not leave the outer
// one, a `return` beside a jump, counters that start above zero, step by two, count down or
// run to a calldata or storage array's length, and a batch over a calldata `address[]` whose
// body makes typed external calls (a `view` quote and a state-changing claim on a
// counterparty contract), skipping empty positions and stopping once the counterparty has no
// room left.

interface ILoopJumpVault {
    function quota(address who) external view returns (uint256);
    function claim(address who, uint256 amount) external returns (uint256);
}

contract RootLoopJumpFixture {
    error EmptyBatch();

    event Visited(uint256 index, uint256 value);
    event Moved(address indexed user, uint256 shares, uint256 assets);

    mapping(address => uint256) private balances;
    uint256[] private items;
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

    function push(uint256 item) external {
        items.push(item);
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

    // An inner `break` leaves only the inner loop; an outer `continue` skips its rest and an
    // outer `break` after the inner loop leaves the outer one.
    function nested(uint256 n, uint256 m, uint256 stop) external returns (uint256 count) {
        for (uint256 i = 0; i < n; ++i) {
            if (i == 1) continue;
            for (uint256 j = 0; j < m; ++j) {
                if (j == stop) break;
                count += 1;
            }
            count += 100;
            if (count > 250) break;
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

    // A `return` beside `break`.
    function firstSquareAbove(uint256 n, uint256 threshold, uint256 budget)
        external
        returns (uint256)
    {
        uint256 steps;
        for (uint256 i = 0; i < n; ++i) {
            hits += 1;
            steps += 1;
            if (i * i > threshold) return i;
            if (steps > budget) break;
        }
        return 777;
    }

    // The counter is stepped by the last statement of the body (no loop expression): a `break`
    // before it leaves the loop without the step.
    function bodyStepBreak(uint256 n, uint256 stop) external {
        for (uint256 i = 0; i < n;) {
            if (i == stop) break;
            hits += 2;
            emit Visited(i, hits);
            i += 1;
        }
    }

    // A counter that starts above zero.
    function fromStart(uint256 start, uint256 n, uint256 stop) external {
        for (uint256 i = start; i < n; ++i) {
            if (i == stop) break;
            hits += i;
            emit Visited(i, hits);
        }
    }

    // A stride of two, with both jumps.
    function strideAt(uint256 n, uint256 skip, uint256 stop) external {
        for (uint256 i = 0; i < n; i += 2) {
            if (i == skip) continue;
            if (i == stop) break;
            total += i;
            emit Visited(i, total);
        }
    }

    // A decrementing counter, with both jumps.
    function countdown(uint256 n, uint256 skip, uint256 stop) external {
        for (uint256 i = n; i > 0; --i) {
            if (i == skip) continue;
            if (i == stop) break;
            total += i;
            emit Visited(i, total);
        }
    }

    // A loop bounded by a storage array's length.
    function scanItems(uint256 limit) external returns (uint256 sum) {
        for (uint256 i = 0; i < items.length; ++i) {
            if (items[i] == 0) continue;
            sum += items[i];
            if (sum > limit) break;
        }
        last = sum;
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

// Shapes that keep a located rejection: the loop is not a counter loop the importer can bound
// (or its counter is narrower than its bound), so a jump has no exit semantics to be given.
contract RootLoopJumpUnsupported {
    uint256 private hits;
    uint256[] private items;

    // `break` in a loop over a counter declared before it (its exit value would differ).
    function predeclaredBreak(uint256 n) external {
        uint256 i;
        for (i = 0; i < n; ++i) {
            if (i == 2) break;
        }
        hits = i;
    }

    // A narrow counter below a wider bound panics at its limit: no jump in such a loop.
    function narrowBreak(uint256 n) external {
        for (uint8 i = 0; i < n; ++i) {
            if (i == 2) break;
            hits += 1;
        }
    }

    // A condition that is not `counter < bound`.
    function squareBound(uint256 n) external {
        for (uint256 i = 0; i * i < n; ++i) {
            if (i == 3) break;
            hits += 1;
        }
    }

    // A bound that the body assigns.
    function movingBound(uint256 n) external {
        for (uint256 i = 0; i < n; ++i) {
            if (i == 2) break;
            n -= 1;
            hits += 1;
        }
    }

    // A counter that the body assigns.
    function movedCounter(uint256 n) external {
        for (uint256 i = 0; i < n; ++i) {
            if (i == 2) {
                i += 1;
                continue;
            }
            hits += 1;
        }
    }

    // A storage array length bound with a body that writes storage.
    function growingItems(uint256 n) external {
        for (uint256 i = 0; i < items.length; ++i) {
            if (i == n) break;
            items.push(i);
        }
    }

    // `do { ... } while (...)` is not a counter loop at all.
    function doWhileBreak(uint256 n) external {
        do {
            if (n == 3) break;
            n -= 1;
        } while (n > 0);
        hits = n;
    }
}
